// Exercise the installed ABI, including the very first TLS and NVTX lookups.
#define _GNU_SOURCE
#include "cupti_test.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>

static atomic_int pause_key, creating;
int pthread_key_create(pthread_key_t *key, void (*destroy)(void *)) {
    if (pause_key) {
        creating = 1;
        while (pause_key) sched_yield();
    }
    int (*create)(pthread_key_t *, void (*)(void *)) = dlsym(RTLD_NEXT, "pthread_key_create");
    assert(create);
    return create(key, destroy);
}

static void *init(void *unused) {
    (void)unused;
    assert(!cuptiGetLastError());
    return NULL;
}

// The key creator stays inside pthread_key_create for all of these calls.
// The main thread is the writer, and a second caller has no error or ID.
static void *read_pending(void *unused) {
    (void)unused;
    Q id = 67890;
    assert(!cuptiGetLastError());
    assert(cuptiActivityPopExternalCorrelationId(1, &id) == 12);
    assert(id == 67890 && !cuptiGetLastError());
    return NULL;
}

static void fork_during_init(void) {
    pthread_t thread;
    assert(!cuptiActivityFlushPeriod(50));
    pause_key = 1;
    assert(!pthread_create(&thread, NULL, init, NULL));
    while (!creating) sched_yield();
    pthread_t reader;
    int pushed = cuptiActivityPushExternalCorrelationId(1, 12345);
    assert(cuptiActivityFlushAll(2) == 1);
    assert(!pthread_create(&reader, NULL, read_pending, NULL));
    assert(!pthread_join(reader, NULL));
    assert(pushed == 12 && !cuptiGetLastError());
    pid_t child = fork();
    assert(child >= 0);
    if (!child) {
        alarm(1);
        _exit(cuptiFinalize());
    }
    pause_key = 0;
    int status;
    assert(waitpid(child, &status, 0) == child && WIFEXITED(status) && WEXITSTATUS(status) == 12);
    assert(!pthread_join(thread, NULL));
    assert(!cuptiActivityFlushPeriod(0));
    // A failed acquisition must not poison the caller's next attempt.
    Q id = 0;
    assert(cuptiActivityPopExternalCorrelationId(1, &id) == 18 && !id);
    assert(cuptiGetLastError() == 18 && !cuptiGetLastError());
    assert(!cuptiActivityPushExternalCorrelationId(1, 12345));
    assert(!cuptiActivityPopExternalCorrelationId(1, &id) && id == 12345);
}

static atomic_uint requests, completions, accepted, mismatches;
static pthread_barrier_t barrier;
static pthread_key_t slow_key;
static atomic_int delay, entered, release, finished, armed;

static void destructor(void *p) {
    assert(p);
    entered = 1;
    while (!release) usleep(1000);
    finished = 1;
}

static void allocate(Q tag, uint8_t **data, size_t *size, size_t *limit) {
    *size = 512;
    *limit = 1;
    Q *p = malloc(sizeof *p + *size);
    assert(p);
    *p = tag;
    *data = (uint8_t *)(p + 1);
    ++requests;
}

static void complete(Q tag, uint8_t *data) {
    Q *p = (Q *)data - 1;
    if (*p != tag) ++mismatches;
    free(p);
    ++completions;
    if (delay) {
        assert(!pthread_setspecific(slow_key, (void *)1));
        armed = 1;
    }
}

#define PAIR(i) \
static void request##i(uint8_t **p, size_t *n, size_t *m) { allocate(i, p, n, m); } \
static void done##i(Handle c, U s, uint8_t *p, size_t n, size_t used) { \
    assert(!c && !s && used <= n); complete(i, p); \
}
PAIR(1)
PAIR(2)

static void *race(void *arg) {
    uintptr_t index = (uintptr_t)arg;
    pthread_barrier_wait(&barrier);
    if (index < 4) {
        for (U i = 0; i < 20000; ++i) {
            int rc = (index + i) % 2 ? cuptiActivityRegisterCallbacks(request1, done1)
                                     : cuptiActivityRegisterCallbacks(request2, done2);
            assert(!rc || rc == 12);
            if (!rc) ++accepted;
        }
    } else {
        for (U i = 0; i < 1000; ++i) {
            nvtxMarkA("cold");
            if (i % 31 == 0) assert(!cuptiActivityFlushAll(0));
        }
    }
    return NULL;
}

int main(void) {
    alarm(45);
    fork_during_init();
    assert(!cuptiActivityRegisterCallbacks(request1, done1));
    assert(!cuptiActivityEnable(12));
    assert(!cuptiActivityFlushPeriod(1));
    pthread_t threads[16];
    assert(!pthread_barrier_init(&barrier, NULL, 16));
    for (uintptr_t i = 0; i < 16; ++i)
        assert(!pthread_create(&threads[i], NULL, race, (void *)i));
    for (int i = 0; i < 16; ++i) assert(!pthread_join(threads[i], NULL));
    assert(!pthread_barrier_destroy(&barrier));
    assert(!cuptiActivityFlushPeriod(0));
    assert(!cuptiActivityFlushAll(0));
    assert(accepted && completions == 12000 && requests == completions && !mismatches);

    // Keep an allocation from pair 1 live across a successful replacement.
    assert(!cuptiActivityRegisterCallbacks(request1, done1));
    nvtxMarkA("retained");
    assert(requests == 12001 && completions == 12000);
    assert(!cuptiActivityRegisterCallbacks(request2, done2));
    assert(!cuptiActivityFlushAll(0));
    assert(completions == 12001 && !mismatches);

    assert(!pthread_key_create(&slow_key, destructor));
    delay = 1;
    nvtxMarkA("teardown");
    assert(!cuptiActivityFlushPeriod(10));
    while (!armed) usleep(500);
    // A flush may still own the user gate on the first attempt.
    for (int i = 0; !entered && i < 100; ++i) {
        assert(cuptiFinalize() == 12);
        usleep(500);
    }
    assert(entered && !finished && cuptiFinalize() == 12);
    release = 1;
    assert(!cuptiFinalize() && finished);
    assert(!pthread_key_delete(slow_key));
    puts("CUPTI fork, concurrent cold NVTX, callback ownership and teardown passed");
}
