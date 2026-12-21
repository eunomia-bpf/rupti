/* core/src/atomic.rs and ring.rs. Two slots force reuse on the third push.
 * Each producer owns its receipt. Only the consumer touches seen and taken. */
#include <assert.h>
#include <pthread.h>
#include <stdint.h>
#include <stdatomic.h>

enum { N = 2, WORDS = 8 };
typedef _Atomic uint64_t word;
static struct {
    word head, tail, dropped;
    struct { word seq, words[WORDS]; } slots[N];
} ring;
static unsigned accepted[2], seen, taken;

static unsigned push(uint64_t id) {
    uint64_t p = atomic_load_explicit(&ring.head, memory_order_relaxed);
    uint64_t t = atomic_load_explicit(&ring.tail, memory_order_acquire);
    if (p <= UINT64_MAX - N && p >= t && p - t < N) {
        unsigned i = p & (N - 1);
        uint64_t seq = atomic_load_explicit(&ring.slots[i].seq, memory_order_acquire);
        if ((seq == p || (p < N && seq == UINT64_MAX)) &&
            atomic_compare_exchange_strong_explicit(&ring.head, &p, p + 1,
                                                    memory_order_relaxed, memory_order_relaxed)) {
            for (unsigned j = 0; j < WORDS; ++j)
                atomic_store_explicit(&ring.slots[i].words[j], id * WORDS + j, memory_order_relaxed);
            atomic_store_explicit(&ring.slots[i].seq, p + 1, memory_order_release);
            return 1u << id;
        }
    }
    uint64_t d = atomic_load_explicit(&ring.dropped, memory_order_relaxed);
    /* Collapse spurious retry failures only. Keep every competing CAS and its returned value. */
    while (d != UINT64_MAX &&
           !atomic_compare_exchange_strong_explicit(&ring.dropped, &d, d + 1,
                                                  memory_order_relaxed, memory_order_relaxed)) {}
    return 0;
}

static int pop(void) {
    uint64_t p = atomic_load_explicit(&ring.tail, memory_order_relaxed);
    uint64_t h = atomic_load_explicit(&ring.head, memory_order_relaxed);
    if (p >= h || p > UINT64_MAX - N) return 0;
    unsigned i = p & (N - 1);
    if (atomic_load_explicit(&ring.slots[i].seq, memory_order_acquire) != p + 1 ||
        !atomic_compare_exchange_strong_explicit(&ring.tail, &p, p + 1,
                                                 memory_order_release, memory_order_relaxed))
        return 0;
    uint64_t data[WORDS];
    for (unsigned j = 0; j < WORDS; ++j)
        data[j] = atomic_load_explicit(&ring.slots[i].words[j], memory_order_relaxed);
    atomic_store_explicit(&ring.slots[i].seq, p + N, memory_order_release);
    uint64_t id = data[0] / WORDS;
    assert(id >= 1 && id <= 4);
    for (unsigned j = 0; j < WORDS; ++j) assert(data[j] == id * WORDS + j);
    assert(!(seen & (1u << id)));
    if (id & 1) assert(!(seen & (1u << (id + 1))));
    seen |= 1u << id;
    ++taken;
    return 1;
}

static void *producer(void *arg) {
    unsigned i = (uintptr_t)arg;
    unsigned a = push(2 * i + 1);
    accepted[i] = a | push(2 * i + 2);
    return 0;
}

int main(void) {
    pthread_t a, b;
    for (unsigned i = 0; i < N; ++i)
        atomic_store_explicit(&ring.slots[i].seq, UINT64_MAX, memory_order_relaxed);
    pthread_create(&a, 0, producer, (void *)0);
    pthread_create(&b, 0, producer, (void *)1);
    pop();
    pop();
    pthread_join(a, 0);
    pthread_join(b, 0);
    uint64_t head = atomic_load_explicit(&ring.head, memory_order_relaxed);
    uint64_t tail = atomic_load_explicit(&ring.tail, memory_order_relaxed);
    uint64_t drops = atomic_load_explicit(&ring.dropped, memory_order_relaxed);
    assert(tail == taken && tail <= head && head - tail <= N);
    assert(taken + (head - tail) + drops == 4);
    for (unsigned i = 0; i < N; ++i) pop();
    assert(!pop() && taken == head && taken + drops == 4);
    assert(seen == (accepted[0] | accepted[1]));
    return 0;
}
