// A delivered replay behind an earlier pending head must not count as lost.
#include "cupti_test.h"

void publish_stamp(void);
void refuse_stamp_copy(void);
static U selected, records;

static void request(uint8_t **p, size_t *cap, size_t *max) {
    *cap = 1 << 20;
    *p = malloc(*cap);
    assert(*p);
    *max = 0;
}

static void complete(Handle ctx, U stream, uint8_t *p, size_t cap, size_t used) {
    assert(!ctx && !stream && used <= cap);
    for (void *record = NULL; !cuptiActivityGetNextRecord(p, used, &record);) {
        U kind, sid;
        memcpy(&kind, record, sizeof kind);
        memcpy(&sid, (uint8_t *)record + 48, sizeof sid);
        assert(kind == 10 && sid == selected);
        ++records;
    }
    free(p);
}

int main(void) {
    Handle exec, ctx = (Handle)8, second = (Handle)27;
    size_t drops;
    assert(!cuptiActivityRegisterCallbacks(request, complete));
    assert(!cuptiActivityEnable(10));
    assert(!cuptiGetStreamId(ctx, second, &selected) && selected);
    assert(!cuGraphInstantiate(&exec, (Handle)8, NULL, NULL, 0));
    assert(!cuGraphLaunch(exec, STREAM));
    publish_stamp();
    assert(!cuGraphLaunch(exec, second));
    assert(!cuptiActivityFlush(ctx, selected, 0) && records == 8);
    assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &drops) && !drops);
    refuse_stamp_copy();
    assert(!cuptiActivityFlushAll(0) && records == 8);
    assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &drops) && drops == 1);
    assert(!cuGraphExecDestroy(exec) && records == 8);
    assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &drops) && !drops);
    assert(!cuptiFinalize());
}
