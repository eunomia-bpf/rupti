// CUDA requires a live source node for executable updates. Keep a private
// source only for opt-in banking. Never retarget a removed application node.
static rupti_graph *bank(Graph *slot, size_t index) {
    return index ? &slot->extra[index - 1] : &slot->graph;
}

static void prepare_clone(Graph *slot, void *source, bool events) {
    static _Atomic(void *) clone_cache, destroy_cache, find_cache, update_cache;
    int (*clone)(void **, void *) = load_symbol(&clone_cache, "cuGraphClone", DRIVER);
    int (*find)(void **, void *, void *) =
        load_symbol(&find_cache, "cuGraphNodeFindInClone", DRIVER);
    slot->free_clone = load_symbol(&destroy_cache, "cuGraphDestroy", DRIVER);
    if (events)
        slot->retarget = load_symbol(&update_cache, "cuGraphExecEventRecordNodeSetEvent", DRIVER);
    size_t n = 0;
    if (!clone || !find || !slot->free_clone || (events && !slot->retarget) ||
        nodes((uintptr_t)source, NULL, &n) || n == 0 || n > 32 ||
        nodes((uintptr_t)source, slot->originals, &n) || n > 32)
        return;
    void *copy = NULL;
    if (clone(&copy, source))
        return;
    for (size_t i = 0; i < n; ++i) {
        void *node = NULL;
        if (find(&node, (void *)slot->originals[i], copy)) {
            slot->free_clone(copy);
            return;
        }
        slot->copies[i] = (uintptr_t)node;
    }
    slot->clone = copy;
}

static int via_source(void **out, void *source, void **error, char *log, size_t len) {
    int rc = building->instantiate(out, source, error, log, len);
    building->retained = !rc && building->clone;
    return rc;
}

static uint64_t replacement(Graph *slot, size_t index, uint64_t event) {
    for (size_t i = 0; i < slot->markers; ++i) {
        if (slot->events[0][i] == event)
            return slot->events[index][i];
    }
    return 0;
}

static void prepare_banks(Graph *slot) {
    for (size_t i = 0; i < 32; ++i) {
        rupti_graph_slot *kernel = &slot->graph.slots[i];
        for (size_t j = 0; j < slot->sources; ++j) {
            if (kernel->node == slot->copies[j])
                kernel->node = slot->originals[j];
        }
    }
    for (size_t index = 1; index < graph_banks; ++index) {
        rupti_graph *state = bank(slot, index);
        uint64_t completion = 0;
        size_t count = 0;
        while (count < slot->markers && !make_event(&slot->events[index][count]))
            ++count;
        if (count != slot->markers || (slot->graph.completion && make_event(&completion))) {
            while (count)
                drop_event(slot->events[index][--count]);
            break;
        }
        *state = slot->graph;
        state->completion = completion;
        for (size_t i = 0; i < 32; ++i) {
            rupti_graph_slot *kernel = &state->slots[i];
            if (!kernel->start)
                continue;
            kernel->start = replacement(slot, index, kernel->start);
            kernel->end = replacement(slot, index, kernel->end);
        }
        ++slot->banks;
    }
}

static bool rotate_bank(Graph *slot) {
    if (slot->banks == 1 || !bank(slot, slot->active)->pending)
        return true;
    size_t next = (slot->active + 1) % slot->banks;
    for (size_t i = 0; i < slot->markers; ++i) {
        void *node = (void *)slot->event_nodes[i];
        if (slot->retarget(slot->exec, node, (void *)slot->events[next][i])) {
            while (i) {
                --i;
                void *original = (void *)slot->events[slot->active][i];
                if (slot->retarget(slot->exec, (void *)slot->event_nodes[i], original)) {
                    slot->invalid = true;
                }
            }
            return !slot->invalid;
        }
    }
    slot->active = next;
    return true;
}
