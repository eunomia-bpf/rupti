#ifndef RUPTI_CUDA_CONTEXT_H
#define RUPTI_CUDA_CONTEXT_H
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* NV_CHANNEL_GROUP_ALLOCATION_PARAMETERS */
typedef struct {
    uint32_t hObjectError, hObjectEccError, hVASpace, engineType;
    uint8_t plugin, pad[3];
} nv_channel_group_t;
_Static_assert(sizeof(nv_channel_group_t) == 20 && offsetof(nv_channel_group_t, engineType) == 12,
               "channel group allocation");

// Only the probe executable interposes ioctl. Keep ownership in CUDA.
typedef struct {
    int fd;
    uint32_t client, device, subdevice, tsg, instance;
    struct {
        uint32_t device, subdevice, instance;
    } gpu[32];
} CudaBinding;

static void allocation(CudaBinding *ctx, int fd, const void *data, size_t size) {
    if (!data || (size != 32 && size != 48))
        return;
    // Serialized parameters are not native allocation structures.
    if (size == 48) {
        uint32_t flags;
        memcpy(&flags, (const uint8_t *)data + 36, sizeof flags);
        if (flags)
            return;
    }
    uint32_t status, fields[4];
    memcpy(&status, (const uint8_t *)data + (size == 32 ? 28 : 40), sizeof status);
    if (status)
        return;
    memcpy(fields, data, sizeof fields);
    if (!fields[0] || !fields[2])
        return;
    uint32_t len;
    uintptr_t params;
    memcpy(&len, (const uint8_t *)data + (size == 32 ? 24 : 32), sizeof len);
    memcpy(&params, (const uint8_t *)data + 16, sizeof params);
    if (fields[3] == 0x80 && params && (!len || len >= sizeof(uint32_t))) {
        if (ctx->fd != fd || ctx->client != fields[0])
            *ctx = (CudaBinding){.fd = fd, .client = fields[0]};
        for (size_t i = 0; i < 32; ++i) {
            if (ctx->gpu[i].device && ctx->gpu[i].device != fields[2])
                continue;
            ctx->gpu[i].device = fields[2];
            ctx->gpu[i].subdevice = 0;
            memcpy(&ctx->gpu[i].instance, (const void *)params, sizeof ctx->instance);
            if (!ctx->device || (!ctx->tsg && !ctx->gpu[i].instance)) {
                ctx->device = fields[2];
                ctx->instance = ctx->gpu[i].instance;
                ctx->subdevice = 0;
            }
            return;
        }
    }
    if (ctx->fd != fd || ctx->client != fields[0] || !fields[1])
        return;
    for (size_t i = 0; i < 32; ++i) {
        if (ctx->gpu[i].device != fields[1])
            continue;
        if (fields[3] == 0x2080) {
            ctx->gpu[i].subdevice = fields[2];
            if (ctx->device == fields[1])
                ctx->subdevice = fields[2];
        }
        if (fields[3] == 0xa06c && (!ctx->tsg || (ctx->instance && !ctx->gpu[i].instance))) {
            if (!params || (len && len < sizeof(nv_channel_group_t)))
                return;
            nv_channel_group_t group;
            memcpy(&group, (const void *)params, sizeof group);
            if (group.engineType == 1) {
                ctx->device = fields[1];
                ctx->instance = ctx->gpu[i].instance;
                ctx->subdevice = ctx->gpu[i].subdevice;
                ctx->tsg = fields[2];
            }
        }
        return;
    }
}

#endif
