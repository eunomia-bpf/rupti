#ifndef RUPTI_PMA_PACKET_H
#define RUPTI_PMA_PACKET_H
#include "rupti.h"
#include <errno.h>
#include <string.h>

/* The wire format has 11 ID bits. Check the programmed logical topology
 * before touching a reassembly slot, even for a drop notification. */
static inline int blackwell_packet(const uint8_t *data, size_t len,
                                   const uint16_t *counts, size_t gpcs,
                                   rupti_partial states[2048], rupti_pc out[4],
                                   uint32_t *dropped) {
    if (len < 32) return -EMSGSIZE;
    uint32_t word, id;
    memcpy(&word, data + 4, sizeof(word));
    id = ((word >> 8) & 255) | ((word >> 17) & 1792);
    if ((id >> 5) >= gpcs || ((id >> 1) & 15) >= counts[id >> 5]) return -ERANGE;
    return rupti_pc_packet(data, states, 1, out, &id, dropped);
}
#endif
