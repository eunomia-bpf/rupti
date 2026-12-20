// Minimal device discovery for the optional PyTorch simulation.
#include <cuda_runtime_api.h>
#include <string.h>

cudaError_t cudaGetDeviceCount(int *count) {
  *count = 1;
  return cudaSuccess;
}
cudaError_t cudaGetDevice(int *index) {
  *index = 0;
  return cudaSuccess;
}
cudaError_t cudaSetDevice(int index) {
  return index ? cudaErrorInvalidDevice : cudaSuccess;
}
cudaError_t cudaDeviceSynchronize(void) { return cudaSuccess; }
cudaError_t cudaGetLastError(void) { return cudaSuccess; }
cudaError_t cudaGetDeviceProperties(struct cudaDeviceProp *p, int device) {
  if (device)
    return cudaErrorInvalidDevice;
  memset(p, 0, sizeof *p);
  strcpy(p->name, "simulation");
  p->multiProcessorCount = 8;
  p->major = 9;
  p->maxThreadsPerBlock = 1024;
  p->maxThreadsPerMultiProcessor = 2048;
  p->warpSize = 32;
  p->regsPerMultiprocessor = 65536;
  p->regsPerBlock = 65536;
  p->sharedMemPerMultiprocessor = 65536;
  p->sharedMemPerBlock = 16384;
  p->totalGlobalMem = 1ul << 30;
  return cudaSuccess;
}
int cuDevicePrimaryCtxGetState(int dev, unsigned *flags, int *on) {
  *flags = 0;
  *on = 1;
  return dev != 0;
}
cudaError_t cudaDeviceGetAttribute(int *v, enum cudaDeviceAttr a, int d) {
  (void)a;
  (void)d;
  *v = 1;
  return cudaSuccess;
}
cudaError_t cudaDeviceGetStreamPriorityRange(int *least, int *most) {
  *least = 0;
  *most = -1;
  return cudaSuccess;
}
cudaError_t cudaStreamIsCapturing(cudaStream_t s,
                                  enum cudaStreamCaptureStatus *state) {
  (void)s;
  *state = cudaStreamCaptureStatusNone;
  return cudaSuccess;
}
cudaError_t cudaStreamGetCaptureInfo(cudaStream_t stream,
                                     enum cudaStreamCaptureStatus *status,
                                     unsigned long long *id, cudaGraph_t *graph,
                                     const cudaGraphNode_t **deps,
                                     const cudaGraphEdgeData **edge,
                                     size_t *n) {
  (void)id;
  (void)graph;
  (void)deps;
  (void)edge;
  (void)n;
  return cudaStreamIsCapturing(stream, status);
}
