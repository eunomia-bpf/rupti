"""Submit one PM trigger on the probe's own OpenRM compute queue."""
import os
import sys

os.environ["PMA"] = "0"

from tinygrad import Device
from tinygrad.runtime import ops_nv

device = Device["NV"]
if type(device.iface) is not ops_nv.NVKIface:
    raise RuntimeError("The trigger requires the OpenRM queue provider")
gpu_id = int(sys.argv[1])
for index, info in enumerate(device.iface.gpus_info):
    if info.gpu_id == gpu_id:
        device = Device[f"NV:{index}"]
        break
else:
    raise RuntimeError("The sampled GPU is unavailable to the queue provider")
method = ops_nv.nv_gpu.NVC6C0_PM_TRIGGER
if method != 0x0140:
    raise RuntimeError("Unrecognized compute trigger method")
# Initialize the channel and its compute subchannel before submitting the packet.
queue = "COMPUTE:0"
if queue not in device.fifos:
    raise RuntimeError("Missing compute queue")
device._submit_cmds(queue, *ops_nv.nvm(1, method, 0))
print("OpenRM compute PM trigger completed")
