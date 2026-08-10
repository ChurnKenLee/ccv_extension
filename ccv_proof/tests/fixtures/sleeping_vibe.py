from __future__ import annotations

import json
import os
from pathlib import Path
import time


Path(os.environ["LEANSTRAL_TEST_PID_FILE"]).write_text(
    str(os.getpid()), encoding="utf-8"
)
print(json.dumps({"role": "assistant", "content": "starting"}), flush=True)
time.sleep(30)
