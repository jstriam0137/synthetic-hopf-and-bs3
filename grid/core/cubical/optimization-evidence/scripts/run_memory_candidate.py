"""Run one clean source-locked Agda test with host telemetry and dashboard reporting."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve(strict=True)
manifest = hashlib.sha256((root/"manifest.json").read_bytes()).hexdigest()
if manifest != sys.argv[2] or not (here/"sources"/("cubical-memory-"+manifest[:12]+".tar.gz.json")).is_file():
    raise ValueError("Candidate source digest differs")
tag = "memory-" + datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
results = here/"runs"/tag
env = {**os.environ,"PYTHONDONTWRITEBYTECODE":"1"}
driver = subprocess.Popen([sys.executable,str(here/"measure.py"),str(root),str(results)],env=env)
while driver.poll() is None and not (results/"state.json").is_file():
    time.sleep(.1)
if not (results/"state.json").is_file():
    raise RuntimeError("Missing run state")
def win(path):
    return subprocess.check_output(["wslpath","-w",str(path)],text=True).strip()
host = subprocess.Popen(["/mnt/c/Windows/System32/WindowsPowerShell/v1.0/powershell.exe",
     "-NoProfile","-NonInteractive","-WindowStyle","Hidden","-ExecutionPolicy","Bypass",
     "-File",win(here/"host_memory.ps1"),"-RunDirectory",win(results)],env=env)
dashboard = subprocess.Popen([sys.executable,str(here/"dashboard.py"),str(results)],env=env)
print(tag,manifest,driver.pid,host.pid,dashboard.pid,flush=True)
rc = driver.wait()
telemetry = [host.wait(timeout=90),dashboard.wait(timeout=90)]
if any(telemetry):
    raise RuntimeError("Telemetry or dashboard needs inspection: "+str(telemetry))
sys.exit(rc)
