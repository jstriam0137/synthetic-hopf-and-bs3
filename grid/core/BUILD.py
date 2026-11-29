"""Rebuild either complete synthetic Hopf library with the entry point from its tested release."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

root=Path(__file__).resolve().parent
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument("language",choices=("rocq","agda","rocq-with-manuscript"))
args=cli.parse_args()
if args.language=="agda":
    cmd=[sys.executable,"build.py"]
    work=root/"cubical/agda"
else:
    work=root/"ordinary"
    runs=work/"runs"
    runs.mkdir(exist_ok=True)
    cmd=([sys.executable,"rocq/build.py"] if args.language=="rocq" else
         [sys.executable,"build_with_manuscript.py","rocq","manuscript"])
    cmd.extend(["--jobs","6","--work-parent",str(runs)])
sys.exit(subprocess.run(cmd,cwd=work).returncode)
