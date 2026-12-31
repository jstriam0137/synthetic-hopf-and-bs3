"""Check the statement table or replay the full proofs on Linux or WSL."""
import runpy
from pathlib import Path


if __name__ == "__main__":
    script = Path(__file__).resolve().parent / "stable-stems/through-twenty/replay.py"
    replay = runpy.run_path(str(script))
    replay["main"]()
