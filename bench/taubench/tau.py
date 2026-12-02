"""Run the tau2 CLI, with the Tribrach policy guard when TAU_GUARD=1.

  TAU_GUARD=1 GUARD_LOG=guard.jsonl python tau.py run --domain airline ...
"""
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import guard  # noqa: F401  (installs itself when TAU_GUARD=1)
from tau2.cli import main

if __name__ == "__main__":
    sys.exit(main())
