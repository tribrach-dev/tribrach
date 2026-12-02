import Tribrach.Readiness

/-- `lake exe tribrach-ready SPEC.json REPORT.json… [--json] [--strict]`:
see `Tribrach.Readiness.main`. -/
def main (args : List String) : IO UInt32 := Tribrach.Readiness.main args
