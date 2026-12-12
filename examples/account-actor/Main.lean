import Account

/-- `lake exe cards [--write PATH | --check PATH | --json]`. -/
def main (args : List String) : IO UInt32 := Account.setup.mainWith Account.concurrency args
