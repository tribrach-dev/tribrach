import Booking

/-- `lake exe cards [--write PATH | --check PATH | --json]`. -/
def main (args : List String) : IO UInt32 := Booking.setup.mainWith Booking.concurrency args
