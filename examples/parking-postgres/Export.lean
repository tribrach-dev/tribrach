import ParkingStore.MigrationExport

def main (args : List String) : IO UInt32 := MigrationExport.runAll args
