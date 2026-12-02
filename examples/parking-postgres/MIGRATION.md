# Version 2 migration: who can write and read in each phase

Written by `lake exe export` from the reference store; see `ParkingStore/Migration.lean`. A writer writes one session (the v2 writer's car will charge). A reader decodes whole `sessions` rows strictly with its wire type: v1 has no `ev_charging`, v2 tolerant has it optional, v2 strict requires it.

| Phase | v1 writer | v2 writer |
| --- | --- | --- |
| v1 | stored; read by v1, v2 tolerant | refused (unknown-column ev_charging) |
| expand | stored; read by v1, v2 tolerant | stored; read by v2 tolerant, v2 strict |
| contract | refused (check sessions.ev_charging.notNull) | stored; read by v2 tolerant, v2 strict |

What it shows:

- **Deploy order.** The v2 writer is refused until expand has run, so the migration ships before the writer.
- **Strict old readers.** A v1 reader that decodes whole rows can't read a v2 writer's session, so readers move to v2 (tolerant) before writers do.
- **Contract breaks v1 writers.** After contract every v1 write is refused, and contract itself is refused while an old session has no answer (`contract.old-rows`), so it waits for the last v1 writer and a backfill.
- **Lost answers.** A v1 writer that rewrites a whole row during expand drops the answer, and the queue row is deleted with it (`expand.v1-rewrite-loses-answer`). A rollback to v1 drops every answer and the queue (`rollback.loses-answers`; `expand_shrink_iff` says exactly what is lost).
