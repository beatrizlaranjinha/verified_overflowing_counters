
The objective of this work is to formally specify and verify a **sequence of bounded counters** using **VeriFast**, as part of the Software Verification course at NOVA FCT.

The project focuses on verifying sequential and concurrent counter operations through Separation Logic, representation predicates, preconditions, postconditions, monitors, and conditions.

- `src/CounterSequence.java` — Sequential counter implementation and formal specifications.
- `src/CCSeq.java` — Concurrent counter sequence using monitors and conditions.
- `report/` — Typst report explaining the specifications and verification decisions.

> [!NOTE]
> It is important that arithmetic checking is disabled on the Verifast IDE; our verification won't pass otherwise. This is intentional, as these strict arithmetic checks were not required by our project's specification.
