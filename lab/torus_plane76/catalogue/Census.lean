-- SPDX-License-Identifier: Apache-2.0
import Catalogue

open TorusReducible.Plane

/-- These output counts exercise the enumerator independently of the proof of coverage. -/
def tally (k : Nat) : Nat × Nat := ((rawCaps k).length, (catalogue k).length)
#eval tally 9
#eval tally 8
