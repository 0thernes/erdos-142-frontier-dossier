/- Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0 -/
import EndFinite
import EndLimit
import GoodPowers

set_option autoImplicit false
namespace EdgeTransfer.Parity
open Filter

/-- For arbitrarily large lengths the reciprocal-density discrepancy
is at most one plus any prescribed positive tolerance. -/
theorem triple_liminf :
    liminf (fun n : ℕ => (n : ℝ) / cutoff 3 n - (n : ℝ) / size 3 n) atTop ≤ 1 :=
  end_liminf end_finite good_powers

end EdgeTransfer.Parity
#print axioms EdgeTransfer.Parity.triple_liminf
