import AdjacentBridge
import PersistentGap
import KelleyBound

/-! Connect the quantitative three-term estimate to the interval maxima.
The conclusion contains no analytic hypothesis. -/

namespace Splice
open Filter

theorem sp35_complete :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 4096 ∧ TailLead k ∧
      Tendsto (fun n : ℕ => r (k+1) n - r k n) atTop atTop := by
  obtain ⟨c, hc, upper⟩ := explicit_kelley
  apply Rankin.sp35 hc
  simpa only [r_three_eq_rothNumberNat] using upper

#print axioms sp35_complete
end Splice

theorem Adjacent.sp35_complete :
    ∃ k, 3 ≤ k ∧ k ≤ 4096 ∧ ∀ b, ∃ n, ∀ N ≥ n,
      Adjacent.r k N + b ≤ Adjacent.r (k+1) N :=
  Adjacent.sp35_of_roth_upper explicit_kelley

#print axioms Adjacent.sp35_complete
