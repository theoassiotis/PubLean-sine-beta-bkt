/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.MomentAssembly







 

@[expose] public section

namespace CBetaE

/-- Proposition 2.8 with the cited Proposition 2.3 retained as an explicit input. -/
theorem proposition_2_8 (N k q : ℕ) (_hN : 0 < N) (_hk : 0 < k) (_hq : 0 < q)
    {beta : ℝ} (hb : 0 < beta)
    (hM : ∀ t : Fin k → Angle,
      (mixedMoment (N := N) q beta hb t : ℂ) = jackMomentIntegrand N k q beta hb t) :
    cbetaMoment N k q beta hb = ∑ b : IPattern N k q, b.val.weight (2 / beta) := by
  exact moment_eq_paired_of_matsumoto N k q hb hM

end CBetaE

end
