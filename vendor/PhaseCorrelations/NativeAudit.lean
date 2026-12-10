module

import NativeSineBeta
import Theorem11Receiving
open MeasureTheory ProbabilityTheory SineBetaBKT SineBetaBKT.CappedBrownianShift

example (β : ℝ) (hβ : 0 < β) : ∃ P : Measure Configuration, IsSineBeta β P :=
  DLRReuse.exists_isSineBeta_of_dlr β hβ

example : sineBetaLawStatement := DLRReuse.sineBetaLawStatement_of_dlr

example {β : ℝ} (hβ : 0 < β) {P : Measure Configuration} (hP : IsSineBeta β P) (t : ℝ) :
    P.map (mapConfiguration (Homeomorph.subRight t)) = P :=
  DLRReuse.isSineBeta_map_translate hβ hP t

example {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
    {hB : IsBrownianReal continuousFirstDriver P}
    {hC : IsBrownianReal continuousSecondDriver P}
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {ν : ℝ → ℝ → Measure ℝ}
    (hPhase : ∀ a, 0 < a →
      Nonempty (NumericalPhaseEntrance (P := P) (hB := hB) (hC := hC) a (ν a)))
    (hSq : ∀ a, 0 < a → HasCircularCompactPairSquareBound (2*a)) :
    sineBetaLawStatement ∧ theorem11Statement :=
  ⟨DLRReuse.sineBetaLawStatement_of_dlr,
    SelbergReceiving.theorem11_of_numerical_phase_entrances_and_square_bounds hBC hPhase hSq⟩

#print axioms SineBetaDLR.nativeHuaPickrellCayleyRow_ae_tendsto
#print axioms SineBetaDLR.canonicalDLR_nativeHuaPickrell
#print axioms SineBetaDLR.CanonicalDLR.ae_simple
#print axioms DLRReuse.exists_isSineBeta_of_dlr
#print axioms DLRReuse.sineBetaLawStatement_of_dlr
#print axioms DLRReuse.isSineBeta_map_translate
