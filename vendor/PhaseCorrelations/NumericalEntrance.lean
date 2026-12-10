module

public import PhaseEntrance
public import CountLaws
public import SineBetaMom.LiValkoPhaseChecked

/-! Choose actual MoM phase models on the common BKT Brownian path law. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open MeasureTheory ProbabilityTheory
open SineBetaBKT.CappedBrownianShift SineBetaBKT.PhasePalmCount

namespace SineBetaBKT.MoMReuse

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}

/-- The ordered phase and the numerical count laws are obtained from the same MoM model. -/
def numericalPhaseEntranceOfPhaseModel
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {a : ℝ} (ha : 0 < a) {M : SineBetaMom.PhaseModel} (hM : SineBetaMom.IsPhaseModel M (2*a) a) :
    NumericalPhaseEntrance.{0} (P := P) (hB := hB) (hC := hC) a (fun x => M.law.map (M.phase x 0)) := by
  let _ : IsProbabilityMeasure M.law := hM.1
  exact {
    Sample := M.Sample
    law := M.law
    entrance := actualPhaseEntranceOfPhaseModel (hB := hB) (hC := hC) hBC ha hM
    rationalOrder := fun u v _ huv =>
      (SineBetaMom.ae_terminalPhase_monotone hM (mul_pos two_pos ha) ha.le).mono
        fun _ hm => hm (Rat.cast_le.mpr huv.le)
    countLaws := anchored_count_laws_of_mom ha hM
  }

/-- One actual canonical Brownian law serves the MoM phase models at all positive couplings. -/
theorem exists_numerical_phase_entrances_of_mom :
    ∃ (Q : Measure ContinuousPairPath), IsProbabilityMeasure Q ∧
      ∃ (hR : IsBrownianReal continuousFirstDriver Q) (hI : IsBrownianReal continuousSecondDriver Q),
        IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) Q ∧
        ∃ ν : ℝ → ℝ → Measure ℝ, ∀ a, 0 < a →
          Nonempty (NumericalPhaseEntrance.{0} (P := Q) (hB := hR) (hC := hI) a (ν a)) := by
  classical
  have hModels (a : ℝ) (ha : 0 < a) :
      ∃ M : SineBetaMom.PhaseModel, SineBetaMom.IsPhaseModel M (2*a) a :=
    SineBetaMom.phaseExistence_checked (2*a) a (mul_pos two_pos ha) ha.le
  choose M hM using hModels
  let _ : IsProbabilityMeasure (M 1 zero_lt_one).law := (hM 1 zero_lt_one).1
  obtain ⟨Q,hQ,hR,hI,hRI⟩ := exists_canonicalPairLaw (hM 1 zero_lt_one).2.1
  let _ : IsProbabilityMeasure Q := hQ
  let ν (a x : ℝ) : Measure ℝ :=
    if ha : 0 < a then (M a ha).law.map ((M a ha).phase x 0) else Measure.dirac 0
  refine ⟨Q,hQ,hR,hI,hRI,ν,?_⟩
  intro a ha
  have hν : ν a = fun x => (M a ha).law.map ((M a ha).phase x 0) := by
    funext x
    simp [ν,ha]
  rw [hν]
  exact ⟨numericalPhaseEntranceOfPhaseModel (hB := hR) (hC := hI) hRI ha (hM a ha)⟩

end SineBetaBKT.MoMReuse
