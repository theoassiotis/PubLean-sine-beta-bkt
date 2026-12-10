module

public import DensityVague
public import FiniteLaws
public import SineBetaMom.LiValkoPhaseChecked

/-! The actual MoM finite compact-test limits identify a continuous density
for every BKT weak Sineβ realization. The coordinate conversion is exact. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Filter MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction CompactlySupported NNReal Topology

namespace SineBetaBKT.MoMReuse

/-- The genuine checked MoM input supplies the raw compact pair square bound. -/
theorem hasRawCircularCompactPairSquareBound_mom {β : ℝ} (hβ : 0 < β) :
    HasRawCircularCompactPairSquareBound β := by
  have hUniform := SineBetaMom.finiteScaledCorrelationUniform_of_lemma2_6_theorem2_11
    SineBetaMom.prove_lemma2_6 SineBetaMom.prove_theorem2_11
  have hSq := SineBetaMom.finiteCorrelationTestSquareBound_of_uniform hUniform hβ 2
  intro f
  obtain ⟨M,hM,hB⟩ := hSq f
  refine ⟨M,hM,?_⟩
  filter_upwards [hB] with N hN
  simpa only [circularAngleMeasure_eq_mom_circularLaw hβ N,
    SineBetaMom.finiteCorrelationTest,SineBetaMom.finiteFactorialSum] using hN

/-- The same actual finite bound in the unit-intensity BKT coordinates. -/
theorem hasCircularCompactPairSquareBound_mom {β : ℝ} (hβ : 0 < β) :
    HasCircularCompactPairSquareBound β :=
  hasCircularCompactPairSquareBound_of_raw hβ (hasRawCircularCompactPairSquareBound_mom hβ)

/-- The checked operator/phase construction supplies the precise Jacobi-to-zeta
coupling used in Proposition 2.15, without an external coupling premise. -/
theorem jacobiZetaCouplingExistence_mom : SineBetaMom.jacobiZetaCouplingExistence :=
  SineBetaMom.jacobiZetaCouplingExistence_of_liValkoSecularReference
    (SineBetaMom.liValkoSecularReference_of_pointwiseDeterminant
      (SineBetaMom.liValkoPointwiseDeterminantReference_of_sharp
        (SineBetaMom.liValkoPointwiseSecularReference_of_operatorAndPhase
          SineBetaMom.liValkoOperatorAndPhaseReference_checked)
        SineBetaMom.prove_theorem2_11))
    SineBetaMom.realZeroCartwrightFactorization_checked
    SineBetaMom.prove_phaseCountLawUnique SineBetaMom.prove_theorem2_11

/-- Proposition 2.15 gives a continuous raw two-coordinate limit for the
literal finite ordered statistic. All stochastic construction inputs are discharged. -/
theorem exists_raw_twoPoint_test_limit {β : ℝ} (hβ : 0 < β) :
    ∃ R : (Fin 2 → ℝ) → ℝ, Continuous R ∧
      ∀ f : (Fin 2 → ℝ) →C_c ℝ≥0,
        Tendsto (fun N => ∫ θ, SineBetaMom.finiteCorrelationTest (N := N) f θ
          ∂SineBetaMom.circularLaw β N) atTop (𝓝 (∫ x, (f x : ℝ) * R x)) := by
  have hm : 0 < (2 : ℕ) := by decide
  have hδ : 0 < (2 : ℝ)*β/2 := by positivity
  obtain ⟨P,ζ,hP,hζ⟩ := SineBetaMom.zetaExistence_checked β ((2 : ℝ)*β/2) hβ hδ
  obtain ⟨C⟩ := jacobiZetaCouplingExistence_mom β ((2 : ℝ)*β/2) hβ hδ P ζ hP hζ
  obtain ⟨S,hS⟩ := SineBetaMom.phaseExistence_checked β 0 hβ le_rfl
  obtain ⟨L⟩ := SineBetaMom.sineBetaFactorialLocalLimitExistence_checked β 2 hβ hm S hS
  let R := SineBetaMom.correlationFormula hm P ζ β (SineBetaMom.correlationConstantDysonProposal β 2)
  have hRegular := SineBetaMom.correlationFactor_regular_of_coupling hm hβ C
    SineBetaMom.prove_theorem2_11 hP hζ
  have hR : Continuous R := SineBetaMom.continuous_correlationFormula_of_factor hm hβ.le _ hRegular.2.1
  refine ⟨R,hR,fun f => ?_⟩
  have hUniform := SineBetaMom.finiteScaledCorrelationUniform_of_lemma2_6_theorem2_11
    SineBetaMom.prove_lemma2_6 SineBetaMom.prove_theorem2_11
  have hSq := SineBetaMom.finiteCorrelationTestSquareBound_of_uniform hUniform hβ 2
  have h := SineBetaMom.proposition2_15_of_localLimit hm hβ hS C L
    SineBetaMom.prove_theorem2_11 SineBetaMom.prove_lemma2_6 hP hζ hSq f
  have hLimit := h.1
  rw [h.2] at hLimit
  exact hLimit.congr' ((eventually_gt_atTop (2 : ℕ)).mono fun N hN =>
    (SineBetaMom.finiteCorrelationTestIdentity_checked hβ.le N hN f).symm)

 
theorem exists_unit_twoPoint_test_limit {β : ℝ} (hβ : 0 < β) :
    ∃ ρ : ℝ × ℝ → ℝ, Continuous ρ ∧ CircularPalm.HasCircularFactorialTestLimit β ρ := by
  obtain ⟨R,hR,hLim⟩ := exists_raw_twoPoint_test_limit hβ
  refine ⟨unitPairDensity R,continuous_unitPairDensity hR,fun f hf => ?_⟩
  have h := hLim (rawPairTest f)
  rw [integral_rawPairTest f hf R] at h
  apply h.congr
  intro N
  symm
  rw [← circularAngleMeasure_eq_mom_circularLaw hβ N]
  apply integral_congr_ae
  filter_upwards [circularAngleMeasure_ae_injective N hβ] with θ hθ
  exact pairSum_eq_rawPairTest hθ f hf


 
theorem continuousFactorialTwoPointStatement_mom : continuousFactorialTwoPointStatement :=
  continuousFactorialTwoPointStatement_of_finite_test_limits
    (fun _ hβ => hasCircularCompactPairSquareBound_mom hβ)
    (fun _ hβ => exists_unit_twoPoint_test_limit hβ)

end SineBetaBKT.MoMReuse
