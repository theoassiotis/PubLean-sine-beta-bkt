module

public import PalmFactorialDensity
public import PalmMovingCounts
public import PalmFiniteCounts
public import Theorem11Receiving

/-! The numerical phase receiver through the checked DLR reduced Palm limit. -/

@[expose] public section
set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology
open SineBetaBKT.CircularPalm SineBetaBKT.CappedBrownianShift
open SineBetaBKT.PhasePalmCount
open SineBetaBKT.Fourier SineBetaBKT.PhasePalmFourier
open SineBetaBKT.PhaseEntranceInputs

namespace SineBetaBKT.DLRReuse

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "Config" => SineBetaDLR.Configuration
local instance : TopologicalSpace Config := SineBetaDLR.Configuration.vagueTopology

private theorem count_pushforward_eq_of_tests
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {K : Ω → ℝ} {J : Ω' → ℝ} (hK : Measurable K) (hJ : Measurable J)
    (hSame : ∀ F : ℝ →ᵇ ℝ, (∫ w, F (K w) ∂μ) = ∫ z, F (J z) ∂ν) :
    μ.map K = ν.map J := by
  let A : FiniteMeasure ℝ := ⟨μ.map K,inferInstance⟩
  let B : FiniteMeasure ℝ := ⟨ν.map J,inferInstance⟩
  have he : A = B := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro F
    change (∫ w, F w ∂μ.map K) = ∫ z, F z ∂ν.map J
    rw [integral_map hK.aemeasurable F.continuous.aestronglyMeasurable,
      integral_map hJ.aemeasurable F.continuous.aestronglyMeasurable]
    exact hSame F
  exact congrArg FiniteMeasure.toMeasure he

private theorem raw_count_eq_of_same_tests {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a)
    (phase : ℝ → Ω → ℝ) (hm : ∀ x, 0 < x → Measurable (phase x))
    {S : SineBetaDLR.PointProcess} (hS : SineBetaDLR.IsStationary S) (hI : SineBetaDLR.UnitIntensity S)
    (hSimple : ∀ᵐ γ ∂(S : Measure Config), γ.Simple)
    {ρ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint ((S : Measure Config).map fromDLR) ρ)
    (u v : ℚ) (hu : 0 < u) (huv : u < v)
    (hSame : ∀ F : ℝ →ᵇ ℝ,
      (∫ w, F (terminalNumericalCount phase u v w) ∂μ.prod (terminalAngleMeasure a)) =
        ∫ γ, F (γ.count (Ioc ((u:ℝ)/(2*Real.pi)) ((v:ℝ)/(2*Real.pi))) : ℝ)
          ∂SineBetaDLR.reducedPalmMeasure S) :
    (∫⁻ w, angleCount (2*Real.pi) (phase u w.1) (phase v w.1) w.2
      ∂μ.prod (terminalAngleMeasure a)) =
      ENNReal.ofReal ((2*Real.pi)*∫ r in Ioc (u:ℝ) (v:ℝ), rawPairDensity (2*Real.pi) ρ (0,r)) := by
  let I := Ioc ((u:ℝ)/(2*Real.pi)) ((v:ℝ)/(2*Real.pi))
  let K := terminalNumericalCount phase u v
  let J (γ : Config) := (γ.count I : ℝ)
  let _ := terminalAngleMeasure_isProbability ha
  let _ := SineBetaDLR.reducedPalmMeasure_isProbability S hI
  have hK : Measurable K := terminalNumericalCount_measurable phase
    (hm u (Rat.cast_pos.mpr hu)) (hm v (Rat.cast_pos.mpr (hu.trans huv)))
  have hJ : Measurable J := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    (SineBetaDLR.Configuration.measurable_count (s := I) measurableSet_Ioc)
  have hEq := count_pushforward_eq_of_tests hK hJ hSame
  calc
    _ = ∫⁻ w, ENNReal.ofReal (K w) ∂μ.prod (terminalAngleMeasure a) := by
      simp only [K, ofReal_terminalNumericalCount]
    _ = ∫⁻ z, ENNReal.ofReal z ∂(μ.prod (terminalAngleMeasure a)).map K :=
      (lintegral_map ENNReal.measurable_ofReal hK).symm
    _ = ∫⁻ γ, ENNReal.ofReal (J γ) ∂SineBetaDLR.reducedPalmMeasure S := by
      rw [hEq, lintegral_map ENNReal.measurable_ofReal hJ]
    _ = _ := by
      simp only [J, ENNReal.ofReal_natCast]
      exact palm_raw_interval_mean hS hI hSimple hρ (Rat.cast_le.mpr huv.le)

private def retainedEndpoint (n : ℕ) (u : ℝ) : ℝ :=
  (((n+1:ℕ):ℝ)/(n:ℝ)) * (u/(2*Real.pi))

private theorem retainedEndpoint_tendsto (u : ℝ) :
    Tendsto (fun n : ℕ => retainedEndpoint n u) atTop (𝓝 (u/(2*Real.pi))) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x := (1:ℝ))).add hi |>.mul_const (u/(2*Real.pi))
  rw [add_zero,one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold retainedEndpoint
  push_cast
  rw [add_div,div_self hn0,one_div]

private theorem numerical_palm_tendsto_of_vague {Pn : ℕ → ProbabilityMeasure Config}
    {P : ProbabilityMeasure Config} (hP : Tendsto Pn atTop (𝓝 P)) {u v : ℝ} (huv : u < v)
    (hZero : ∀ᵐ γ ∂(P : Measure Config), γ.measure {u/(2*Real.pi)} = 0 ∧
      γ.measure {v/(2*Real.pi)} = 0) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ γ, F (γ.count (Ioc (retainedEndpoint n u) (retainedEndpoint n v)) : ℝ)
      ∂(Pn n : Measure Config)) atTop
      (𝓝 (∫ γ, F (γ.count (Ioc (u/(2*Real.pi)) (v/(2*Real.pi))) : ℝ) ∂(P : Measure Config))) := by
  have h := tendsto_count_Ioc_laws_of_moving_endpoints hP
    ((div_lt_div_iff_of_pos_right Real.two_pi_pos).mpr huv)
    (retainedEndpoint_tendsto u) (retainedEndpoint_tendsto v) hZero
  let G := F.compContinuous ⟨(fun n : ℕ => (n:ℝ)), continuous_of_discreteTopology⟩
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h G
  have he (Q : ProbabilityMeasure Config) (a b : ℝ) :
      (∫ n, G n ∂((Q.map (fun γ => γ.count (Ioc a b))) : Measure ℕ)) =
        ∫ γ, F (γ.count (Ioc a b) : ℝ) ∂(Q : Measure Config) := by
    exact integral_map (SineBetaDLR.Configuration.measurable_count measurableSet_Ioc).aemeasurable
       G.continuous.aestronglyMeasurable
  simpa only [he] using ht


/-- The DLR reduced Palm weak limit identifies the physical numerical
Palm law directly from the matching finite distributions. -/
theorem rawPalmRationalAngleCounts_of_dlr {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a)
    (phase : ℝ → Ω → ℝ) (hm : ∀ x, 0 < x → Measurable (phase x))
    (hCounts : HasAnchoredPositiveRationalNumericalCountLawLimit (2*a)
      (μ.prod (terminalAngleMeasure a)) (terminalNumericalCount phase))
    {Q : Measure Configuration} (hQ : IsSineBeta (2*a) Q)
    {ρ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint Q ρ) :
    HasRawPalmRationalAngleCounts (μ := μ) a phase ρ := by
  have hβ : 0 < 2*a := mul_pos two_pos ha
  let S := SineBetaDLR.nativeHuaPickrellSineBeta (2*a) hβ
  have hSource : SineBetaDLR.IsSineBeta (2*a) S := SineBetaDLR.isSineBeta_nativeHuaPickrell _ hβ
  have hV := SineBetaDLR.LogarithmicCircularCumulativeBound.linearCircularArcCountBound
    ((SineBetaDLR.angularCircularVarianceBound_cbeta hβ).logarithmicCircularCumulativeBound hβ) hβ
  let hI := hSource.unitIntensity_of_linearCircularArcCountBound hβ hV
  have hSimple : ∀ᵐ γ ∂(S : Measure Config), γ.Simple :=
    (SineBetaDLR.canonicalDLR_nativeHuaPickrell _ hβ).ae_simple
  have hρ' : IsContinuousFactorialTwoPoint ((S : Measure Config).map fromDLR) ρ := by
    change IsContinuousFactorialTwoPoint (nativeSineBetaLaw (2*a) hβ) ρ
    exact (isSineBeta_unique hQ (isSineBeta_nativeSineBetaLaw (2*a) hβ)) ▸ hρ
  have hS := hSource.isStationary hβ
  intro u v hu huv
  have hZero := (palm_ae_no_atom hS hI hSimple hρ' ((u:ℝ)/(2*Real.pi))).and
    (palm_ae_no_atom hS hI hSimple hρ' ((v:ℝ)/(2*Real.pi)))
  have hPLim := hSource.tendsto_periodicCircular_reducedPalm_of_arcVariance hβ hV
  apply raw_count_eq_of_same_tests ha phase hm hS hI hSimple hρ' u v (Rat.cast_pos.mp hu) huv
  intro F
  have hOriginal := hCounts u v (Rat.cast_pos.mp hu) huv F
  have hAlt := numerical_palm_tendsto_of_vague hPLim (Rat.cast_lt.mpr huv) hZero F
  apply tendsto_nhds_unique hOriginal
  apply hAlt.congr'
  filter_upwards [eventually_anchored_count_eq_periodicPalm hβ (u:ℝ) (v:ℝ) hu] with n hn
  exact (hn F).symm

universe u

variable {P : Measure ContinuousPairPath}
variable {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}

/-- The exact BKT theorem from the actual numerical phase entrances and
the checked DLR reduced Palm limit. -/
theorem theorem11_of_dlr_and_numerical_phase_entrances [IsProbabilityMeasure P]
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {ν : ℝ → ℝ → Measure ℝ}
    (hPhase : ∀ a, 0 < a → Nonempty (NumericalPhaseEntrance.{u} (P := P) (hB := hB) (hC := hC) a (ν a))) :
    theorem11Statement := by
  have hSource (a : ℝ) (ha : 0 < a) :
      (∀ x, 0 < x → IsProbabilityMeasure (ν a x)) ∧
      HasPhaseItoExpectationEquation a (ν a) ∧
      (∀ n : ℤ, Tendsto (fun x => phaseMoments (ν a) x n) (𝓝[>] (0:ℝ)) (𝓝 1)) ∧
      HasAllPowerBounds (phaseMoments (ν a)) 0 := by
    obtain ⟨S⟩ := hPhase a ha
    let _ := S.sampleMeasurable
    let _ := S.lawProbability
    exact ⟨S.entrance.probability, S.entrance.ito_expectation (hBC := hBC),
      S.entrance.entrance_moments ha, lemma31_all_power_bounds hBC ha S.entrance⟩
  have hPalm : HasQuValkoPalmWeightDensity ν := by
    intro a ha Q hQ ρ hρ x hx
    obtain ⟨S⟩ := hPhase a ha
    let _ := S.sampleMeasurable
    let _ := S.lawProbability
    have hCount := rawPalmRationalAngleCounts_of_dlr ha _
      (fun r hr => S.entrance.measurable_phase r hr 0) S.countLaws hQ hρ
    exact continuous_rawPairDensity_of_rational_angle_counts S.entrance ha hBC hρ S.rationalOrder hCount hx
  exact theorem11_of_phase_laws_and_selbergLeading
    (fun a ha => (hSource a ha).1) (fun a ha => (hSource a ha).2.1)
      (fun a ha => (hSource a ha).2.2.1) (fun a ha => (hSource a ha).2.2.2) hPalm
      SelbergReceiving.hasForresterEvenLeadingTerm

end

end SineBetaBKT.DLRReuse
