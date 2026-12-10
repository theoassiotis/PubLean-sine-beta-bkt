module

public import SineBetaBKT.PhaseEntranceAdapter
public import SineBetaMom.Processes
public import SineBetaMom.PhaseTimeTranslationLaw
public import SineBetaMom.PhaseNoiseMoments
public import SineBetaMom.PhasePullback
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Receiving the actual MoM phase equation as BKT entrance data. The planar
Brownian coordinates are identified with the real and imaginary parts of one
complex source; no phase derivative or additional source equation is assumed. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology
open SineBetaBKT.PhaseEntranceFuture SineBetaBKT.PhaseEntranceReceiving
open SineBetaBKT.PhaseEntranceInputs SineBetaBKT.CappedBrownianShift
open MatrixBougerol.RelativeNullAugmentation

namespace SineBetaBKT.MoMReuse

/-- The literal two-real-coordinate source, in the BKT complex convention. -/
def complexNoise (M : SineBetaMom.PhaseModel) (t : ℝ) (w : M.Sample) : ℂ :=
  Complex.equivRealProdCLM.symm (M.noise t w)

theorem complexNoise_increment (M : SineBetaMom.PhaseModel) (s t : ℝ) (w : M.Sample) :
    complexNoise M t w-complexNoise M s w =
      Complex.measurableEquivRealProd.symm (SineBetaMom.noiseIncrement M s t w) := by
  apply Complex.ext <;> rfl

theorem complexNoise_increment_coordinates (M : SineBetaMom.PhaseModel) (s t : ℝ) :
    (fun w => ((complexNoise M t w-complexNoise M s w).re,
      (complexNoise M t w-complexNoise M s w).im)) = SineBetaMom.noiseIncrement M s t := by
  funext w
  rfl

theorem complexNoise_increment_comap (M : SineBetaMom.PhaseModel) (s t : ℝ) :
    MeasurableSpace.comap (fun w => complexNoise M t w-complexNoise M s w) (borel ℂ) =
      MeasurableSpace.comap (SineBetaMom.noiseIncrement M s t) inferInstance := by
  have he : (fun w => complexNoise M t w-complexNoise M s w) =
      Complex.measurableEquivRealProd.symm ∘ SineBetaMom.noiseIncrement M s t :=
    funext (complexNoise_increment M s t)
  rw [he,← MeasurableSpace.comap_comp]
  congr 1
  rw [← BorelSpace.measurable_eq]
  exact Complex.measurableEquivRealProd.symm.measurableEmbedding.comap_eq

/-- Both source contracts use the same past increments, including negative times. -/
theorem incrementPast_complexNoise (M : SineBetaMom.PhaseModel) (t : ℝ) :
    incrementPast (complexNoise M) t = SineBetaMom.noisePast M t := by
  unfold incrementPast SineBetaMom.noisePast
  apply le_antisymm
  · apply iSup_le
    intro p
    rw [complexNoise_increment_comap]
    exact le_iSup_of_le p.val.1 (le_iSup_of_le p.val.2
      (le_iSup_of_le p.property.1 (le_iSup_of_le p.property.2 le_rfl)))
  · apply iSup_le
    intro s
    apply iSup_le
    intro u
    apply iSup_le
    intro hsu
    apply iSup_le
    intro hut
    apply le_iSup_of_le ⟨(s,u),hsu,hut⟩
    rw [complexNoise_increment_comap]

theorem measurable_complexNoise {M : SineBetaMom.PhaseModel}
    (hN : SineBetaMom.IsBrownianNoise M) (t : ℝ) : Measurable (complexNoise M t) :=
  Complex.equivRealProdCLM.symm.continuous.measurable.comp (hN.1 t)

theorem continuous_complexNoise {M : SineBetaMom.PhaseModel}
    (hN : SineBetaMom.IsBrownianNoise M) :
    ∀ᵐ w ∂M.law, Continuous (fun t => complexNoise M t w) :=
  hN.2.1.mono fun _ hw => Complex.equivRealProdCLM.symm.continuous.comp hw.1

theorem complexNoise_incrementLaw {M : SineBetaMom.PhaseModel}
    (hN : SineBetaMom.IsBrownianNoise M) :
    HasStandardComplexIncrementLaw (μ := M.law) (complexNoise M) := by
  intro s t hst
  rw [complexNoise_increment_coordinates]
  exact ⟨((hN.1 t).sub (hN.1 s)).aemeasurable,(hN.2.2 s t hst).1⟩

theorem complexNoise_indep_incrementPast {M : SineBetaMom.PhaseModel}
    (hN : SineBetaMom.IsBrownianNoise M) (s t : ℝ) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun w => complexNoise M t w-complexNoise M s w) (borel ℂ))
      (incrementPast (complexNoise M) s) M.law := by
  rw [complexNoise_increment_comap,incrementPast_complexNoise]
  exact (hN.2.2 s t hst).2.symm

/-- Adaptation to the raw planar past implies the precise completed-past
adaptation required by the BKT receiving constructor. -/
theorem phase_completedPast_measurable {M : SineBetaMom.PhaseModel}
    (hN : SineBetaMom.IsBrownianNoise M) {β δ : ℝ}
    (hS : SineBetaMom.SolvesPhaseSDE M β δ) (x t : ℝ) :
    Measurable[relativeCompletion M.law (incrementPast (complexNoise M) t)] (M.phase x t) := by
  have h := (hS x).1 t
  rw [← incrementPast_complexNoise] at h
  exact h.mono (le_relativeCompletion M.law _
    (incrementPast_le _ (measurable_complexNoise hN) t)) le_rfl

/-- Every actual planar source yields the supported canonical Brownian path
law needed by the BKT entrance; it need not be an additional external input. -/
theorem exists_canonicalPairLaw {M : SineBetaMom.PhaseModel} [IsProbabilityMeasure M.law]
    (hN : SineBetaMom.IsBrownianNoise M) :
    ∃ P : Measure ContinuousPairPath, IsProbabilityMeasure P ∧
      IsBrownianReal continuousFirstDriver P ∧ IsBrownianReal continuousSecondDriver P ∧
      IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P :=
  exists_canonicalPairLaw_of_complex_source (complexNoise M) (measurable_complexNoise hN)
    (continuous_complexNoise hN)
    (hasIndepIncrements_of_indep_incrementPast _ (complexNoise_indep_incrementPast hN))
    (complexNoise_incrementLaw hN)

/-- The exact mean-square residual input implies convergence in measure.
Only measurability of the differences is required. -/
theorem tendstoInMeasure_of_lintegral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hF : ∀ n, AEMeasurable (fun w => f n w-g w) μ)
    (hL : Tendsto (fun n => ∫⁻ w, ENNReal.ofReal ((f n w-g w)^2) ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop g := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hd : ENNReal.ofReal (ε^2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne'
  have ht := ENNReal.Tendsto.div_const hL (Or.inr hd)
  simp only [ENNReal.zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) ?_
  intro n
  have hm := meas_ge_le_lintegral_div ((hF n).pow_const 2 |>.ennreal_ofReal) hd ENNReal.ofReal_ne_top
  apply le_trans (measure_mono (t := {w | ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal ((f n w-g w)^2)}) ?_) hm
  intro w hw
  apply ENNReal.ofReal_le_ofReal
  change ε ≤ ‖f n w-g w‖ at hw
  rw [Real.norm_eq_abs] at hw
  simpa only [sq_abs] using pow_le_pow_left₀ hε.le hw 2

/-- The real MoM drift residual on its actual closed-interval convention. -/
def phaseResidual (M : SineBetaMom.PhaseModel) (β δ x s t : ℝ) (w : M.Sample) : ℝ :=
  M.phase x t w-M.phase x s w-
    ∫ r in Icc s t, SineBetaMom.phaseDrift β δ x r (M.phase x r w)

/-- The source left sums converge to the actual drift residual in probability,
without an additional integral-equation premise. -/
theorem phaseNoiseSum_tendstoInMeasure {M : SineBetaMom.PhaseModel} [IsProbabilityMeasure M.law]
    (hN : SineBetaMom.IsBrownianNoise M) {β δ : ℝ}
    (hS : SineBetaMom.SolvesPhaseSDE M β δ) (x s t : ℝ) (hst : s ≤ t) :
    TendstoInMeasure M.law (fun n => SineBetaMom.phaseNoiseSum M x s t n) atTop
      (phaseResidual M β δ x s t) := by
  have hP (r : ℝ) : Measurable (M.phase x r) :=
    ((hS x).1 r).mono (SineBetaMom.noisePast_le_space hN r) le_rfl
  have hD : AEMeasurable (phaseResidual M β δ x s t) M.law :=
    ((hP t).sub (hP s)).aemeasurable.sub
      (SineBetaMom.aemeasurable_phaseDrift_integral hN hS x s t)
  apply tendstoInMeasure_of_lintegral_sq
  · intro n
    exact (SineBetaMom.phaseNoiseSum_integrable_integral_eq_zero hN hS hst n (spectral := x)).1.aemeasurable.sub hD
  · apply ((hS x).2.2 s t hst).congr
    intro n
    apply lintegral_congr
    intro w
    apply congrArg ENNReal.ofReal
    dsimp only [phaseResidual]
    ring

/-- The two source conventions use exactly the same left grid, with n+1 steps. -/
theorem absolutePhaseTime_eq_mom (s t : ℝ) (n i : ℕ) :
    absolutePhaseTime s t n i = s+(i:ℝ)*((t-s)/((n+1:ℕ):ℝ)) := by
  simp only [absolutePhaseTime,Nat.cast_add,Nat.cast_one]
  ring

/-- The complex BKT convention gives the source's positive sine coefficient. -/
theorem complexPhaseCoefficient_re (p : ℝ) (z : ℂ) :
    ((Complex.exp (-(p:ℂ)*Complex.I)-1)*z).re =
      (Real.cos p-1)*z.re+Real.sin p*z.im := by
  have hr : (Complex.exp (-(p:ℂ)*Complex.I)).re = Real.cos p := by
    simpa only [Complex.ofReal_neg,Real.cos_neg] using Complex.exp_ofReal_mul_I_re (-p)
  have hi : (Complex.exp (-(p:ℂ)*Complex.I)).im = -Real.sin p := by
    simpa only [Complex.ofReal_neg,Real.sin_neg] using Complex.exp_ofReal_mul_I_im (-p)
  rw [Complex.mul_re,Complex.sub_re,Complex.sub_im,hr,hi]
  simp only [Complex.one_re,Complex.one_im,sub_zero]
  ring

/-- Each actual BKT complex left sum is the actual MoM planar left sum
at the successor number of subintervals, pointwise at every sample. -/
theorem absoluteComplexPhaseLeftSum_eq_mom (M : SineBetaMom.PhaseModel)
    (x s t : ℝ) (n : ℕ) :
    absoluteComplexPhaseLeftSum (complexNoise M) (M.phase x) s t n =
      SineBetaMom.phaseNoiseSum M x s t (n+1) := by
  funext w
  unfold absoluteComplexPhaseLeftSum SineBetaMom.phaseNoiseSum
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  rw [absolutePhaseTime_eq_mom,absolutePhaseTime_eq_mom,complexPhaseCoefficient_re]
  rfl

/-- The specialized drift agrees literally; the endpoint singleton has zero
Lebesgue measure, so the source Icc and BKT Ioc residuals coincide. -/
theorem absolutePhaseResidual_eq_mom (M : SineBetaMom.PhaseModel)
    (a x s t : ℝ) :
    absolutePhaseResidual a x (M.phase x) s t = phaseResidual M (2*a) a x s t := by
  funext w
  unfold absolutePhaseResidual phaseResidual
  congr 1
  rw [integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  unfold SineBetaMom.phaseDrift
  dsimp only
  rw [show 2*a*r/4 = a*r/2 by ring]
  ring

/-- The precise source probability residual needed by the receiving constructor. -/
theorem absoluteComplexPhaseLeftSum_tendstoInMeasure {M : SineBetaMom.PhaseModel}
    [IsProbabilityMeasure M.law] {a : ℝ}
    (hN : SineBetaMom.IsBrownianNoise M) (hS : SineBetaMom.SolvesPhaseSDE M (2*a) a)
    (x s t : ℝ) (hst : s ≤ t) :
    TendstoInMeasure M.law
      (fun n => absoluteComplexPhaseLeftSum (complexNoise M) (M.phase x) s t n) atTop
      (absolutePhaseResidual a x (M.phase x) s t) := by
  simp only [absoluteComplexPhaseLeftSum_eq_mom,absolutePhaseResidual_eq_mom]
  exact (phaseNoiseSum_tendstoInMeasure hN hS x s t hst).comp (tendsto_add_atTop_nat 1)

section SharedBasis
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}

/-- Receive any actual MoM entrance solution on an arbitrary fixed supported
canonical Brownian basis. The same P can therefore serve every coupling. -/
def actualPhaseEntranceOfSolvesPhaseSDE
    {M : SineBetaMom.PhaseModel} [IsProbabilityMeasure M.law]
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {a : ℝ} (ha : 0 < a) (hN : SineBetaMom.IsBrownianNoise M)
    (hS : SineBetaMom.SolvesPhaseSDE M (2*a) a) :
    ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := M.law)
      a (fun x => M.law.map (M.phase x 0)) :=
  actualPhaseEntranceOfRealTimeLeftSums (hB := hB) (hC := hC) hBC a (complexNoise M) M.phase
    (measurable_complexNoise hN) (continuous_complexNoise hN) (complexNoise_incrementLaw hN)
    (complexNoise_indep_incrementPast hN)
    (fun x _ t => phase_completedPast_measurable hN hS x t)
    (fun x _ => (hS x).2.1.mono fun _ hw => hw.1)
    ((hS 1).2.1.mono fun _ hw => hw.2)
    (fun x _ t => SineBetaMom.phaseLaw_bkt_entrance_scaling ha hN hS x t)
    id tendsto_id
    (fun x _ T _ => absoluteComplexPhaseLeftSum_tendstoInMeasure hN hS x (-1) (-1+(T:ℝ))
      (by have := T.coe_nonneg; linarith))

/-- The receiving construction retains the actual supplied MoM phase, rather
than replacing it by a phase identified only in law. -/
theorem actualPhaseEntranceOfSolvesPhaseSDE_phase
    {M : SineBetaMom.PhaseModel} [IsProbabilityMeasure M.law]
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {a : ℝ} (ha : 0 < a) (hN : SineBetaMom.IsBrownianNoise M)
    (hS : SineBetaMom.SolvesPhaseSDE M (2*a) a) :
    (actualPhaseEntranceOfSolvesPhaseSDE (hB := hB) (hC := hC) hBC ha hN hS).phase = M.phase := rfl

 
def actualPhaseEntranceOfPhaseModel
    {M : SineBetaMom.PhaseModel} [IsProbabilityMeasure M.law]
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {a : ℝ} (ha : 0 < a) (hM : SineBetaMom.IsPhaseModel M (2*a) a) :
    ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := M.law)
      a (fun x => M.law.map (M.phase x 0)) :=
  actualPhaseEntranceOfSolvesPhaseSDE (hB := hB) (hC := hC) hBC ha hM.2.1 hM.2.2.1

end SharedBasis

end SineBetaBKT.MoMReuse
