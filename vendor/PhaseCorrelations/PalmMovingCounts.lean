module

public import SineBetaDLR.ConfigurationBorel
public import SineBetaDLR.CountingIntegrals
public import SineBetaDLR.VagueIntervalCount
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Topology.MetricSpace.PiNat

/-! Weak convergence of numerical counts for moving half-open intervals. -/

@[expose] public section
set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaBKT.DLRReuse

noncomputable section

open TopologicalSpace

local notation "Config" => SineBetaDLR.Configuration
local instance : TopologicalSpace Config := SineBetaDLR.Configuration.vagueTopology

private theorem config_pseudoMetrizable : PseudoMetrizableSpace Config := by
  let : PseudoMetricSpace (SineBetaDLR.Configuration.CountTestIndex → ℝ) := PiCountable.pseudoMetricSpace
  apply Topology.IsInducing.pseudoMetrizableSpace (f := SineBetaDLR.Configuration.countCoordinates)
  exact ⟨SineBetaDLR.Configuration.vagueTopology_eq_induced_countCoordinates⟩

private theorem count_mono (γ : Config) {s t : Set ℝ} (hst : s ⊆ t)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hbt : Bornology.IsBounded t) :
    γ.count s ≤ γ.count t := by
  have h := measure_mono (μ := γ.measure) hst
  rw [γ.measure_eq_count hs (hbt.subset hst), γ.measure_eq_count ht hbt] at h
  exact_mod_cast h

private theorem count_eq_of_Ioc_Icc {γ : Config} {a b : ℝ}
    (ha : γ.measure {a} = 0) : γ.count (Ioc a b) = γ.count (Icc a b) := by
  unfold SineBetaDLR.Configuration.count
  congr 2
  have h₁ : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
  have h₂ : Icc a b \ Ioc a b ⊆ ({a} : Set ℝ) := by
    intro x hx
    exact le_antisymm (le_of_not_gt fun h => hx.2 ⟨h, hx.1.2⟩) hx.1.1
  exact measure_eq_measure_of_null_sdiff h₁ (measure_mono_null h₂ ha)

/-- Half-open interval counts stabilize when the configuration converges vaguely,
its endpoints converge, and the limit configuration has no atoms at the endpoints. -/
theorem eventually_count_Ioc_eq_of_moving_endpoints {ι : Type*} {l : Filter ι}
    {γ : Config} {γn : ι → Config} (hγ : Tendsto γn l (𝓝 γ))
    {a b : ℝ} {an bn : ι → ℝ} (hab : a < b)
    (han : Tendsto an l (𝓝 a)) (hbn : Tendsto bn l (𝓝 b))
    (ha : γ.measure {a} = 0) (hb : γ.measure {b} = 0) :
    ∀ᶠ i in l, (γn i).count (Ioc (an i) (bn i)) = γ.count (Ioc a b) := by
  obtain ⟨ra, hra, hza⟩ := γ.exists_ball_measure_zero_of_singleton_zero ha
  obtain ⟨rb, hrb, hzb⟩ := γ.exists_ball_measure_zero_of_singleton_zero hb
  let ε := min (ra/2) (min (rb/2) ((b-a)/4))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεa : ε < ra := (min_le_left _ _).trans_lt (by linarith)
  have hεb : ε < rb := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hsuba : Icc (a-ε) (a+ε) ⊆ Metric.ball a ra := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hsubb : Icc (b-ε) (b+ε) ⊆ Metric.ball b rb := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hza' := measure_mono_null hsuba hza
  have hzb' := measure_mono_null hsubb hzb
  have hAmin : γ.measure {a-ε} = 0 := by
    have hmem : a-ε ∈ Icc (a-ε) (a+ε) := ⟨le_rfl, by linarith⟩
    exact measure_mono_null (singleton_subset_iff.mpr hmem) hza'
  have hAmax : γ.measure {a+ε} = 0 := by
    have hmem : a+ε ∈ Icc (a-ε) (a+ε) := ⟨by linarith, le_rfl⟩
    exact measure_mono_null (singleton_subset_iff.mpr hmem) hza'
  have hBmin : γ.measure {b-ε} = 0 := by
    have hmem : b-ε ∈ Icc (b-ε) (b+ε) := ⟨le_rfl, by linarith⟩
    exact measure_mono_null (singleton_subset_iff.mpr hmem) hzb'
  have hBmax : γ.measure {b+ε} = 0 := by
    have hmem : b+ε ∈ Icc (b-ε) (b+ε) := ⟨by linarith, le_rfl⟩
    exact measure_mono_null (singleton_subset_iff.mpr hmem) hzb'
  have houter : γ.count (Icc (a-ε) (b+ε)) = γ.count (Icc (a+ε) (b-ε)) := by
    unfold SineBetaDLR.Configuration.count
    congr 2
    have h₁ : Icc (a+ε) (b-ε) ⊆ Icc (a-ε) (b+ε) := by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h₂ : Icc (a-ε) (b+ε) \ Icc (a+ε) (b-ε) ⊆
        Icc (a-ε) (a+ε) ∪ Icc (b-ε) (b+ε) := by
      intro x hx
      by_cases hl : x < a+ε
      · exact Or.inl ⟨hx.1.1,hl.le⟩
      · exact Or.inr ⟨le_of_not_gt fun hr => hx.2 ⟨le_of_not_gt hl,hr.le⟩, hx.1.2⟩
    exact (measure_eq_measure_of_null_sdiff h₁ (measure_mono_null h₂ (measure_union_null hza' hzb'))).symm
  have hmid : γ.count (Icc a b) = γ.count (Icc (a-ε) (b+ε)) := by
    have h₁ : Icc (a+ε) (b-ε) ⊆ Icc a b := by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h₂ : Icc a b ⊆ Icc (a-ε) (b+ε) := by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hm₁ := count_mono γ h₁ measurableSet_Icc measurableSet_Icc (Metric.isBounded_Icc _ _)
    have hm₂ := count_mono γ h₂ measurableSet_Icc measurableSet_Icc (Metric.isBounded_Icc _ _)
    omega
  filter_upwards [SineBetaDLR.Configuration.eventually_count_Icc_eq hγ hAmin hBmax,
    SineBetaDLR.Configuration.eventually_count_Icc_eq hγ hAmax hBmin,
    han.eventually (Ioo_mem_nhds (show a-ε < a by linarith) (show a < a+ε by linarith)),
    hbn.eventually (Ioo_mem_nhds (show b-ε < b by linarith) (show b < b+ε by linarith))]
    with i hlarge hsmall hi hj
  have h₁ : Icc (a+ε) (b-ε) ⊆ Ioc (an i) (bn i) := by
    intro x hx
    exact ⟨hi.2.trans_le hx.1,hx.2.trans hj.1.le⟩
  have h₂ : Ioc (an i) (bn i) ⊆ Icc (a-ε) (b+ε) := by
    intro x hx
    exact ⟨hi.1.le.trans hx.1.le,hx.2.trans hj.2.le⟩
  have hm₁ := count_mono (γn i) h₁ measurableSet_Icc measurableSet_Ioc (Metric.isBounded_Ioc _ _)
  have hm₂ := count_mono (γn i) h₂ measurableSet_Ioc measurableSet_Icc (Metric.isBounded_Icc _ _)
  rw [count_eq_of_Ioc_Icc ha, hmid]
  omega


private def movingCount (p : (ℝ × ℝ) × Config) : ℕ :=
  p.2.count (Ioc p.1.1 p.1.2)

private theorem measurable_movingCount : Measurable movingCount := by
  let κ : Kernel ((ℝ × ℝ) × Config) ℝ :=
    SineBetaDLR.countingKernel.comap Prod.snd measurable_snd
  let T : Set (((ℝ × ℝ) × Config) × ℝ) := {p | p.1.1.1 < p.2 ∧ p.2 ≤ p.1.1.2}
  have hT : MeasurableSet T :=
    (measurableSet_lt (measurable_fst.fst.fst) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.fst.snd))
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) hT
  exact (h.ennreal_toReal).nat_floor

/-- Weak vague convergence transports the numerical count laws in moving
half-open intervals when the limiting configuration has no endpoint atoms. -/
theorem tendsto_count_Ioc_laws_of_moving_endpoints {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Qn : ι → ProbabilityMeasure Config} {Q : ProbabilityMeasure Config}
    (hQ : Tendsto Qn l (𝓝 Q)) {a b : ℝ} {an bn : ι → ℝ} (hab : a < b)
    (han : Tendsto an l (𝓝 a)) (hbn : Tendsto bn l (𝓝 b))
    (hZero : ∀ᵐ γ ∂(Q : Measure Config), γ.measure {a} = 0 ∧ γ.measure {b} = 0) :
    Tendsto (fun i => (Qn i).map (fun γ => γ.count (Ioc (an i) (bn i)) )) l
      (𝓝 (Q.map (fun γ => γ.count (Ioc a b)))) := by
  let : PseudoMetrizableSpace Config := config_pseudoMetrizable
  let Pn := fun i => (diracProba (an i, bn i)).prod (Qn i)
  let P := (diracProba (a,b)).prod Q
  have hP : Tendsto Pn l (𝓝 P) := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (((continuous_diracProba.continuousAt (x := (a,b))).tendsto.comp (han.prodMk_nhds hbn)).prodMk_nhds hQ)
  have hPush : Tendsto (fun i => (Pn i).map movingCount) l (𝓝 (P.map movingCount)) := by
    apply tendsto_of_forall_isOpen_le_liminf'
    intro G _
    let E := movingCount ⁻¹' G
    have hE : MeasurableSet E := measurable_movingCount (MeasurableSet.of_discrete)
    have hnull : (P : Measure ((ℝ × ℝ) × Config)) (E \ interior E) = 0 := by
      change ((Measure.dirac (a,b)).prod (Q : Measure Config)) _ = 0
      rw [Measure.dirac_prod, Measure.map_apply (measurable_prodMk_left (x := (a,b)))
        (hE.diff isOpen_interior.measurableSet)]
      apply measure_mono_null _ (ae_iff.mp hZero)
      intro γ he hγ
      apply he.2
      rw [mem_interior_iff_mem_nhds]
      have hloc := eventually_count_Ioc_eq_of_moving_endpoints
        (l := 𝓝 ((a,b),γ)) continuous_snd.continuousAt.tendsto hab
        (continuous_fst.fst.continuousAt.tendsto) (continuous_fst.snd.continuousAt.tendsto) hγ.1 hγ.2
      filter_upwards [hloc] with p hp
      change movingCount p ∈ G
      change movingCount p = movingCount ((a,b),γ) at hp
      rw [hp]
      exact he.1
    have hL := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP isOpen_interior (G := interior E)
    rw [ProbabilityMeasure.map_apply' _ measurable_movingCount.aemeasurable MeasurableSet.of_discrete,
      ← measure_eq_measure_of_null_sdiff interior_subset hnull]
    simp_rw [ProbabilityMeasure.map_apply' _ measurable_movingCount.aemeasurable MeasurableSet.of_discrete]
    exact hL.trans (liminf_le_liminf (Eventually.of_forall fun i => measure_mono interior_subset))
  have hMap (x : ℝ × ℝ) (R : ProbabilityMeasure Config) :
      ((diracProba x).prod R).map movingCount = R.map (fun γ => γ.count (Ioc x.1 x.2)) := by
    apply Subtype.ext
    change ((Measure.dirac x).prod (R : Measure Config)).map movingCount =
      (R : Measure Config).map (fun γ => γ.count (Ioc x.1 x.2))
    rw [Measure.dirac_prod, Measure.map_map measurable_movingCount (measurable_prodMk_left (x := x))]
    rfl
  simpa only [Pn, P, hMap] using hPush

end

end SineBetaBKT.DLRReuse
