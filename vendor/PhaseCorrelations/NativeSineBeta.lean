module

public import OrdinarySineBeta
public import SineBetaDLR.DLRCircularLimit
public import SineBetaDLR.DLRSimplicity
public import SineBetaBKT.ConfigurationDilation
public import SineBetaBKT.ConfigurationLawUniqueness
import SineBetaDLR.ReducedPalm

/-! The ordinary weak limit from the actual native Hua–Pickrell array. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter MeasureTheory
open OrbitalBetaRandomEntire
open Set
open scoped Topology

namespace SineBetaBKT.DLRReuse

local instance : TopologicalSpace SineBetaDLR.Configuration := SineBetaDLR.Configuration.vagueTopology

/-- The actual native DLR limit on BKT's simple configuration space. -/
def nativeSineBetaLaw (β : ℝ) (hβ : 0 < β) : Measure Configuration :=
  (SineBetaDLR.nativeHuaPickrellSineBeta β hβ : Measure SineBetaDLR.Configuration).map fromDLR

private theorem native_ae_simple (β : ℝ) (hβ : 0 < β) :
    ∀ᵐ γ ∂(SineBetaDLR.nativeHuaPickrellSineBeta β hβ : Measure SineBetaDLR.Configuration), γ.Simple :=
  (SineBetaDLR.canonicalDLR_nativeHuaPickrell β hβ).ae_simple

theorem isSineBeta_nativeSineBetaLaw (β : ℝ) (hβ : 0 < β) :
    IsSineBeta β (nativeSineBetaLaw β hβ) := by
  let μ : Measure OV.InterlacingArray :=
    nativeHuaPickrellArrayLaw β hβ SineBetaDLR.nativeZeroHPParameter
  have hSimple : ∀ᵐ a ∂μ, (SineBetaDLR.nativeHuaPickrellCayleyBoundary a).Simple := by
    have h := native_ae_simple β hβ
    rw [SineBetaDLR.nativeHuaPickrellSineBeta, ProbabilityMeasure.toMeasure_map] at h
    exact ae_of_ae_map SineBetaDLR.measurable_nativeHuaPickrellCayleyBoundary.aemeasurable h
  rw [nativeSineBetaLaw, SineBetaDLR.nativeHuaPickrellSineBeta, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fromDLR SineBetaDLR.measurable_nativeHuaPickrellCayleyBoundary]
  exact isSineBeta_of_coupled_simple_source (μ := μ) hβ
    SineBetaDLR.nativeHuaPickrellCayleyRow SineBetaDLR.nativeHuaPickrellCayleyBoundary
    SineBetaDLR.measurable_nativeHuaPickrellCayleyRow
    SineBetaDLR.measurable_nativeHuaPickrellCayleyBoundary
    (SineBetaDLR.nativeHuaPickrellCayleyRow_law β hβ) hSimple
    (SineBetaDLR.nativeHuaPickrellCayleyRow_ae_tendsto β hβ)

theorem nativeSineBetaLaw_hasUnitIntensity (β : ℝ) (hβ : 0 < β) :
    HasUnitIntensity (nativeSineBetaLaw β hβ) :=
  hasUnitIntensity_of_dlr_probes (native_ae_simple β hβ)
    ((SineBetaDLR.isSineBeta_nativeHuaPickrell β hβ).integrable_and_integral_compact_counting_probe hβ
      (SineBetaDLR.LogarithmicCircularCumulativeBound.linearCircularArcCountBound
        ((SineBetaDLR.angularCircularVarianceBound_cbeta hβ).logarithmicCircularCumulativeBound hβ) hβ))

theorem exists_isSineBeta_of_dlr (β : ℝ) (hβ : 0 < β) :
    ∃ P : Measure Configuration, IsSineBeta β P :=
  ⟨nativeSineBetaLaw β hβ, isSineBeta_nativeSineBetaLaw β hβ⟩


 
theorem sineBetaLawStatement_of_dlr : sineBetaLawStatement := by
  intro β hβ
  let P := nativeSineBetaLaw β hβ
  have hP : IsSineBeta β P := isSineBeta_nativeSineBetaLaw β hβ
  refine ⟨⟨P,hP,fun _ hQ => isSineBeta_unique hQ hP⟩,?_⟩
  intro Q hQ
  rw [isSineBeta_unique hQ hP]
  exact nativeSineBetaLaw_hasUnitIntensity β hβ

private theorem mem_support_iff_atom (γ : SineBetaDLR.Configuration) (x : ℝ) :
    x ∈ γ.measure.support ↔ 0 < γ.measure {x} := by
  refine ⟨fun h => zero_lt_one.trans_le (γ.one_le_measure_singleton_of_mem_support h), ?_⟩
  intro h
  apply (Measure.mem_support_iff_forall x).mpr
  intro U hU
  exact h.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

private theorem fromDLR_translate {γ : SineBetaDLR.Configuration} (t : ℝ)
    (hγ : γ.Simple) (hγt : (γ.translate t).Simple) :
    fromDLR (γ.translate t) = mapConfiguration (Homeomorph.subRight t) (fromDLR γ) := by
  classical
  apply Subtype.ext
  simp only [fromDLR, simpleVersion, dite_eq_left hγ, dite_eq_left hγt]
  change (γ.translate t).measure.support = (fun y : ℝ => y - t) '' γ.measure.support
  ext x
  rw [mem_support_iff_atom]
  have hmass := SineBetaDLR.Configuration.translate_singleton_mass γ t (x + t)
  rw [add_sub_cancel_right] at hmass
  rw [hmass, ← mem_support_iff_atom]
  constructor
  · intro hx
    exact ⟨x + t, hx, add_sub_cancel_right x t⟩
  · rintro ⟨y, hy, hyx⟩
    rw [← sub_eq_iff_eq_add.mp hyx]
    exact hy

/-- Every realization of the BKT vague law is stationary under literal real-line translations. -/
theorem isSineBeta_map_translate {β : ℝ} (hβ : 0 < β) {P : Measure Configuration}
    (hP : IsSineBeta β P) (t : ℝ) : P.map (mapConfiguration (Homeomorph.subRight t)) = P := by
  rw [isSineBeta_unique hP (isSineBeta_nativeSineBetaLaw β hβ)]
  let S := SineBetaDLR.nativeHuaPickrellSineBeta β hβ
  let μ : Measure SineBetaDLR.Configuration := S
  have hS : μ.map (SineBetaDLR.Configuration.translate t) = μ :=
    (SineBetaDLR.IsSineBeta.isStationary hβ (SineBetaDLR.isSineBeta_nativeHuaPickrell β hβ)) t
  have htranslate := SineBetaDLR.Configuration.measurable_translate t
  have hsimple : ∀ᵐ γ ∂μ, γ.Simple := native_ae_simple β hβ
  have hsimpleTranslate : ∀ᵐ γ ∂μ, (γ.translate t).Simple := by
    apply ae_of_ae_map htranslate.aemeasurable
    rwa [hS]
  change (μ.map fromDLR).map (mapConfiguration (Homeomorph.subRight t)) = μ.map fromDLR
  calc
    _ = μ.map (mapConfiguration (Homeomorph.subRight t) ∘ fromDLR) :=
      Measure.map_map (continuous_mapConfiguration _).measurable measurable_fromDLR
    _ = μ.map (fromDLR ∘ SineBetaDLR.Configuration.translate t) := by
      apply Measure.map_congr
      filter_upwards [hsimple, hsimpleTranslate] with γ hγ hγt
      exact (fromDLR_translate t hγ hγt).symm
    _ = μ.map fromDLR := by rw [← Measure.map_map measurable_fromDLR htranslate, hS]

end SineBetaBKT.DLRReuse
