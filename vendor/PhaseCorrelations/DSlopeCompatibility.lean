module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions

/-! The receiving Mathlib revision has the divided-difference power
series at the base point. This lemma combines it with the quotient
formula away from the base point. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

theorem AnalyticAt.dslope {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {z : 𝕜} (hf : AnalyticAt 𝕜 f z) (a : 𝕜) :
    AnalyticAt 𝕜 (dslope f a) z := by
  rcases eq_or_ne z a with rfl | hz
  · obtain ⟨_, hp⟩ := hf
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have hd : AnalyticAt 𝕜 (fun w : 𝕜 => (w-a)⁻¹) z :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hz)
    refine (hd.smul (hf.sub (analyticAt_const (v := f a)))).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [dslope_of_ne f hw, slope]

/-- Apply the pointwise divided-difference result on a set. -/
theorem AnalyticOnNhd.dslope {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {s : Set 𝕜} (hf : AnalyticOnNhd 𝕜 f s) (a : 𝕜) :
    AnalyticOnNhd 𝕜 (dslope f a) s :=
  fun z hz => (hf z hz).dslope a
