module

public import SineBetaBKT.FourierAsymptotics

public section

set_option autoImplicit false

open Filter Complex SineBetaBKT SineBetaBKT.Fourier
open scoped Asymptotics Topology

namespace BKTComparator

theorem proposition33_subcritical (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (q : ℝ → Modes)
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x : ℝ, 1 ≤ x → q x 0 = 1)
    (hbound : HasAllPowerBounds q 0) :
    (fun x : ℝ => fourierSeries a (q x) - (-decay a * (x⁻¹) ^ 2))
      =o[atTop] (fun x : ℝ => x ^ (-2 : ℝ)) :=
  subcritical_fourier_series ha ha1 hq hq0 hbound

theorem proposition33_supercritical (a : ℝ) (ha : 1 < a) (q : ℝ → Modes)
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x : ℝ, 1 ≤ x → q x 0 = 1)
    (hbound : HasAllPowerBounds q 0) :
    ∃ L : ℂ,
      Tendsto (fun x => scalarIntegratingFactor 1 (decay a) x *
        (q x 1 - (x : ℂ)⁻¹ * coefficient a 1 1)) atTop (𝓝 L) ∧
      (fun x : ℝ => fourierSeries a (q x) -
        2 * (((fourierWeight a 1 : ℝ) : ℂ) * L * exp (I * (x : ℂ))).re * x ^ (-decay a))
        =o[atTop] (fun x : ℝ => x ^ (-decay a)) :=
  supercritical_fourier_series ha hq hq0 hbound

end BKTComparator
