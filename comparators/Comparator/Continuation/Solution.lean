module

public import SineBetaBKT.AmplitudeExtension

public section

set_option autoImplicit false

open Filter SineBetaBKT SineBetaBKT.Fourier
open scoped Topology

namespace BKTComparator

theorem lemma41 (q : ℝ → ℝ → Modes) (U : ℝ → ℂ)
    (hdata : HasSineBetaFourierData q)
    (hentry : ∀ a : ℝ, 1 < a → HasPhaseMarginals (q a) ∧
      Tendsto (fun x => q a x 1) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hdecay : HasUniformFourierDecay q) (hU : HasFirstModeAmplitude q U) :
    ∃ A : ℂ → ℂ,
      DifferentiableOn ℂ A {a | 1 < a.re} ∧
      (∀ a : ℝ, 1 < a → A (a : ℂ) = entranceFourierWeight (a : ℂ) 0 * U a) ∧
      ∃ (C : ℝ) (M : ℕ), 0 < C ∧
        ∀ a : ℂ, 3 < a.re → ‖A a‖ ≤ C * (1 + ‖a‖) ^ M :=
  hasHolomorphicAmplitudeExtension_of_phase hdata hentry hdecay hU

theorem proposition42 (q : ℝ → ℝ → Modes) (U : ℝ → ℂ)
    (hdata : HasSineBetaFourierData q) (hdecay : HasUniformFourierDecay q)
    (heven : HasEvenCouplingAsymptotics q) (hU : HasFirstModeAmplitude q U)
    (hcontinuation : ∃ A : ℂ → ℂ,
      DifferentiableOn ℂ A {a | 1 < a.re} ∧
      (∀ a : ℝ, 1 < a → A (a : ℂ) = entranceFourierWeight (a : ℂ) 0 * U a) ∧
      ∃ (C : ℝ) (M : ℕ), 0 < C ∧
        ∀ a : ℂ, 3 < a.re → ‖A a‖ ≤ C * (1 + ‖a‖) ^ M) :
    ∀ a : ℝ, 1 < a → U a = ((Real.Gamma (1 + 1 / a) ^ 2 : ℝ) : ℂ) :=
  firstModeAmplitude_eq_gamma hdata hdecay heven hU hcontinuation

end BKTComparator
