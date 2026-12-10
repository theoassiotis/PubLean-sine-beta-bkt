module

public import NumericalEntrance
public import PalmTheorem11
public import Density

 

@[expose] public section
set_option autoImplicit false

open MeasureTheory

namespace SineBetaBKT.MoMReuse

theorem theorem11_checked : theorem11Statement := by
  obtain ⟨P,hP,hB,hC,hBC,ν,hν⟩ := exists_numerical_phase_entrances_of_mom
  let _ : IsProbabilityMeasure P := hP
  exact DLRReuse.theorem11_of_dlr_and_numerical_phase_entrances hBC hν

/-- The ordinary Sine beta law, its continuous factorial density, and Theorem 1.1. -/
theorem mainStatements_checked :
    sineBetaLawStatement ∧ continuousFactorialTwoPointStatement ∧ theorem11Statement :=
  ⟨DLRReuse.sineBetaLawStatement_of_dlr, continuousFactorialTwoPointStatement_mom, theorem11_checked⟩

end SineBetaBKT.MoMReuse
