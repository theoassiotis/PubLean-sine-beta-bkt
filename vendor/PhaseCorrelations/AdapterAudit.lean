module

import OrdinarySineBeta
open MeasureTheory SineBetaBKT

example (N : ℕ) (β : ℝ) :
    circularAngleMeasure N β = SineBetaDLR.labelledCircularLaw β N :=
  DLRReuse.circularAngleMeasure_eq_labelledCircularLaw N β

#print axioms DLRReuse.circularAngleMeasure_eq_labelledCircularLaw
#print axioms DLRReuse.integral_eq_pointSum_toBKT
#print axioms DLRReuse.isSineBeta_of_coupled_simple_source
#print axioms DLRReuse.hasUnitIntensity_of_dlr_probes
