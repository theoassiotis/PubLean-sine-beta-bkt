module

import Integrated
import Comparator.Main.Solution
import Comparator.Fourier.Solution
import Comparator.Phase.Solution
import Comparator.Continuation.Solution

example : SineBetaBKT.theorem11Statement := SineBetaBKT.MoMReuse.theorem11_checked

example : SineBetaBKT.sineBetaLawStatement ∧
    SineBetaBKT.continuousFactorialTwoPointStatement ∧ SineBetaBKT.theorem11Statement :=
  SineBetaBKT.MoMReuse.mainStatements_checked

#print axioms BKTComparator.sineBetaLaw
#print axioms BKTComparator.stationarity
#print axioms BKTComparator.continuousDensity
#print axioms BKTComparator.theorem11
#print axioms BKTComparator.proposition33_subcritical
#print axioms BKTComparator.proposition33_supercritical
#print axioms BKTComparator.lemma31
#print axioms BKTComparator.lemma41
#print axioms BKTComparator.proposition42
#print axioms SineBetaBKT.MoMReuse.theorem11_checked
#print axioms SineBetaBKT.MoMReuse.mainStatements_checked
