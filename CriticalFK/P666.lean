import CriticalFK.P666Cutoffs
import CriticalFK.P666Scales
import CriticalFK.P666Imprecision
import CriticalFK.P666Graph

/-! P666: the five requested general statements, without skeleton hypotheses.
The graph estimates use full-leaf blocks and deterministic probe counting.
-/

example : CriticalFK.S21.ScaleBounds := CriticalFK.P666.ScaleBounds_of
example : CriticalFK.S21.SignedScaleRatios := CriticalFK.P666.SignedScaleRatios_of
example : CriticalFK.S21.E11_8 := CriticalFK.P666.E11_8_of
example : CriticalFK.S21.E11_9 := CriticalFK.P666.E11_9_of
example : CriticalFK.S18.E9_5 := CriticalFK.P666.E9_5_of

#print axioms CriticalFK.P666.ScaleBounds_of
#print axioms CriticalFK.P666.SignedScaleRatios_of
#print axioms CriticalFK.P666.E11_8_of
#print axioms CriticalFK.P666.E11_9_of
#print axioms CriticalFK.P666.E9_5_of
