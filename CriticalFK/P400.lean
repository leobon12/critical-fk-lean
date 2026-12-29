import CriticalFK.P400Singleton
import CriticalFK.P400Weighted

namespace CriticalFK.P400

example : CriticalFK.S21.SingletonAlternatives := SingletonAlternatives_of
example : CriticalFK.S21.AuxiliaryFiberBound := AuxiliaryFiberBound_of
example : CriticalFK.S21.AuxiliaryWeightedBound := AuxiliaryWeightedBound_of

#print axioms SingletonAlternatives_of
#print axioms AuxiliaryFiberBound_of
#print axioms AuxiliaryWeightedBound_of

end CriticalFK.P400
