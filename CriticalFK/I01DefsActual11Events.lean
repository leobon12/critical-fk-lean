import CriticalFK.I01DefsActual11Mass

/-! The events which belong to one exact code on the enlarged sample, and the event of
too large bins (pp.199--204). The bases are the second coordinate, with counting measure. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace CriticalFK.I01
namespace AddressFrame
variable {d : ℕ} (f : AddressFrame d) (w : TagTable d f.scales.J)

/-- Sum of the bins (11.5) of the erased ranges in the terminal boxes of all links. -/
def codeBins (c : f.Code w) (X : ℤ → Fin 2 → ℤ) : ℕ :=
  let a := f.codeLayout w c
  ∑ e, S21.erasureBin (S21.erasureSize X (S21.firstTerminalState c a f.scales f.shift e)
    (S21.lastTerminalState c a f.scales f.shift f.horizon e) (f.scales.P (a.linkDepth e)))

/-- (11.6) fails: a retained code whose bases are the true ones has bins above `ε(N+V)`. -/
def overflowEvent : Set (HelperSample × (Fin d → ℤ)) :=
  {x | ∃ w, f.Proper w ∧ ∃ c, f.Keep w c ∧ f.baseTime w c = x.2 ∧
    f.budget w c < f.codeBins w c (labelPath x.1.main)}

/-- One exact choice occurs: its bases are the true ones, the main word is in the event of its
plan, all charged auxiliary tests hold for the helpers of the same disk, and the helpers of one
probe are separated. -/
def chargedEvent (o : HelperSample × (Fin d → ℤ) → S21.WitnessObservation d) (C c' α A a : ℝ)
    (δ : ℕ × ℕ × ℕ) (c : (f.family w δ).Code 0) (i : Fin ((f.family w δ).assignments 0 c)) :
    Set (HelperSample × (Fin d → ℤ)) :=
  {x | f.baseTime w c = x.2 ∧
    (fun k : Fin f.horizon => x.1.main.increment k) ∈
      shiftedEvent ((f.family w δ).plan 0 c i) f.offset A a ∧
    (∀ y ∈ ((f.family w δ).auxiliary 0 c i).charges,
      S21.AuxiliaryTest (o x) f.scales f.L C c' α y.base y.probe y.level y.tag) ∧
    ∀ j : Fin (f.scales.J+1), j.val ∈ f.probes → j.val ∉ f.failed w →
      S21.JointAuxiliarySeparation (o x) f.scales f.L c' j (w j)}

end AddressFrame
end CriticalFK.I01
