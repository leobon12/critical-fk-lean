import CriticalFK.P1827Good
import CriticalFK.P706Coupling

/-! P1872: the loops of a good wall sample are read from its field; half a period added to the field keeps them. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1872
open I01 S10

/-- The loops of the walls of the field. -/
def loopsOf (J : AuxiliaryField) : ST3.LoopCollection := unmarked (walls false J)

theorem good_loops {w : WallSample} (h : P1827.Good w) : loopsOf w.1 = unmarked w.2 := by
  refine P203.unmarked_eq_of_enumerates fun L => ?_
  rw [h.enum L]
  have hw := h.nice.valid false
  have hS := h.valid
  -- both counts are 0 or 1
  have one {S : WallSystem} (hS : ValidSystem false S) :
      ({n | ∃ W, S n = some W ∧ W.loop = L.val} : Set ℕ).encard = if ∃ W, Occurs S W ∧ W.loop = L.val then 1 else 0 := by
    split_ifs with hc
    · obtain ⟨W, ⟨n, hn⟩, e⟩ := hc
      rw [encard_eq_one]
      refine ⟨n, eq_singleton_iff_unique_mem.2 ⟨⟨W, hn, e⟩, ?_⟩⟩
      rintro m ⟨V, hm, e'⟩
      exact hS.2.1 m n V W hm hn (e'.trans e.symm)
    · rw [encard_eq_zero, eq_empty_iff_forall_notMem]
      rintro n ⟨W, hn, e⟩
      exact hc ⟨W, ⟨n, hn⟩, e⟩
  rw [one hS, one hw]
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨W, hW, e⟩
    obtain ⟨V, hV, s⟩ := h.same.1 W hW
    exact ⟨V, hV, s.1.symm.trans e⟩
  · rintro ⟨W, hW, e⟩
    obtain ⟨V, hV, s⟩ := h.same.2 W hW
    exact ⟨V, hV, s.1.trans e⟩

abbrev half : AuxiliaryField → AuxiliaryField := fun J => J.raise (2 * heightGap)

theorem measurable_half : Measurable half := Lib.N29_1.measurable_modField_raise commonPeriod_pos _

/-- Field and field plus half a period, for one wall sample: both have the loops of the sample. -/
structure Twin (w : WallSample) : Prop where
  loops : loopsOf w.1 = unmarked w.2
  flip : loopsOf (half w.1) = unmarked w.2

theorem twin_ae (H : P1761.WallInputs) : ∀ᵐ w ∂preliminaryLaw false, Twin w := by
  have hb := (H.six.1 false).1
  have hup := P644.Fair.Sym.image P644.Fair.up H.cle hb
  have h2 := ae_of_ae_map P644.Fair.up.measurable_F.aemeasurable (P1827.coupled_good H hup)
  filter_upwards [P1827.coupled_good H hb, h2] with w a b
  rw [← P1761.flip_eq] at b
  have e : unmarked (flipSample w).2 = unmarked w.2 := by rw [P1761.flip_eq]; exact P644.Fair.up.unmarked_F w
  exact ⟨good_loops a, (good_loops b).trans e⟩

end CriticalFK.P1872
