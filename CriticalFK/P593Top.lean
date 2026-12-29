import CriticalFK.P593Main
import CriticalFK.P593Blind

/-! P593: `I01.E7_2_embedded_actual` from the maps h, the restored labels and the used marks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P593
open I01

theorem E7_2_embedded_core (t : S48.TreeExists) (f : S48.FanTheorem) (hfam : SurfaceFamilyExists)
    (hblk : SurfaceBlockExtractionExists) (hr : L7_15_readers) (hU : UnitReaders) (hP : P7_19_actual) (hC : ChartsFromInput)
    (hff : U7_4_factorization_actual)
    (hh : ∃ h : ℕ → Sight → TreeArray, (∀ n, Measurable (h n)) ∧ Finds h) (g3 : Restorable) (g4 : MarksRead) : E7_2_embedded_actual := by
  obtain ⟨h, mh, fh⟩ := hh
  intro ρ
  refine ⟨kernels h ρ, fun c b => inferInstance, fun c b c' b' hs he => kernels_same h ρ hs he, ?_⟩
  intro κ Ω _ x T F L hx hρ c hc hres
  refine ⟨fun b => P599.entryData_measurable c b, fun bound A hA V hV => ?_⟩
  have key : Rule h x.primary L c bound := by
    cases κ with
    | free =>
      obtain ⟨R, hR⟩ := hr Ω x.primary F L (P594.extraction_of hx)
      exact free_kernel (P594.extraction_of hx) hR hc mh fh g3 hff bound
    | unit n => exact unit_rule t f hfam hblk hU hP hff mh fh g3 hx hc (hres n rfl) bound
  subst hρ
  exact embedded_rule blind hC g4 hx hc key hA hV

end CriticalFK.P593
#print axioms CriticalFK.P593.E7_2_embedded_core
