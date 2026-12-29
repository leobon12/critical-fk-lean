import CriticalFK.P302VarLaw
import CriticalFK.P302WeldLocal
import CriticalFK.P25NbB

/-! The local regularity estimates hold simultaneously at all splitting
vertices. No new measurability assertion for the geometric predicate is needed. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint

namespace CriticalFK.P614

theorem ae_nice_legal {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal 4 w, P302.Nice c.finiteTrace := by
  filter_upwards [P302.ae_count hw, P300.ae_boxDim hw,
    Lib.N7_4.ae_simple_halfChord_legal ⟨by norm_num, le_rfl⟩ hw] with c hc hd hs
  exact ⟨⟨c, hs.1, hs.2, rfl⟩,
    P300.areaOfDim _ _ QuantumZipper.isOpen_H hd, hc⟩

theorem ae_nice_adj {l r : ℝ} (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂adjLaw 4 l r, P302.Nice c.finiteTrace :=
  ae_nice_legal (Lib.N7_1.legal_adj hl hr)

open P25 in
theorem ae_tree_mild (p : Pm) :
    ∀ᵐ ω ∂(T0 p).P, ∀ κ ∈ Typed.Nf p (ty0 p),
      P302.Mild H (ω κ).finiteTrace := by
  have hpr := fun ν => (T0_ok p ν).prob
  refine ae_all_iff.2 fun κ => ?_
  by_cases hκ : κ ∈ Typed.Nf p (ty0 p)
  · obtain ⟨hl, hS⟩ := T0_std hκ
    have hf := Pm.fits (ty0_vt p κ) hl
    have h1 : ∀ᵐ c ∂((T0 p).S κ).law, P302.Nice c.finiteTrace := by
      rw [hS, T0_vl]
      exact ae_nice_adj hf.wl hf.wr
    filter_upwards [(measurePreserving_eval_infinitePi
      (fun ν => ((T0 p).S ν).law) κ).quasiMeasurePreserving.ae h1] with ω hω _
    exact hω.mild
  · exact ae_of_all _ fun _ h => (hκ h).elim

end CriticalFK.P614
