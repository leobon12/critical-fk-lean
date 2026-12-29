import MoT.S15O3D

/-! P637: localization of the Sobolev condition used by welding. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped Classical ENNReal NNReal ContDiff

namespace CriticalFK.P637
open MoT.S15O3
open InteractingSLE.Sobolev (l2Sq gagSq gagJ)

theorem sobolev_mul_bound {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) {M L : ℝ}
    (hM : ∀ z, |u z| ≤ M) (hL : ∀ z w, |u z - u w| ≤ L * ‖z - w‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : ℂ → ℝ}, ContDiff ℝ ∞ v → HasCompactSupport v →
      IGBlueprint.sobolevSq s (fun z => u z * v z) ≤ C * IGBlueprint.sobolevSq s v := by
  let a : ℝ≥0∞ := ENNReal.ofReal (M ^ 2)
  let b : ℝ≥0∞ := ENNReal.ofReal (2 * M ^ 2)
  let d : ℝ≥0∞ := ENNReal.ofReal (2 * max 1 (4 * M ^ 2)) * gagJ s L
  have hd : d ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (InteractingSLE.Sobolev.gagJ_lt_top hs hs1 L).ne
  have hfin : a + b + d ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, hd⟩
  let A : ℝ≥0 := (a + b + d).toNNReal
  have hA : (A : ℝ≥0∞) = a + b + d := ENNReal.coe_toNNReal hfin
  obtain ⟨B, hB⟩ := gag_le_sob hs hs1
  obtain ⟨E, hE⟩ := sob_le_gag hs hs1
  refine ⟨E * A * B + 1, by positivity, fun {v} hv hvc => ?_⟩
  have hmul : gag s (fun z => u z * v z) ≤ A * gag s v := by
    rw [hA]
    have hl : l2Sq v ≤ gag s v := le_add_right le_rfl
    have hg : gagSq s v ≤ gag s v := le_add_left le_rfl
    calc
      _ ≤ a * l2Sq v + (b * gagSq s v + d * l2Sq v) :=
        add_le_add (InteractingSLE.Sobolev.l2Sq_mul_le hM)
          (InteractingSLE.Sobolev.gagSq_mul_le hv.continuous hM hL s)
      _ ≤ a * gag s v + (b * gag s v + d * gag s v) := by gcongr
      _ = _ := by ring
  have hn : 0 ≤ IGBlueprint.sobolevSq s v := integral_nonneg fun _ => by positivity
  have hbound : IGBlueprint.sobolevSq s (fun z => u z * v z) ≤
      E * A * B * IGBlueprint.sobolevSq s v := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    calc
      _ ≤ (E : ℝ≥0∞) * gag s (fun z => u z * v z) :=
        hE _ (hu.mul hv) hvc.mul_left
      _ ≤ E * (A * ENNReal.ofReal (B * IGBlueprint.sobolevSq s v)) := by
        gcongr
        exact hmul.trans (by gcongr; exact hB v hv hvc)
      _ = _ := by
        rw [← ENNReal.ofReal_coe_nnreal (p := E), ← ENNReal.ofReal_coe_nnreal (p := A),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  exact hbound.trans (by nlinarith)

end CriticalFK.P637
