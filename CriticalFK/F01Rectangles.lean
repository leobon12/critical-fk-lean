import CriticalFK.F01ConvexRiemann
import Mathlib.Topology.MetricSpace.Thickening

/-! Compact planar rectangles and their crosscuts. These are topological
parameter domains; no analyticity of their images is assumed. -/
noncomputable section
open Set Metric Topology Bornology

namespace CriticalFK.F01

def closedRect (a b c d : ℝ) : Set ℂ :=
  {z | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}

def openRect (a b c d : ℝ) : Set ℂ :=
  {z | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}

theorem closedRect_prod (a b c d : ℝ) : closedRect a b c d =
    Complex.equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d) := by
  ext z
  simp only [closedRect, mem_setOf_eq, mem_preimage, mem_prod, mem_Icc]
  tauto

theorem openRect_prod (a b c d : ℝ) : openRect a b c d =
    Complex.equivRealProdCLM ⁻¹' (Ioo a b ×ˢ Ioo c d) := by
  ext z
  simp only [openRect, mem_setOf_eq, mem_preimage, mem_prod, mem_Ioo]
  tauto

theorem closedRect_convex (a b c d : ℝ) : Convex ℝ (closedRect a b c d) := by
  rw [closedRect_prod]
  exact (convex_Icc a b |>.prod (convex_Icc c d)).linear_preimage
    Complex.equivRealProdCLM.toLinearMap

theorem closedRect_compact (a b c d : ℝ) : IsCompact (closedRect a b c d) := by
  rw [closedRect_prod]
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

theorem closedRect_interior (a b c d : ℝ) : interior (closedRect a b c d) = openRect a b c d := by
  rw [closedRect_prod, openRect_prod]
  change interior (Complex.equivRealProdCLM.toHomeomorph ⁻¹' _) = _
  rw [← Homeomorph.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]
  rfl

theorem openRect_nonempty {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (openRect a b c d).Nonempty := by
  refine ⟨⟨(a + b) / 2, (c + d) / 2⟩, ?_⟩
  change a < (a + b) / 2 ∧ (a + b) / 2 < b ∧ c < (c + d) / 2 ∧ (c + d) / 2 < d
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem openRect_open (a b c d : ℝ) : IsOpen (openRect a b c d) := by
  rw [← closedRect_interior]
  exact _root_.isOpen_interior

theorem openRect_subset_closedRect (a b c d : ℝ) : openRect a b c d ⊆ closedRect a b c d :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

theorem closedRect_mono {a b c d a' b' c' d' : ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') (hc : c' ≤ c) (hd : d ≤ d') :
    closedRect a b c d ⊆ closedRect a' b' c' d' := by
  intro z hz
  exact ⟨ha.trans hz.1, hz.2.1.trans hb, hc.trans hz.2.2.1, hz.2.2.2.trans hd⟩

def verticalCut (t c d : ℝ) : Set ℂ := {z | z.re = t ∧ c ≤ z.im ∧ z.im ≤ d}

theorem verticalCut_image (t c d : ℝ) :
    verticalCut t c d = (fun y : ℝ => (⟨t, y⟩ : ℂ)) '' Icc c d := by
  ext z
  constructor
  · intro hz
    exact ⟨z.im, hz.2, by apply Complex.ext <;> simp only [hz.1]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

theorem verticalCut_compact (t c d : ℝ) : IsCompact (verticalCut t c d) := by
  rw [verticalCut_image]
  exact isCompact_Icc.image
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))

theorem verticalCut_connected {t c d : ℝ} (hcd : c ≤ d) : IsConnected (verticalCut t c d) := by
  rw [verticalCut_image]
  exact (isConnected_Icc hcd).image _
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn

theorem verticalCut_nontrivial {t c d : ℝ} (hcd : c < d) : (verticalCut t c d).Nontrivial := by
  refine ⟨⟨t, c⟩, ⟨rfl, le_rfl, hcd.le⟩, ⟨t, d⟩, ⟨rfl, hcd.le, le_rfl⟩, ?_⟩
  intro he
  exact hcd.ne (congrArg Complex.im he)

theorem closedRect_left_gap {a b c d t : ℝ} (ht : t ≤ b) :
    closedRect a t c d \ verticalCut t c d = closedRect a b c d ∩ {z : ℂ | z.re < t} := by
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    exact ⟨⟨hz.1, hz.2.1.trans ht, hz.2.2⟩,
      lt_of_le_of_ne hz.2.1 (fun he => hn ⟨he, hz.2.2⟩)⟩
  · rintro ⟨hz, hzt⟩
    exact ⟨⟨hz.1, hzt.le, hz.2.2⟩, fun hj => hzt.ne hj.1⟩

theorem closedRect_left_connected {a b c d t : ℝ} (hab : a ≤ b) (hat : a < t) (hcd : c ≤ d) :
    IsConnected (closedRect a b c d ∩ {z : ℂ | z.re < t}) := by
  have hconv := (closedRect_convex a b c d).inter
    ((convex_Iio t).linear_preimage Complex.reLm)
  exact hconv.isConnected ⟨⟨a, c⟩, ⟨⟨le_rfl, hab, le_rfl, hcd⟩, hat⟩⟩

end CriticalFK.F01
