import CriticalFK.P120Geometry
import CriticalFK.P126Paths
import MoT.S06O2R

/-! P130: circuits under isometries, the orientations of a slab, the two ends of the strip. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P130
open CriticalFK.S06 CriticalFK.P120

/-- A circuit about `z`: the data of `windingCost`. -/
structure Circ (D : ℂ → ℂ → ℝ≥0∞) (z : ℂ) (r : ℝ) (L : ℝ≥0∞) where
  path : InteriorPath (ann z r)
  sep : Separates path.1 z (3 * r)
  len : length D path.1 0 1 ≤ L

/-- Transport of a circuit by an isometry. -/
def Circ.map {D : ℂ → ℂ → ℝ≥0∞} {z : ℂ} {r : ℝ} {L : ℝ≥0∞} (Φ : ℂ ≃ᵢ ℂ)
    (c : Circ (fun x y => D (Φ x) (Φ y)) z r L) : Circ D (Φ z) r L where
  path := ⟨⟨fun t => Φ (c.path.1 t), Φ.continuous.comp c.path.1.continuous⟩, fun t ht => by
    have := c.path.2 t ht
    simpa [ann, Φ.dist_eq] using this⟩
  sep := by
    intro q h0 h1
    obtain ⟨t, ht, s, hs, h⟩ := c.sep ⟨fun t => Φ.symm (q t), Φ.symm.continuous.comp q.continuous⟩
      (by simp [h0]) (by
        have : dist (Φ.symm (q 1)) z = dist (q 1) (Φ z) := by
          conv_lhs => rw [← Φ.symm_apply_apply z]
          exact Φ.symm.dist_eq _ _
        simpa [this] using h1)
    refine ⟨t, ht, s, hs, ?_⟩
    have : Φ (c.path.1 s) = Φ (Φ.symm (q t)) := congrArg Φ h
    simpa using this
  len := c.len

theorem Circ.map_path {D : ℂ → ℂ → ℝ≥0∞} {z : ℂ} {r : ℝ} {L : ℝ≥0∞} (Φ : ℂ ≃ᵢ ℂ)
    (c : Circ (fun x y => D (Φ x) (Φ y)) z r L) (t : ℝ) : (c.map Φ).path.1 t = Φ (c.path.1 t) := rfl

theorem orient_re (k : ℤ) (u r : Bool) (z : ℂ) :
    (orient k u r z).re = k + (if r then z.re else -z.re) := by
  simp [orient]

theorem orient_im (k : ℤ) (u r : Bool) (z : ℂ) :
    (orient k u r z).im = if u then Real.pi - z.im else z.im := by
  simp [orient]

/-- Inverse of the orientation. -/
def orientInv (k : ℤ) (u r : Bool) (z : ℂ) : ℂ :=
  ⟨if r then z.re - k else k - z.re, if u then Real.pi - z.im else z.im⟩

theorem orient_isometry (k : ℤ) (u r : Bool) : Isometry (orient k u r) := by
  refine Isometry.of_dist_eq fun z w => ?_
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, orient_re, orient_re, orient_im, orient_im]
  congr 1
  cases u <;> cases r <;> simp <;> ring

def orientE (k : ℤ) (u r : Bool) : ℂ ≃ᵢ ℂ :=
  IsometryEquiv.mk' (orient k u r) (orientInv k u r) (fun z => by
    apply Complex.ext
    · rw [orient_re]; cases r <;> simp [orientInv]
    · rw [orient_im]; cases u <;> simp [orientInv]) (orient_isometry k u r)

theorem orientE_apply (k : ℤ) (u r : Bool) (z : ℂ) : orientE k u r z = orient k u r z := rfl

/-- The next slab in the direction of the chosen end. -/
def next (r : Bool) (k : ℤ) : ℤ := if r then k + 1 else k - 1

theorem orient_hub_one (k : ℤ) (u r : Bool) :
    orient k u r (hub 1) = orient (next r k) u r (hub 0) := by
  apply Complex.ext
  · rw [orient_re, orient_re, hub_re, hub_re]
    cases r <;> simp [next] <;> ring
  · rw [orient_im, orient_im, hub_im, hub_im]

theorem mem_strip {z : ℂ} : z ∈ points quantumStrip ↔ 0 < z.im ∧ z.im < Real.pi := by
  rw [MoT.S06O2.points_strip]; rfl

theorem orient_strip {k : ℤ} {u r : Bool} {z : ℂ} :
    orient k u r z ∈ points quantumStrip ↔ z ∈ points quantumStrip := by
  rw [mem_strip, mem_strip, orient_im]
  cases u <;> simp <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem coarseBox_strip : coarseBox ⊆ points quantumStrip := by
  rintro z ⟨_, _, h1, h2⟩
  exact mem_strip.2 ⟨h1, by linarith [Real.pi_gt_three]⟩

/-- The center of the slab `k` near the lower or the upper side. -/
def mid (k : ℤ) (u : Bool) : ℂ := ⟨k, if u then Real.pi - 1 else 1⟩

theorem orient_hub_zero (k : ℤ) (u r : Bool) : orient k u r (hub 0) = mid k u := by
  apply Complex.ext
  · rw [orient_re, hub_re]; cases r <;> simp [mid]
  · rw [orient_im, hub_im]; simp [mid]

theorem ann_mid_strip (k : ℤ) (u : Bool) : ann (mid k u) (1 / 4) ⊆ points quantumStrip := by
  rintro w ⟨-, hw⟩
  have h2 := abs_le.mp ((im_close w (mid k u)).trans hw.le)
  have h3 := Real.pi_gt_three
  rw [mem_strip]
  cases u <;> simp [mid] at h2 <;> constructor <;> linarith [h2.1, h2.2]

theorem ann_mid_re {k : ℤ} {u : Bool} {w : ℂ} (hw : w ∈ ann (mid k u) (1 / 4)) :
    (k : ℝ) - 1 / 2 ≤ w.re ∧ w.re ≤ k + 1 / 2 := by
  have h2 := abs_le.mp ((re_close w (mid k u)).trans hw.2.le)
  simp only [mid] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem compactify_near (r : Bool) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ v : ℂ,
    (if r then R ≤ v.re else v.re ≤ -R) →
      dist (CriticalFK.S04.compactify v) (if r then 1 else -1) < ε := by
  obtain ⟨R, hR⟩ := (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (1 + 2 / ε))).exists
  have h2e : 0 < 2 / ε := by positivity
  refine ⟨R, fun v hv => ?_⟩
  have hn : ‖Complex.exp v‖ = Real.exp v.re := Complex.norm_exp v
  have hI : ∀ w : ℂ, ‖w‖ - 1 ≤ ‖w + Complex.I‖ ∧ 1 - ‖w‖ ≤ ‖w + Complex.I‖ := by
    intro w
    have h1 := norm_sub_le (w + Complex.I) Complex.I
    have h2 := norm_sub_le (w + Complex.I) w
    simp only [add_sub_cancel_right, add_sub_cancel_left, Complex.norm_I] at h1 h2
    constructor <;> linarith
  unfold CriticalFK.S04.compactify CriticalFK.S04.cayley
  set w := Complex.exp v
  cases r with
  | true =>
    simp only [ite_true] at hv ⊢
    have h3 : 1 + 2 / ε < ‖w‖ := by rw [hn]; exact hR.trans_le (Real.exp_le_exp.2 hv)
    have h4 : 2 / ε < ‖w + Complex.I‖ := by linarith [(hI w).1]
    have h0 : w + Complex.I ≠ 0 := norm_pos_iff.1 (h2e.trans h4)
    have e : (w - Complex.I) / (w + Complex.I) - 1 = -(2 * Complex.I) / (w + Complex.I) := by
      field_simp; ring
    rw [dist_eq_norm, e, norm_div, norm_neg, norm_mul, Complex.norm_I]
    rw [div_lt_iff₀ (h2e.trans h4)]
    rw [div_lt_iff₀ hε] at h4
    simp; linarith
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hv ⊢
    have h3 : ‖w‖ * (1 + 2 / ε) < 1 := by
      rw [hn]
      calc Real.exp v.re * (1 + 2 / ε) < Real.exp v.re * Real.exp R := by gcongr
        _ ≤ Real.exp (-R) * Real.exp R := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    have h5 : 0 < ‖w‖ := by rw [hn]; exact Real.exp_pos _
    have h4 : ‖w‖ * (2 / ε) < ‖w + Complex.I‖ := by linarith [(hI w).2]
    have h6 : 0 < ‖w + Complex.I‖ := lt_trans (by positivity) h4
    have h0 : w + Complex.I ≠ 0 := norm_pos_iff.1 h6
    have e : (w - Complex.I) / (w + Complex.I) - -1 = (2 * w) / (w + Complex.I) := by
      field_simp; ring
    rw [dist_eq_norm, e, norm_div, norm_mul, div_lt_iff₀ h6]
    have : ‖w‖ * (2 / ε) * ε = ‖w‖ * 2 := by field_simp
    have := mul_lt_mul_of_pos_right h4 hε
    simp; linarith

theorem compactify_cont {z : ℂ} (hz : z.im = 0 ∨ z.im = Real.pi) :
    ContinuousAt CriticalFK.S04.compactify z := by
  have him : (Complex.exp z).im = 0 := by
    rw [Complex.exp_im]
    rcases hz with h | h <;> simp [h]
  have h0 : Complex.exp z + Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [him] at this
  unfold CriticalFK.S04.compactify CriticalFK.S04.cayley
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h0

end CriticalFK.P130
