import CriticalFK.P474Plan
import CriticalFK.P474AELengths
import CriticalFK.P474RandomFork
import BrownianMotion.StochasticIntegral.Cadlag

/-! Local a.e. identification of the two pieces of a fork splice. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P933
open S07

def Crossing (v : CornerPath) (a : S07.Side) (u : ℝ) (t : ℝ≥0) : Prop :=
  IsJump v (t, a) ∧ sidePath v a t < u ∧ u < sideLeft v a t ∧
    ∀ r < t, u < sidePath v a r

def redirected (z : S05.Split) (c : ℝ) (a : S07.Side) (u : ℝ)
    (w : P474.FieldInput) : CornerPath :=
  branchPath (S44.branchInField (freshMarked w.1.1 (S44.sideLabel z a u)) c w.2)

def selectedChild (c : ℝ) (a : S07.Side) (u : ℝ) (w : P474.FieldInput)
    (t : ℝ≥0) : CornerPath :=
  S44.childPaths (m := 1) c w (t, a)
    (fun _ => S44.cutLabel a (sideLeft (P474.inputPath c w) a t)
      (sidePath (P474.inputPath c w) a t) u) 0

theorem cutLabel_mem {a : S07.Side} {hi lo u : ℝ} (hl : lo < u) (hh : u < hi) :
    S44.cutLabel a hi lo u ∈ Ioo (0 : ℝ) 1 := by
  have hd : 0 < hi - lo := sub_pos.2 (hl.trans hh)
  cases a <;> simp only [S44.cutLabel, mem_Ioo] <;>
    constructor
  · exact div_pos (sub_pos.2 hh) hd
  · exact (div_lt_one hd).2 (by linarith)
  · exact div_pos (sub_pos.2 hl) hd
  · exact (div_lt_one hd).2 (by linarith)

theorem crossing_unique {v : CornerPath} {a : S07.Side} {u : ℝ} {s t : ℝ≥0}
    (hs : Crossing v a u s) (ht : Crossing v a u t) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact (lt_asymm hs.2.1 (ht.2.2.2 s h)).elim
  · exact h
  · exact (lt_asymm ht.2.1 (hs.2.2.2 t h)).elim

def centered (z : S05.LengthPath) : S05.LengthPath :=
  ⟨fun r => z.val r - z.val 0, z.property.sub continuous_const.isCadlag⟩

def delayed (z : S05.LengthPath) (t : ℝ≥0) : S05.LengthPath :=
  ⟨fun r => z.val (r - t), z.property.comp_of_monotone_of_continuous
    (fun _ _ h => tsub_le_tsub_right h t) (continuous_id.sub continuous_const)⟩

theorem cadlag_eq_on {z y : S05.LengthPath} {s t : ℝ≥0}
    (he : ∀ᵐ r : ℝ, s < r.toNNReal → r.toNNReal < t →
      z.val r.toNNReal = y.val r.toNNReal)
    {u : ℝ≥0} (hu : u ∈ Ico s t) : z.val u = y.val u := by
  let d : S05.LengthPath := ⟨fun r => z.val r - y.val r, z.property.sub y.property⟩
  have hd : ∀ᵐ r : ℝ, s < r.toNNReal → r.toNNReal < t → d.val r.toNNReal = 0 := by
    filter_upwards [he] with r hr hs ht
    exact sub_eq_zero.2 (hr hs ht)
  exact sub_eq_zero.1 (P474.cadlag_eq_const_on hd hu)

theorem prefix_of_ae {v v' : CornerPath} {t : ℝ≥0}
    (he : ∀ᵐ r : ℝ, 0 < r → r.toNNReal < t →
      v'.2.val r.toNNReal - v'.2.val 0 = v.2.val r.toNNReal - v.2.val 0) :
    ∀ r < t, v'.2.val r - v'.2.val 0 = v.2.val r - v.2.val 0 := by
  intro r hr
  apply cadlag_eq_on (z := centered v'.2) (y := centered v.2) (s := 0) ?_
    ⟨zero_le, hr⟩
  filter_upwards [he] with x hx hx0 hxt
  exact hx (Real.toNNReal_pos.1 hx0) hxt

theorem tail_of_ae {v child : CornerPath} {t : ℝ≥0}
    (he : ∀ᵐ r : ℝ, t < r.toNNReal →
      v.2.val r.toNNReal = child.2.val (r.toNNReal - t)) :
    ∀ r, t ≤ r → v.2.val r = child.2.val (r - t) := by
  intro r hr
  apply cadlag_eq_on (z := v.2) (y := delayed child.2 t) (s := t) (t := r + 1) ?_
    ⟨hr, by simp⟩
  filter_upwards [he] with x hx hxt _
  exact hx hxt

end CriticalFK.P933
