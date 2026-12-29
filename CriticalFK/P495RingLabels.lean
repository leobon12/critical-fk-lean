import CriticalFK.P495BoundaryModulus
import CriticalFK.P495RecordCharts

/-! P495: neighbouring slots and the two orientations of the ring in boundary time. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P495
open S48 S04 S03

theorem wordRank_le {k l : ℕ} (w : RingWord k l) (i : Fin (k + l)) (b : Bool) :
    wordRank w i b ≤ if b then k else l := by
  have hc : (Finset.univ.filter (fun j => w.val j = false)).card = l := by
    have he := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k + l)))) (fun j => w.val j = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin, w.property] at he
    omega
  have hle : wordRank w i b ≤ (Finset.univ.filter (fun j => w.val j = b)).card :=
    Finset.card_le_card (by
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.2⟩)
  cases b
  · simpa only [Bool.false_eq_true, ↓reduceIte, hc] using hle
  · simpa only [↓reduceIte, w.property] using hle

theorem label_neighbor (ν : MeasureTheory.Measure ℂ) (z : ℂ) {k : ℕ} (hk : 0 < k) (i m : ℕ) :
    boundaryLabel ν z (((i + k - 1 + m) % k : ℕ) / (k : ℝ)) =
      boundaryLabel ν z ((i : ℝ) / k + ((m : ℝ) - 1) / k) := by
  rw [label_fraction_mod ν z hk]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : ((i + k - 1 + m : ℕ) : ℝ) / k = ((i : ℝ) / k + ((m : ℝ) - 1) / k) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    field_simp
    <;> ring
  rw [he, P91.label_add_one]

theorem ringSlot_label (ν : MeasureTheory.Measure ℂ) (z : ℂ) (c : P191.CutCode)
    (side : Bool) (i : Fin (c.1.1 + c.1.2)) (hk : 0 < (codeDisk c side).1) :
    boundaryLabel ν z ((ringSlot c side i : ℝ) / (codeDisk c side).1) =
      boundaryLabel ν z (if side then -(wordRank c.2.1 i false : ℝ) / c.1.2
        else (wordRank c.2.1 i true : ℝ) / c.1.1) := by
  cases side
  · rfl
  · change 0 < c.1.2 at hk
    change boundaryLabel ν z (((c.1.2 - wordRank c.2.1 i false) % c.1.2 : ℕ) / (c.1.2 : ℝ)) = _
    rw [label_fraction_mod ν z hk]
    have hl : wordRank c.2.1 i false ≤ c.1.2 := wordRank_le _ _ false
    have hk' : (c.1.2 : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [Nat.cast_sub hl]
    have he : ((c.1.2 : ℝ) - wordRank c.2.1 i false) / c.1.2 =
        -(wordRank c.2.1 i false : ℝ) / c.1.2 + 1 := by field_simp; ring
    rw [he, P91.label_add_one]
    rfl

theorem neighbor_label_near {y : LoopDisk} (hy : RegularDisk y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t : ℝ) (k i m : ℕ), 0 < k → m ≤ 2 → 1 / (k : ℝ) < δ →
      dist (OnePoint.some ((rerootDisk y t).label (((i + k - 1 + m) % k : ℕ) / (k : ℝ))) : ST3.Sphere)
        (OnePoint.some ((rerootDisk y t).label ((i : ℝ) / k))) < ε := by
  obtain ⟨δ, hδ, hd⟩ := reroot_label_modulus hy hε
  refine ⟨δ, hδ, fun t k i m hk hm hsmall => ?_⟩
  change dist (OnePoint.some (boundaryLabel _ _ _) : ST3.Sphere) _ < ε
  rw [label_neighbor _ _ hk]
  apply hd
  rw [add_sub_cancel_left, abs_div, abs_of_pos (show (0 : ℝ) < k by exact_mod_cast hk)]
  apply lt_of_le_of_lt _ hsmall
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  rw [abs_le]
  constructor <;> have hm' : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  · linarith [Nat.cast_nonneg (α := ℝ) m]
  · linarith

#print axioms ringSlot_label
#print axioms neighbor_label_near
end CriticalFK.P495
