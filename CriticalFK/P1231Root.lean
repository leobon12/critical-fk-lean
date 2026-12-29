import CriticalFK.P909Contracts
import CriticalFK.P910Regular

/-! P1231: deterministic facts about a matched root: the ranks of the detached disks, and the sizes and windows of the children. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1231
open S48 P658 P909

abbrev Split := S08.SideLengths × List F14.Step

/-- The numbers of the detached disks, large ones first. -/
def order (q : Split) : List ℕ := (List.range q.2.length).mergeSort fun a b => decide (sizeAt q a ≥ sizeAt q b)

theorem order_perm (q : Split) : (order q).Perm (List.range q.2.length) := List.mergeSort_perm _ _
theorem order_length (q : Split) : (order q).length = q.2.length := by rw [(order_perm q).length_eq, List.length_range]
theorem order_nodup (q : Split) : (order q).Nodup := (order_perm q).nodup_iff.2 List.nodup_range
theorem mem_order {q : Split} {j : ℕ} : j ∈ order q ↔ j < q.2.length := by rw [(order_perm q).mem_iff, List.mem_range]

/-- The rank of the detached disk `j`; numbers behind the end of the word keep their place. -/
def rk (q : Split) (j : ℕ) : ℕ := if j < q.2.length then (order q).idxOf j else j

theorem rk_lt {q : Split} {j : ℕ} (h : j < q.2.length) : rk q j < q.2.length := by
  unfold rk; rw [ite_eq_left h, ← order_length q]; exact List.idxOf_lt_length_iff.2 (mem_order.2 h)

theorem rk_injective (q : Split) : Function.Injective (rk q) := by
  intro i j h
  by_cases hi : i < q.2.length <;> by_cases hj : j < q.2.length
  · unfold rk at h
    rw [ite_eq_left hi, ite_eq_left hj] at h
    exact (List.idxOf_inj (mem_order.2 hi)).1 h
  · have := rk_lt hi
    rw [h] at this; unfold rk at this; rw [ite_eq_right hj] at this; exact absurd this hj
  · have := rk_lt hj
    rw [← h] at this; unfold rk at this; rw [ite_eq_right hi] at this; exact absurd this hi
  · unfold rk at h; rwa [ite_eq_right hi, ite_eq_right hj] at h

theorem pick_eq (q : Split) (i : ℕ) : pick q i = ((order q)[i]?).getD 0 := rfl

theorem rk_pick {q : Split} {i : ℕ} (h : i < q.2.length) : rk q (pick q i) = i := by
  have h1 : i < (order q).length := by rwa [order_length]
  have h2 : pick q i = (order q)[i] := by rw [pick_eq, List.getElem?_eq_getElem h1]; rfl
  have h3 : pick q i < q.2.length := by rw [h2]; exact mem_order.1 (List.getElem_mem h1)
  unfold rk
  rw [ite_eq_left h3, h2]
  exact (order_nodup q).idxOf_getElem i h1

theorem pick_out {q : Split} {i : ℕ} (h : q.2.length ≤ i) : pick q i = 0 := by
  rw [pick_eq, List.getElem?_eq_none (by rwa [order_length])]; rfl

/-- Perimeter and window of the detached disk `j`, and of the one with rank `i`. -/
def ask (w : Window) (q : Split) (j : ℕ) : ℕ × Window := (sizeAt q j, P799.windows w q j)
def kidAt (w : Window) (q : Split) (i : ℕ) : ℕ × Window := ask w q (pick q i)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- Every rank is taken by a jump. -/
def Ranks (v : S07.CornerPath) : Prop :=
  ∀ i, (S07.jumpEnumeration v (bySize v i)).isSome ∧ {m | S07.jumpSize v (bySize v i) < S07.jumpSize v m}.ncard = i

theorem ranks_ae (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, Ranks (Φ.path z []) := by
  filter_upwards [P660.fan_good h, P910.ranks_ae h] with z h1 h2 i
  exact P910.bySize_rank (h1 []).1.2.2.1.1.2.1 (h2 []) i

variable {X X' : ℕ → FanInput} {w : ℕ → Window} {z z' : Z}

theorem match_kids (h : RootMatch Φ X w z) (hr : Ranks (Φ.path z [])) (i : ℕ) :
    (∀ᶠ n in atTop, i < (rich (w n) (X n)).1.2.length) ∧
    (∀ᶠ n in atTop, Fit (kidAt (w n) (rich (w n) (X n)).1 i).1 (kidAt (w n) (rich (w n) (X n)).1 i).2) ∧
    Tendsto (fun n => (kidAt (w n) (rich (w n) (X n)).1 i).1) atTop atTop ∧
    ∀ δ > 0, ∀ᶠ n in atTop, StartClose δ (toStart (kidStart Φ.start (Φ.path z []) i)) (toStart (ratio (kidAt (w n) (rich (w n) (X n)).1 i))) := by
  refine ⟨?_, (h.step i 1 one_pos).mono fun n hn => hn.2.2.1, ?_, fun δ hδ => (h.step i δ hδ).mono fun n hn => hn.2.2.2.1⟩
  · have hne : S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i) ≠ S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) (i + 1)) := fun he => by
      have h1 := (hr i).2
      rw [he, (hr (i + 1)).2] at h1
      omega
    have hp := abs_pos.2 (sub_ne_zero.2 hne)
    filter_upwards [h.step i _ (half_pos hp), h.step (i + 1) _ (half_pos hp)] with n h1 h2
    by_contra hlt
    rw [not_lt] at hlt
    have g1 := h1.2.1
    have g2 := h2.2.1
    rw [pick_out hlt] at g1
    rw [pick_out (hlt.trans i.le_succ)] at g2
    have g3 := abs_sub_le (S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i)) ((sizeAt (rich (w n) (X n)).1 0 : ℝ) / (X n).1.1)
      (S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) (i + 1)))
    rw [abs_sub_comm (S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i)) ((sizeAt (rich (w n) (X n)).1 0 : ℝ) / (X n).1.1)] at g3
    linarith
  · have hpos : 0 < S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i) := P660.jump_pos (hr i).1
    set s := S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i)
    refine tendsto_atTop.2 fun N => ?_
    have h2 : Tendsto (fun n => s / 2 * ((X n).1.1 : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp h.size).const_mul_atTop (half_pos hpos)
    filter_upwards [h.step i _ (half_pos hpos), h2.eventually_ge_atTop (N : ℝ), h.size.eventually_ge_atTop 1] with n h3 h4 h5
    have h6 := (abs_lt.1 h3.2.1).1
    have h7 : (0 : ℝ) < (X n).1.1 := by exact_mod_cast h5
    have h8 : s / 2 < (sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i) : ℝ) / (X n).1.1 := by linarith
    rw [lt_div_iff₀ h7] at h8
    have : (N : ℝ) ≤ sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i) := h4.trans h8.le
    exact_mod_cast this

/-- A matched root is read from the records only. -/
theorem match_congr (h : RootMatch Φ X w z) (h1 : ∀ n, (X' n).1.1 = (X n).1.1)
    (h2 : ∀ n, rich (w n) (X' n) = rich (w n) (X n)) (h3 : limitRich Φ z' = limitRich Φ z) : RootMatch Φ X' w z' := by
  have h4 : Φ.path z' [] = Φ.path z [] := congrArg Prod.fst h3
  have h5 : Φ.marks z' [] 0 = Φ.marks z [] 0 := congrArg (fun p : LimitRich => p.2.1) h3
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  constructor
  · simpa only [h1] using a1
  · simpa only [h1] using a2
  · simpa only [h1, h2, h4] using a3
  · simpa only [h2, h5] using a4
  · simpa only [h1, h2, h4] using a5
  · simpa only [h2, h3] using a6
  · simpa only [h2, h3] using a7

theorem match_sub (h : RootMatch Φ X w z) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    RootMatch Φ (X ∘ r) (w ∘ r) z :=
  ⟨h.size.comp hr, hr.eventually h.fit, fun ε hε => hr.eventually (h.path ε hε), fun ε hε => hr.eventually (h.source ε hε),
    fun i δ hδ => hr.eventually (h.step i δ hδ), fun j => hr.eventually (h.board j), fun j hj ε hε => hr.eventually (h.free j hj ε hε)⟩

end CriticalFK.P1231
#print axioms CriticalFK.P1231.match_kids
#print axioms CriticalFK.P1231.match_congr
