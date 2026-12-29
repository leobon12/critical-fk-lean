import CriticalFK.P2128Raw
import CriticalFK.P1351

/-! P2128, letters of a slice. A word with letters w (true: outer base) is cut into classes f; `norm` lists the classes K one after the other, in each class first the outer letters.
If each class has one outer letter, the letters of `norm` are given by the sizes of the classes (`norm_letters`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128

section norm
variable {N : ℕ} (w : Fin N → Bool) (f : Fin N → ℕ)

/-- The letters of the class k. -/
def cls (k : ℕ) : List (Fin N) := (List.finRange N).filter fun i => f i = k
def norm (K : List ℕ) : List (Fin N) := K.flatMap fun k => ((cls f k).filter fun i => w i = true) ++ (cls f k).filter fun i => w i = false

variable {w f}

theorem mem_cls {k i} : i ∈ cls f k ↔ f i = k := by simp [cls]

/-- A class has one outer letter. -/
def One (w : Fin N → Bool) (f : Fin N → ℕ) (k : ℕ) : Prop := ∃ i, f i = k ∧ w i = true ∧ ∀ j, f j = k → w j = true → j = i

theorem one_list {k i} (h : f i = k ∧ w i = true ∧ ∀ j, f j = k → w j = true → j = i) : ((cls f k).filter fun i => w i = true) = [i] := by
  have h1 : ((cls f k).filter fun i => w i = true).Nodup := ((List.nodup_finRange _).filter _).filter _
  exact List.perm_singleton.1 ((List.perm_ext_iff_of_nodup h1 (List.nodup_singleton _)).2 fun j => by
    simp only [List.mem_filter, mem_cls, decide_eq_true_eq, List.mem_singleton]
    exact ⟨fun hj => h.2.2 j hj.1 hj.2, by rintro rfl; exact ⟨h.1, h.2.1⟩⟩)

theorem one_length {k} (h : One w f k) : ((cls f k).filter fun i => w i = false).length = (cls f k).length - 1 := by
  obtain ⟨i, h⟩ := h
  have h1 := (List.filter_append_perm (fun i => decide (w i = true)) (cls f k)).length_eq
  rw [List.length_append, one_list h, List.length_singleton] at h1
  have h2 : (fun i => !decide (w i = true)) = fun i => decide (w i = false) := by funext i; cases w i <;> rfl
  rw [h2] at h1; omega

theorem norm_letters {K : List ℕ} (h : ∀ k ∈ K, One w f k) : (norm w f K).map w = K.flatMap fun k => true :: List.replicate ((cls f k).length - 1) false := by
  unfold norm
  rw [List.map_flatMap]
  refine List.flatMap_congr fun k hk => ?_
  obtain ⟨i, hi⟩ := h k hk
  rw [List.map_append, one_list hi, ← one_length ⟨i, hi⟩, List.map_singleton, hi.2.1]
  rw [List.singleton_append, List.cons_inj_right, List.eq_replicate_iff]
  refine ⟨List.length_map _, fun b hb => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
  simpa using (List.mem_filter.1 hj).2

theorem mem_norm {K : List ℕ} {i} : i ∈ norm w f K ↔ f i ∈ K := by
  unfold norm
  simp only [List.mem_flatMap, List.mem_append, List.mem_filter, mem_cls, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> exact hk
  · intro h; refine ⟨_, h, ?_⟩; cases w i <;> simp

/-- Outer letters stand first in their class. -/
def Lead (w : Fin N → Bool) (f : Fin N → ℕ) (k : ℕ) : Prop := ∀ i j, f i = k → f j = k → w i = true → w j = false → i < j

/-- The order of the ring is the order of the classes. -/
theorem norm_sorted {K : List ℕ} (hl : ∀ k ∈ K, Lead w f k) (hK : K.Pairwise fun k l => ∀ i j, f i = k → f j = l → i < j) : (norm w f K).Pairwise (· < ·) := by
  have hc (k) : (cls f k).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  unfold norm
  rw [List.pairwise_flatMap]
  refine ⟨fun k hk => List.pairwise_append.2 ⟨(hc k).filter _, (hc k).filter _, fun i hi j hj => ?_⟩, hK.imp fun {k l} h i hi j hj => ?_⟩
  · simp only [List.mem_filter, mem_cls, decide_eq_true_eq] at hi hj
    exact hl k hk i j hi.1 hj.1 hi.2 hj.2
  · refine h i j ?_ ?_
    · rcases List.mem_append.1 hi with h | h <;> exact mem_cls.1 (List.mem_filter.1 h).1
    · rcases List.mem_append.1 hj with h | h <;> exact mem_cls.1 (List.mem_filter.1 h).1

theorem sorted_eq {I J : List (Fin N)} (hI : I.Pairwise (· < ·)) (hJ : J.Pairwise (· < ·)) (h : ∀ i, i ∈ I ↔ i ∈ J) : I = J :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 (lt_asymm h2)) hI hJ ((List.perm_ext_iff_of_nodup (hI.imp fun h => h.ne) (hJ.imp fun h => h.ne)).2 h)
end norm

/-! ### A piece of the ring -/
section cut
variable {N : ℕ} {w : Fin N → Bool} {f : Fin N → ℕ}

/-- The slice in the order of the ring. -/
def cutOf (f : Fin N → ℕ) (lo hi : ℕ) : List (Fin N) := (List.finRange N).filter fun i => lo ≤ f i ∧ f i < hi

theorem mem_cut {lo hi i} : i ∈ cutOf f lo hi ↔ lo ≤ f i ∧ f i < hi := by simp [cutOf]
theorem cut_sorted (lo hi) : (cutOf f lo hi).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _

/-- The classes of a slice in the order of the ring. -/
def classes (rev : Bool) (lo hi : ℕ) : List ℕ := if rev then (List.range' lo (hi-lo)).reverse else List.range' lo (hi-lo)

theorem mem_classes {rev lo hi k} : k ∈ classes rev lo hi ↔ lo ≤ k ∧ k < hi := by
  unfold classes; cases rev <;> simp <;> omega

theorem classes_order {rev : Bool} {lo hi : ℕ} (hm : ∀ i j, i ≤ j → if rev then f j ≤ f i else f i ≤ f j) :
    (classes rev lo hi).Pairwise fun k l => ∀ i j, f i = k → f j = l → i < j := by
  unfold classes
  cases rev with
  | false =>
    refine (List.pairwise_lt_range' (s := lo) (n := hi-lo)).imp fun {k l} h i j hi hj => ?_
    by_contra h'
    have := hm j i (not_lt.1 h')
    simp only [Bool.false_eq_true, ite_false] at this; omega
  | true =>
    rw [ite_eq_left rfl, List.pairwise_reverse]
    refine (List.pairwise_lt_range' (s := lo) (n := hi-lo)).imp fun {k l} h i j hi hj => ?_
    by_contra h'
    have := hm j i (not_lt.1 h')
    simp only [ite_true] at this; omega

theorem cut_norm {rev : Bool} {lo hi : ℕ} (hm : ∀ i j, i ≤ j → if rev then f j ≤ f i else f i ≤ f j) (hl : ∀ k, lo ≤ k → k < hi → Lead w f k) :
    cutOf f lo hi = norm w f (classes rev lo hi) :=
  sorted_eq (cut_sorted lo hi) (norm_sorted (fun k hk => hl k (mem_classes.1 hk).1 (mem_classes.1 hk).2) (classes_order hm)) fun i => by rw [mem_cut, mem_norm, mem_classes]

/-- The head of a slice first. -/
def headOf (w : Fin N → Bool) (f : Fin N → ℕ) (lo hi : ℕ) : List (Fin N) :=
  (cutOf f lo hi).filter (fun i => w i = true ∧ f i = lo) ++ (cutOf f lo hi).filter fun i => ¬ (w i = true ∧ f i = lo)

theorem head_norm {lo hi : ℕ} (hlo : lo < hi) (hm : ∀ i j, i ≤ j → f i ≤ f j) (hl : ∀ k, lo < k → k < hi → Lead w f k) : headOf w f lo hi = norm w f (classes false lo hi) := by
  have e1 : classes false lo hi = lo :: classes false (lo+1) hi := by
    unfold classes
    simp only [Bool.false_eq_true, ite_false]
    rw [show hi - lo = (hi - (lo+1)) + 1 by omega, List.range'_succ]
  have e2 : norm w f (classes false lo hi) = ((cls f lo).filter fun i => w i = true) ++ (((cls f lo).filter fun i => w i = false) ++ norm w f (classes false (lo+1) hi)) := by
    rw [e1]; unfold norm; rw [List.flatMap_cons, List.append_assoc]
  rw [e2]
  unfold headOf
  congr 1
  · refine sorted_eq ((cut_sorted _ _).filter _) (((List.pairwise_lt_finRange _).filter _).filter _) fun i => ?_
    simp only [List.mem_filter, mem_cut, mem_cls, decide_eq_true_eq]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1.ge, by omega⟩, h2, h1⟩
  · refine sorted_eq ((cut_sorted _ _).filter _) (List.pairwise_append.2 ⟨((List.pairwise_lt_finRange _).filter _).filter _,
      norm_sorted (fun k hk => ?_) (classes_order (rev := false) (by simpa using hm)), fun i hi j hj => ?_⟩) fun i => ?_
    · have := mem_classes.1 hk; exact hl k (by omega) this.2
    · have h1 := mem_cls.1 (List.mem_filter.1 hi).1
      have h2 := (mem_classes.1 (mem_norm.1 hj)).1
      by_contra h
      have := hm j i (not_lt.1 h); omega
    · simp only [List.mem_filter, mem_cut, mem_cls, decide_eq_true_eq, List.mem_append, mem_norm, mem_classes]
      cases w i <;> simp <;> omega
end cut

/-! ### Numbers of outer letters -/
section count
variable {N : ℕ} {w : Fin N → Bool}

def cnt (w : Fin N → Bool) (i : ℕ) : ℕ := ((List.ofFn w).take i).count true

theorem cnt_succ (i : Fin N) : cnt w (i+1) = cnt w i + if w i then 1 else 0 := by
  unfold cnt
  rw [List.take_add_one, List.count_append]
  congr 1
  rw [List.getElem?_eq_getElem (by simp)]
  simp [List.count_singleton]
theorem cnt_mono {i j : ℕ} (h : i ≤ j) : cnt w i ≤ cnt w j := (List.take_sublist_take_left h).count_le _

theorem cnt_lt {i j : Fin N} (h : i < j) (hj : w j = true) : cnt w (i+1) < cnt w (j+1) := by
  have h1 := cnt_succ (w := w) j
  rw [hj, ite_eq_left rfl] at h1
  have := cnt_mono (w := w) (show i.val+1 ≤ j.val from h)
  omega

theorem cnt_exists {k : ℕ} : ∀ n ≤ N, k < cnt w n → ∃ i : Fin N, w i = true ∧ cnt w (i+1) = k+1 := by
  intro n
  induction n with
  | zero => intro _ h; simp [cnt] at h
  | succ n ih =>
    intro hn h
    by_cases h' : k < cnt w n
    · exact ih (by omega) h'
    · have h1 := cnt_succ (w := w) ⟨n, hn⟩
      dsimp only at h1
      cases h2 : w ⟨n, hn⟩ with
      | false => rw [h2] at h1; simp at h1; omega
      | true => rw [h2, ite_eq_left rfl] at h1; exact ⟨_, h2, by dsimp only; omega⟩

theorem one_cnt {k : ℕ} (h : k < cnt w N) : One w (fun i => cnt w (i+1) - 1) k := by
  obtain ⟨i, h1, h2⟩ := cnt_exists N le_rfl h
  refine ⟨i, by dsimp only; omega, h1, fun j hj hw => ?_⟩
  dsimp only at hj
  have h3 := cnt_succ (w := w) j
  rw [hw, ite_eq_left rfl] at h3
  rcases lt_trichotomy i j with h | h | h
  · have := cnt_lt h hw; omega
  · exact h.symm
  · have := cnt_lt h h1; omega

theorem lead_cnt {k : ℕ} (h : 0 < k ∨ ∀ i : Fin N, 0 < cnt w (i.val+1)) : Lead w (fun i => cnt w (i+1) - 1) k := by
  intro i j hi hj h1 h2
  dsimp only at hi hj
  rcases lt_trichotomy i j with h' | h' | h'
  · exact h'
  · subst h'; rw [h1] at h2; cases h2
  · have h3 := cnt_lt h' h1
    rcases h with h | h
    · omega
    · have := h j; omega

theorem mono_cnt (i j : Fin N) (h : i ≤ j) : cnt w (i+1) - 1 ≤ cnt w (j+1) - 1 :=
  Nat.sub_le_sub_right (cnt_mono (Nat.succ_le_succ h)) 1

theorem cnt_card : cnt w N = (Finset.univ.filter fun i => w i = true).card := by
  have h1 : (Finset.univ.filter fun i => w i = true) = ((List.finRange N).filter fun i => w i = true).toFinset := by ext i; simp
  rw [h1, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  unfold cnt
  rw [List.take_of_length_le (by simp), List.ofFn_eq_map, List.count, List.countP_map, List.countP_eq_length_filter]
  congr 2
end count

section head
variable {N : ℕ} {w : Fin N → Bool} {f : Fin N → ℕ} {lo hi : ℕ}

theorem mem_head {i} : i ∈ headOf w f lo hi ↔ i ∈ cutOf f lo hi := by
  unfold headOf
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  tauto

theorem head_nodup : (headOf w f lo hi).Nodup := by
  have h : (cutOf f lo hi).Nodup := (cut_sorted lo hi).imp fun h => h.ne
  refine List.nodup_append.2 ⟨h.filter _, h.filter _, fun a ha b hb e => ?_⟩
  subst e
  exact of_decide_eq_true (List.mem_filter.1 hb).2 (of_decide_eq_true (List.mem_filter.1 ha).2)

theorem cut_filter (c : Bool) : ((cutOf f lo hi).filter fun i => w i = c) = (List.finRange N).filter fun i => lo ≤ f i ∧ f i < hi ∧ w i = c :=
  sorted_eq ((cut_sorted _ _).filter _) ((List.pairwise_lt_finRange _).filter _) fun i => by simp [mem_cut, and_assoc]

theorem head_filter (hm : ∀ i j, i ≤ j → f i ≤ f j) (c : Bool) : ((headOf w f lo hi).filter fun i => w i = c) = (List.finRange N).filter fun i => lo ≤ f i ∧ f i < hi ∧ w i = c := by
  refine sorted_eq ?_ ((List.pairwise_lt_finRange _).filter _) fun i => by rw [List.mem_filter, mem_head]; simp [mem_cut, and_assoc]
  unfold headOf
  rw [List.filter_append]
  refine List.pairwise_append.2 ⟨((cut_sorted _ _).filter _).filter _, ((cut_sorted _ _).filter _).filter _, fun i hi j hj => ?_⟩
  simp only [List.mem_filter, mem_cut, decide_eq_true_eq] at hi hj
  obtain ⟨⟨-, h1, h2⟩, h3⟩ := hi
  obtain ⟨⟨⟨h4, -⟩, h5⟩, h6⟩ := hj
  by_contra h
  have := hm j i (not_lt.1 h)
  exact h5 ⟨by rw [h6, ← h3, h1], by omega⟩
end head

/-! ### The word of a slice from its runs -/

/-- The letters of a slice with the runs r. -/
def letters (rev : Bool) (c : ℕ) (r : List ℕ) : List Bool := (classes rev 0 c).flatMap fun j => true :: List.replicate (r.getD j 0) false

theorem classes_shift (rev : Bool) (lo hi : ℕ) : classes rev lo hi = (classes rev 0 (hi-lo)).map (lo + ·) := by
  have : List.range' lo (hi-lo) = (List.range' 0 (hi-lo-0)).map (lo + ·) := by
    rw [List.map_add_range']; simp
  unfold classes
  rw [this]
  cases rev <;> simp

theorem norm_runs {N : ℕ} {w : Fin N → Bool} {f : Fin N → ℕ} {rev : Bool} {lo hi : ℕ} (h : ∀ k, lo ≤ k → k < hi → One w f k) :
    (norm w f (classes rev lo hi)).map w = letters rev (hi-lo) ((List.range (hi-lo)).map fun j => (cls f (lo+j)).length - 1) := by
  rw [norm_letters fun k hk => h k (mem_classes.1 hk).1 (mem_classes.1 hk).2, classes_shift, List.flatMap_map]
  refine List.flatMap_congr fun j hj => ?_
  have := (mem_classes.1 hj).2
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this]; rfl
end CriticalFK.P2128
#print axioms CriticalFK.P2128.head_norm
#print axioms CriticalFK.P2128.norm_letters
#print axioms CriticalFK.P2128.one_cnt
#print axioms CriticalFK.P2128.norm_runs
#print axioms CriticalFK.P2128.head_filter
