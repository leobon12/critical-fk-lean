import CriticalFK.P1302PlacesFew
import CriticalFK.P1598Birth

/-! P1598: the number of skeletons of the charts of one key grows like a power of the number of forgotten steps. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

/-- A place between intervals: a part of the lengths plus a number of free places. -/
theorem spot_axis {ι α : Type*} [Fintype ι] (A : ι → α) (l r : ι → ℕ) (S : Finset α) (T : α → ℕ)
    (hsep : ∀ i j, i ≠ j → A i = A j → r i ≤ l j ∨ r j ≤ l i)
    (hle : ∀ i, r i ≤ T (A i)) (hA : ∀ i, A i ∈ S) {a : α} (ha : a ∈ S) {t : ℕ} (ht : t ≤ T a)
    (hfree : ∀ i, A i = a → r i ≤ t ∨ t ≤ l i) :
    ∃ (J : Finset ι) (g : ℕ), g ≤ ∑ a ∈ S, T a - ∑ i, (r i - l i) ∧ t = ∑ j ∈ J, (r j - l j) + g := by
  let l' := fun (a : α) (i : ι) => if A i = a then l i else 0
  let r' := fun (a : α) (i : ι) => if A i = a then r i else 0
  have hs : ∀ a i j, i ≠ j → r' a i ≤ l' a j ∨ r' a j ≤ l' a i := by
    intro a i j hij
    simp only [l', r']
    by_cases h1 : A i = a <;> by_cases h2 : A j = a <;> simp only [h1, h2, ite_true, ite_false]
    · exact hsep i j hij (h1.trans h2.symm)
    · exact .inr (Nat.zero_le _)
    · exact .inl (Nat.zero_le _)
    · exact .inl le_rfl
  have hle' : ∀ a i, r' a i ≤ T a := by
    intro a i
    simp only [r']
    split_ifs with h
    · exact h ▸ hle i
    · exact Nat.zero_le _
  have e : ∀ a i, r' a i - l' a i = if A i = a then r i - l i else 0 := by
    intro a i; simp only [l', r']; split_ifs <;> simp
  have h1 : ∀ a, ∑ i, (if A i = a then r i - l i else 0) + (gaps (l' a) (r' a) (T a)).card = T a := by
    intro a
    have h := cut_sum (l' a) (r' a) (hs a) (T a) fun i => .inl (hle' a i)
    rw [Finset.filter_true_of_mem fun i _ => hle' a i] at h
    simpa only [e] using h
  have h2 : ∑ a ∈ S, T a = ∑ i, (r i - l i) + ∑ a ∈ S, (gaps (l' a) (r' a) (T a)).card := by
    have : ∑ i, (r i - l i) = ∑ a ∈ S, ∑ i, (if A i = a then r i - l i else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by simp [hA i]
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (h1 a).symm
  have h := cut_sum (l' a) (r' a) (hs _) t fun j => by
    simp only [l', r']
    split_ifs with hj
    · exact hfree j hj
    · exact .inl (Nat.zero_le _)
  refine ⟨Finset.univ.filter fun j => r' a j ≤ t ∧ A j = a, (gaps (l' a) (r' a) t).card, ?_, ?_⟩
  · have h3 := gaps_mono (l' a) (r' a) ht
    have h4 := Finset.single_le_sum (f := fun a => (gaps (l' a) (r' a) (T a)).card) (fun a _ => Nat.zero_le _) ha
    omega
  · refine h.symm.trans ?_
    congr 1
    simp only [e]
    rw [← Finset.sum_filter, Finset.filter_filter]

variable {c : FiniteChartCode} {x : PalmSample} {K P : ℝ} {m : MosaicMarks} {k : RawChartKey c}

/-- Possible places with G forgotten steps. -/
def Spot (c : FiniteChartCode) (k : RawChartKey c) (G : ℕ) : Finset ℕ :=
  (Finset.univ ×ˢ Finset.range (G+1)).image fun q : Finset (Fin c.key.schema.sweeps) × ℕ => ∑ i ∈ q.1, (keyWord c k i.val).length + q.2

theorem spot_card (G : ℕ) : (Spot c k G).card ≤ 2 ^ c.key.schema.sweeps * (G+1) := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  simp [Finset.card_product]

theorem spot_zero (G : ℕ) : 0 ∈ Spot c k G := Finset.mem_image.2 ⟨(∅, 0), by simp, by simp⟩

/-- A place which is not inside of a sweep. -/
theorem spot_of (G : Good c K P m x) {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} (ht : t ≤ stopStep c x P m a)
    (hfree : ∀ i : Fin c.key.schema.sweeps, (sR c i).address = a → (sw c x P m i).last ≤ t ∨ t ≤ (sw c x P m i).first) :
    t ∈ Spot c (rawChartKey c x P m) (totalSteps (chartCode c x P m) - keySteps c (rawChartKey c x P m)) := by
  have hd : ∀ i : Fin c.key.schema.sweeps, (keyWord c (rawChartKey c x P m) i.val).length = (sw c x P m i).last - (sw c x P m i).first := by
    intro i
    rw [P562.raw_key_word, List.length_map, ← (G.sweep_data i).2.2.1, actual_items, List.length_map]
  obtain ⟨J, g, h1, h2⟩ := spot_axis (fun i => (sR c i).address) (fun i => (sw c x P m i).first) (fun i => (sw c x P m i).last)
    (callers c).toFinset (seenSteps c x P m) (fun i j hij hA => by
      have hne : sI c i ≠ sI c j := fun h => hij (Fin.ext ((s_spec i).2.2.1.symm.trans (h ▸ (s_spec j).2.2.1)))
      exact sweeps_apart (p := sw c x P m i) (q := sw c x P m j) (by rw [sw_request]; exact (s_spec i).2.1)
        (by rw [sw_request]; exact (s_spec j).2.1) (G.adm.separate _ _ _ _ (s_spec i).1 (s_spec j).1 hne)
        (by rw [sw_request, sw_request]; exact hA))
    (fun i => by rw [G.seen_eq]; exact (G.sweep_data i).2.1) (fun i => List.mem_toFinset.2 (G.sweep_data i).2.2.2)
    (List.mem_toFinset.2 ha) (by rw [G.seen_eq]; exact ht) hfree
  rw [← totalSteps_eq] at h1
  refine Finset.mem_image.2 ⟨(J, g), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    have : keySteps c (rawChartKey c x P m) = ∑ i, ((sw c x P m i).last - (sw c x P m i).first) := Finset.sum_congr rfl fun i _ => hd i
    omega
  · rw [h2]; exact congrArg (· + g) (Finset.sum_congr rfl fun i _ => hd i)

abbrev GG' (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℕ :=
  totalSteps (chartCode c x P m) - keySteps c (rawChartKey c x P m)

theorem spot_child (G : Good c K P m x) {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    (childStep x b).getD 0 ∈ Spot c (rawChartKey c x P m) (GG' c x P m) := by
  cases h : childStep x b with
  | none => exact spot_zero _
  | some l =>
    have he : l ∈ entered c x b.dropLast := P1596.mem_entered.2 ⟨b, hb, ⟨h1, h2, rfl⟩, h⟩
    have ha := P1596.drop_mem hb h1 h2
    rw [Option.getD_some]
    refine spot_of G ha (P1596.entered_lt he).le fun i hi => ?_
    have := G.filled.2.2.2.2 _ ha l he _ (sw_mem i) (by rw [sw_request]; exact hi) (by rw [sw_request]; exact (s_spec i).2.1)
    change ¬ ((sw c x P m i).first ≤ l ∧ l < (sw c x P m i).last) at this
    omega

theorem spot_piece (G : Good c K P m x) {i r} (hi : (rq c)[i]? = some r) :
    (pc c x P m i r).first ∈ Spot c (rawChartKey c x P m) (GG' c x P m) ∧
    (pc c x P m i r).last ∈ Spot c (rawChartKey c x P m) (GG' c x P m) := by
  have hca := address_caller (pc_mem (x := x) (P := P) (m := m) hi)
  have hstop := last_le_stop (pc_mem (x := x) (P := P) (m := m) hi)
  rw [pc_request] at hca hstop
  by_cases hj : r.isJump = true
  · obtain ⟨e, -, -, h1, h2, -⟩ := G.jump_data hi hj
    have key : ∀ i' : Fin c.key.schema.sweeps, (sR c i').address = r.address →
        (sw c x P m i').last ≤ (pc c x P m i r).first ∨ (pc c x P m i r).first < (sw c x P m i').first := by
      intro i' ha
      by_contra hcon
      exact G.sweep_jump (a := r.address) (t := (pc c x P m i r).first) (i := i') ⟨ha, by omega, by omega⟩ ⟨i, r, hi, hj, rfl, rfl⟩
    exact ⟨spot_of G hca (by omega) fun i' ha => by have := key i' ha; omega,
      spot_of G hca h2 fun i' ha => by have := key i' ha; omega⟩
  · by_cases hs : r.isSweep = true
    · have h1 := (sweep_facts G.real.1 (pc_mem hi) (by rw [pc_request]; exact hs)).1
      have key : ∀ i' : Fin c.key.schema.sweeps, (sR c i').address = r.address → sI c i' = i ∨
          (sw c x P m i').last ≤ (pc c x P m i r).first ∨ (pc c x P m i r).last ≤ (sw c x P m i').first := by
        intro i' ha
        by_cases hne : sI c i' = i
        · exact .inl hne
        · exact .inr (sweeps_apart (p := sw c x P m i') (q := pc c x P m i r) (by rw [sw_request]; exact (s_spec i').2.1)
            (by rw [pc_request]; exact hs) (G.adm.separate _ _ _ _ (s_spec i').1 hi hne) (by rw [sw_request, pc_request]; exact ha))
      have same : ∀ i' : Fin c.key.schema.sweeps, sI c i' = i → sw c x P m i' = pc c x P m i r := by
        rintro i' rfl
        have := (s_spec i').1
        rw [hi] at this
        rw [sw, ← Option.some.inj this]
      constructor
      · refine spot_of G hca (by omega) fun i' ha => ?_
        rcases key i' ha with h | h
        · rw [same i' h]; exact .inr le_rfl
        · have := (G.sweep_data i').1; omega
      · refine spot_of G hca hstop fun i' ha => ?_
        rcases key i' ha with h | h
        · rw [same i' h]; exact .inl le_rfl
        · have := (G.sweep_data i').1; omega
    · cases r with
      | fresh => exact ⟨spot_zero _, spot_zero _⟩
      | central => exact ⟨spot_zero _, spot_zero _⟩
      | sweep => exact absurd rfl hs
      | bridge | face | chunk => exact absurd rfl hj
      | terminal a t =>
        have h1 : stopStep c x P m a = (pc c x P m i (.terminal a t)).first := G.filled.2.2.2.1 _ (pc_mem hi) a t (pc_request _ _)
        have h2 : (pc c x P m i (.terminal a t)).last = (pc c x P m i (.terminal a t)).first := rfl
        rw [h2, ← h1]
        have := spot_of G hca (t := stopStep c x P m a) le_rfl fun i' ha => .inl (by
          have := (G.sweep_data i').2.1; rw [ha] at this; exact this)
        exact ⟨this, this⟩

/-- Lists of fixed length with entries in Q. -/
def LF {α : Type*} (Q : Finset α) (n : ℕ) : Finset (List α) := (Fintype.piFinset fun _ : Fin n => Q).image List.ofFn

theorem mem_LF {α : Type*} {Q : Finset α} {n : ℕ} {l : List α} (h : l.length = n) (hl : ∀ z ∈ l, z ∈ Q) : l ∈ LF Q n := by
  subst h
  refine Finset.mem_image.2 ⟨fun i => l[i], Fintype.mem_piFinset.2 fun i => hl _ (List.getElem_mem i.isLt), by simp⟩

theorem LF_card {α : Type*} (Q : Finset α) (n : ℕ) : (LF Q n).card ≤ Q.card ^ n := Finset.card_image_le.trans (by simp)

def lenB (c : FiniteChartCode) : ℕ := ((callers c).map List.length).sum
def markB (c : FiniteChartCode) : ℕ := (c.key.marks.map Prod.snd).sum

/-- Possible skeletons. -/
def Skel (c : FiniteChartCode) (k : RawChartKey c) (G : ℕ) : Finset Skeleton :=
  LF ((Spot c k G ×ˢ Spot c k G) ×ˢ (Finset.range (lenB c + 1) ×ˢ Finset.range (markB c + 1))) (callers c).length ×ˢ
    LF (Spot c k G ×ˢ Spot c k G) (rq c).length

theorem skel_mem (G : Good c K P m x) : skel c P m x ∈ Skel c (rawChartKey c x P m) (GG' c x P m) := by
  refine Finset.mem_product.2 ⟨mem_LF (by simp [skel]) ?_, mem_LF (by simp [skel]) ?_⟩
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    refine Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, Finset.mem_product.2 ⟨?_, ?_⟩⟩
    · change seenSteps c x P m a ∈ _
      rw [G.seen_eq]
      exact spot_of G ha le_rfl fun i' h => .inl (h ▸ (G.sweep_data i').2.1)
    · simp only [skA]
      split_ifs with h
      · exact spot_zero _
      · exact spot_child G ha (fun h1 => h (.inl h1)) fun h1 => h (.inr h1)
    · simp only [skA, Finset.mem_range]
      have h1 : (poolBirth x a).length ≤ a.length := by
        rw [birth_take]; simp only [List.length_take]; exact min_le_right _ _
      have h2 : a.length ≤ lenB c := List.single_le_sum (by simp) _ (List.mem_map.2 ⟨a, ha, rfl⟩)
      omega
    · simp only [skA, Finset.mem_range]
      split_ifs with hr
      · cases hj : targetPoolIndex x a with
        | none => simp
        | some j =>
          have h2 : j + 1 ≤ markB c := List.single_le_sum (by simp) _ (List.mem_map.2 ⟨_, read_mark G.real hr hj, rfl⟩)
          simpa using h2
      · simp
  · intro z hz
    obtain ⟨⟨r, i⟩, hq, rfl⟩ := List.mem_map.1 hz
    have hi : (rq c)[i]? = some r := List.mk_mem_zipIdx_iff_getElem?.1 hq
    exact Finset.mem_product.2 (spot_piece G hi)

/-- **There are few skeletons.** -/
theorem skel_card (c : FiniteChartCode) : ∃ Q d : ℕ, ∀ (k : RawChartKey c) (G : ℕ), (Skel c k G).card ≤ Q * (G+1) ^ d := by
  refine ⟨((2 ^ c.key.schema.sweeps * 2 ^ c.key.schema.sweeps) * ((lenB c + 1) * (markB c + 1))) ^ (callers c).length *
    (2 ^ c.key.schema.sweeps * 2 ^ c.key.schema.sweeps) ^ (rq c).length, 2 * (callers c).length + 2 * (rq c).length, fun k G => ?_⟩
  have h := spot_card (c := c) (k := k) G
  set S := 2 ^ c.key.schema.sweeps
  have h1 : ((Spot c k G ×ˢ Spot c k G) ×ˢ (Finset.range (lenB c + 1) ×ˢ Finset.range (markB c + 1))).card ≤
      ((S * S) * ((lenB c + 1) * (markB c + 1))) * (G+1) ^ 2 := by
    simp only [Finset.card_product, Finset.card_range]
    calc _ ≤ (S * (G+1)) * (S * (G+1)) * ((lenB c + 1) * (markB c + 1)) := by gcongr
      _ = _ := by ring
  have h2 : (Spot c k G ×ˢ Spot c k G).card ≤ (S * S) * (G+1) ^ 2 := by
    simp only [Finset.card_product]
    calc _ ≤ (S * (G+1)) * (S * (G+1)) := by gcongr
      _ = _ := by ring
  unfold Skel
  rw [Finset.card_product]
  refine (Nat.mul_le_mul ((LF_card _ _).trans (Nat.pow_le_pow_left h1 _)) ((LF_card _ _).trans (Nat.pow_le_pow_left h2 _))).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow _ ((G+1)^2), pow_add, pow_mul, pow_mul]; ring

end CriticalFK.P1598
