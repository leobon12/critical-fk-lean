import CriticalFK.P142BigJumps

/-! A measurable enumeration, without repetition, of all jumps of the two
coordinates of a killed càdlàg path. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P142
open S07

lemma cadlag_side (v : CornerPath) (a : Side) : IsCadlag (sidePath v a) := by
  cases a
  · exact v.2.property.continuous_comp continuous_fst
  · exact v.2.property.continuous_comp continuous_snd

lemma measurable_side (a : Side) (t : ℝ≥0) : Measurable fun v : CornerPath => sidePath v a t := by
  have h : Measurable fun v : CornerPath => v.2.val t :=
    (measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd)
  cases a
  · exact h.fst
  · exact h.snd

/-- Times after `p` and before the lifetime with a jump larger than `1/(k+1)`. -/
def Bigs (v : CornerPath) (a : Side) (k : ℕ) (p : ℝ≥0) : Set ℝ≥0 :=
  {t | p < t ∧ (t : ℝ≥0∞) < v.1 ∧ Big (sidePath v a) (1 / ((k : ℝ) + 1)) t}

lemma sInf_mem_Bigs {v : CornerPath} {a : Side} {k : ℕ} {p : ℝ≥0} (h : (Bigs v a k p).Nonempty) :
    sInf (Bigs v a k p) ∈ Bigs v a k p := by
  obtain ⟨b, hb, hb'⟩ := right_small (cadlag_side v a) (ε := 1 / ((k : ℝ) + 1)) (by positivity)
    (sInf (Bigs v a k p))
  obtain ⟨s, hs, hsb⟩ := exists_lt_of_csInf_lt h hb
  rcases (csInf_le (OrderBot.bddBelow _) hs).eq_or_lt with h | h
  · exact h ▸ hs
  · exact absurd hs.2.2 (hb' s ⟨h, hsb⟩)

lemma measurableSet_Bigs (a : Side) (k : ℕ) (p c : ℝ≥0) :
    MeasurableSet {v : CornerPath | ∃ t ∈ Bigs v a k p, t < c} := by
  have : {v : CornerPath | ∃ t ∈ Bigs v a k p, t < c} = ⋃ j : ℕ, {_v | D j ≤ c} ∩
      ({v | (D j : ℝ≥0∞) ≤ v.1} ∩
        {v | ∃ t ∈ Ioo p (D j), Big (fun t => sidePath v a t) (1 / ((k : ℝ) + 1)) t}) := by
    ext v
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨t, ⟨h1, h2, h3⟩, h4⟩
      obtain ⟨q, hq, hq'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
      obtain ⟨j, hj, hj'⟩ := exists_D (lt_min h4 (ENNReal.coe_lt_coe.1 hq))
      exact ⟨j, (hj'.trans_le (min_le_left _ _)).le,
        (ENNReal.coe_le_coe.2 (hj'.trans_le (min_le_right _ _)).le).trans hq'.le, t, ⟨h1, hj⟩, h3⟩
    · rintro ⟨j, h1, h2, t, ⟨h3, h4⟩, h5⟩
      exact ⟨t, ⟨h3, (ENNReal.coe_lt_coe.2 h4).trans_le h2, h5⟩, h4.trans_le h1⟩
  rw [this]
  exact .iUnion fun j => (MeasurableSet.const _).inter
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_big (measurable_side a) (fun v => cadlag_side v a) (by positivity) _ _))

lemma measurableSet_Bigs_nonempty (a : Side) (k : ℕ) (p : ℝ≥0) :
    MeasurableSet {v : CornerPath | (Bigs v a k p).Nonempty} := by
  have : {v : CornerPath | (Bigs v a k p).Nonempty} =
      ⋃ n : ℕ, {v : CornerPath | ∃ t ∈ Bigs v a k p, t < (n : ℝ≥0)} := by
    ext v
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨n, hn⟩ := exists_nat_gt t
      exact ⟨n, t, ht, hn⟩
    · rintro ⟨_, t, ht, _⟩
      exact ⟨t, ht⟩
  rw [this]
  exact .iUnion fun n => measurableSet_Bigs a k p n

lemma measurable_sInf_Bigs (a : Side) (k : ℕ) (p : ℝ≥0) :
    Measurable fun v : CornerPath => sInf (Bigs v a k p) := by
  refine measurable_of_Iio fun c => ?_
  have : (fun v : CornerPath => sInf (Bigs v a k p)) ⁻¹' Iio c =
      {v | ∃ t ∈ Bigs v a k p, t < c} ∪ ({v | (Bigs v a k p).Nonempty}ᶜ ∩ {_v | 0 < c}) := by
    ext v
    simp only [mem_preimage, mem_Iio, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    by_cases h : (Bigs v a k p).Nonempty
    · simp only [h, not_true, false_and, or_false]
      exact ⟨fun hc => exists_lt_of_csInf_lt h hc,
        fun ⟨t, ht, htc⟩ => (csInf_le (OrderBot.bddBelow _) ht).trans_lt htc⟩
    · have h' := not_nonempty_iff_eq_empty.1 h
      simp [h']
  rw [this]
  exact (measurableSet_Bigs a k p c).union
    ((measurableSet_Bigs_nonempty a k p).compl.inter (MeasurableSet.const _))

/-- The first jump larger than `1/(k+1)` after `D i`. -/
def cand (v : CornerPath) (i : Side × ℕ × ℕ) : Option (ℝ≥0 × Side) :=
  if (Bigs v i.1 i.2.1 (D i.2.2)).Nonempty then some (sInf (Bigs v i.1 i.2.1 (D i.2.2)), i.1) else none

def code (o : Option (ℝ≥0 × Side)) : ℕ × (ℝ≥0 × Side) :=
  ((if o.isSome then 1 else 0 : ℕ), o.getD (0, .left))

lemma code_injective : Function.Injective code := by
  rintro (_ | x) (_ | y) h <;> simp_all [code]

lemma measurable_option_iff {Ω : Type*} [MeasurableSpace Ω] {g : Ω → Option (ℝ≥0 × Side)} :
    Measurable g ↔ Measurable fun ω => code (g ω) := measurable_comap_iff

lemma measurable_cand (i : Side × ℕ × ℕ) : Measurable fun v => cand v i := by
  rw [measurable_option_iff]
  have h : (fun v => code (cand v i)) = fun v => if (Bigs v i.1 i.2.1 (D i.2.2)).Nonempty then
      (1, (sInf (Bigs v i.1 i.2.1 (D i.2.2)), i.1)) else (0, (0, Side.left)) := by
    funext v; unfold cand; split_ifs <;> simp [code]
  rw [h]
  exact Measurable.ite (measurableSet_Bigs_nonempty _ _ _)
    (measurable_const.prodMk ((measurable_sInf_Bigs _ _ _).prodMk measurable_const)) measurable_const

lemma isJump_of_cand {v : CornerPath} {i : Side × ℕ × ℕ} {j : ℝ≥0 × Side} (h : cand v i = some j) :
    IsJump v j := by
  unfold cand at h
  split_ifs at h with hn
  obtain rfl := Option.some.inj h
  obtain ⟨h1, h2, h3⟩ := sInf_mem_Bigs hn
  refine ⟨zero_le.trans_lt h1, h2, fun h0 => ?_⟩
  have h4 : (0 : ℝ) < 1 / ((i.2.1 : ℝ) + 1) := by positivity
  have h5 : |sideJump v i.1 (sInf (Bigs v i.1 i.2.1 (D i.2.2)))| = 0 := by rw [h0, abs_zero]
  exact absurd h3 (not_lt.2 (h5.le.trans h4.le))

lemma exists_cand {v : CornerPath} {j : ℝ≥0 × Side} (h : IsJump v j) : ∃ i, cand v i = some j := by
  obtain ⟨t, a⟩ := j
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 h3)
  obtain ⟨b, hb, hb'⟩ := left_small (cadlag_side v a) (ε := 1 / ((k : ℝ) + 1)) (by positivity) h1
  obtain ⟨i, hi, hi'⟩ := exists_D hb
  have hm : t ∈ Bigs v a k (D i) := ⟨hi', h2, hk⟩
  have he : sInf (Bigs v a k (D i)) = t := by
    refine le_antisymm (csInf_le (OrderBot.bddBelow _) hm) (not_lt.1 fun hlt => ?_)
    have hs := sInf_mem_Bigs ⟨t, hm⟩
    exact hb' _ ⟨hi.trans hs.1, hlt⟩ hs.2.2
  exact ⟨(a, k, i), by simp only [cand, show (Bigs v a k (D i)).Nonempty from ⟨t, hm⟩, ite_true, he]⟩

lemma measurableSet_cand_eq (i j : Side × ℕ × ℕ) : MeasurableSet {v | cand v i = cand v j} := by
  have h : {v | cand v i = cand v j} = {v | (code (cand v i)).1 = (code (cand v j)).1} ∩
      ({v | (code (cand v i)).2.1 = (code (cand v j)).2.1} ∩
        {v | (code (cand v i)).2.2 = (code (cand v j)).2.2}) := by
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff, ← Prod.ext_iff]
    exact code_injective.eq_iff.symm
  rw [h]
  have m := fun i => measurable_option_iff.1 (measurable_cand i)
  refine (measurableSet_eq_fun (m i).fst (m j).fst).inter
    ((measurableSet_eq_fun (m i).snd.fst (m j).snd.fst).inter ?_)
  have hs : {v | (code (cand v i)).2.2 = (code (cand v j)).2.2} =
      ⋃ a : Side, {v | (code (cand v i)).2.2 = a} ∩ {v | (code (cand v j)).2.2 = a} := by
    ext v; simp [eq_comm]
  have : Countable Side := Function.Injective.countable (f := fun a : Side => decide (a = .left))
    (by rintro (_ | _) (_ | _) h <;> simp_all)
  rw [hs]
  exact .iUnion fun a => ((m i).snd.snd (measurableSet_singleton a)).inter
    ((m j).snd.snd (measurableSet_singleton a))

theorem exists_enumeration : ∃ e, IsJumpEnumeration e := by
  have : Countable Side := Function.Injective.countable (f := fun a : Side => decide (a = .left))
    (by rintro (_ | _) (_ | _) h <;> simp_all)
  have : Nonempty (Side × ℕ × ℕ) := ⟨(.left, 0, 0)⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (Side × ℕ × ℕ)
  have old : ∀ v n j, (if ∃ m < n, cand v (g m) = cand v (g n) then none else cand v (g n)) = some j →
      cand v (g n) = some j ∧ ∀ m < n, cand v (g m) ≠ some j := by
    intro v n j h
    split_ifs at h with hc
    exact ⟨h, fun m hm he => hc ⟨m, hm, he.trans h.symm⟩⟩
  refine ⟨fun v n => if ∃ m < n, cand v (g m) = cand v (g n) then none else cand v (g n), ?_, fun v => ⟨fun j => ⟨fun h => ?_, ?_⟩, ?_⟩⟩
  · refine Measurable.of_eval fun n => Measurable.ite ?_ measurable_const (measurable_cand _)
    have : {v | ∃ m < n, cand v (g m) = cand v (g n)} =
        ⋃ m, ⋃ _ : m < n, {v | cand v (g m) = cand v (g n)} := by ext v; simp
    rw [this]
    exact .iUnion fun m => .iUnion fun _ => measurableSet_cand_eq _ _
  · obtain ⟨i, hi⟩ := exists_cand h
    have hn : ∃ n, cand v (g n) = some j := by obtain ⟨n, rfl⟩ := hg i; exact ⟨n, hi⟩
    refine ⟨Nat.find hn, ?_⟩
    have hno : ¬ ∃ m < Nat.find hn, cand v (g m) = cand v (g (Nat.find hn)) := by
      rintro ⟨m, hm, he⟩
      exact Nat.find_min hn hm (he.trans (Nat.find_spec hn))
    simp only [hno, ite_false]
    exact Nat.find_spec hn
  · rintro ⟨n, h⟩
    exact isJump_of_cand (old v n j h).1
  · intro n m j hn hm
    have h1 := old v n j hn
    have h2 := old v m j hm
    rcases lt_trichotomy n m with h | h | h
    · exact absurd h1.1 (h2.2 n h)
    · exact h
    · exact absurd h2.1 (h1.2 m h)

theorem isJumpEnumeration : IsJumpEnumeration jumpEnumeration := by
  unfold jumpEnumeration
  rw [dite_eq_left exists_enumeration]
  exact exists_enumeration.choose_spec

end CriticalFK.P142
