import CriticalFK.S42Defs
import MoT.S09B2AA
import MoT.S13T2A
import MoT.S06P1BLater

/-! # P456. Canonical numbering of a countable collection by decreasing size

`can τ z` numbers the entries of `z : ℕ → Option Y` by decreasing `τ`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456

variable {Y Y' : Type} {τ : Y → ℝ}

/-- Number of entries which are larger than `t`. -/
def cnt (τ : Y → ℝ) (z : ℕ → Option Y) (t : ℝ) : ℝ≥0∞ := ∑' m, (z m).elim 0 fun y => if t < τ y then 1 else 0

/-- Entry `n` has rank `k`. -/
def rk (τ : Y → ℝ) (z : ℕ → Option Y) (k n : ℕ) : Prop := (z n).elim False fun y => cnt τ z (τ y) = k

def sel (τ : Y → ℝ) (z : ℕ → Option Y) (k : ℕ) : Option ℕ := if h : ∃ n, rk τ z k n then some (Nat.find h) else none

def can (τ : Y → ℝ) (z : ℕ → Option Y) (k : ℕ) : Option Y := (sel τ z k).bind z

/-- Different entries have different sizes, all sizes are positive, only finitely many are above a positive level. -/
structure Ok (τ : Y → ℝ) (z : ℕ → Option Y) : Prop where
  inj : ∀ m n y y', z m = some y → z n = some y' → τ y = τ y' → m = n
  pos : ∀ n y, z n = some y → 0 < τ y
  fin : ∀ δ > 0, {n | ∃ y, z n = some y ∧ δ < τ y}.Finite

lemma rk_iff {z : ℕ → Option Y} {k n : ℕ} : rk τ z k n ↔ ∃ y, z n = some y ∧ cnt τ z (τ y) = k := by
  unfold rk; cases z n <;> simp

lemma cnt_eq (z : ℕ → Option Y) (t : ℝ) : cnt τ z t = {n | ∃ y, z n = some y ∧ t < τ y}.encard := by
  have h : ∀ m, ((z m).elim 0 fun y => if t < τ y then (1 : ℝ≥0∞) else 0) =
      {n | ∃ y, z n = some y ∧ t < τ y}.indicator 1 m := by
    intro m
    by_cases hm : ∃ y, z m = some y ∧ t < τ y
    · obtain ⟨y, h1, h2⟩ := hm
      rw [indicator_of_mem (show m ∈ {n | ∃ y, z n = some y ∧ t < τ y} from ⟨y, h1, h2⟩), h1]
      simp [h2]
    · rw [indicator_of_notMem (show m ∉ {n | ∃ y, z n = some y ∧ t < τ y} from hm)]
      cases hz : z m with
      | none => rfl
      | some y => exact ite_eq_right fun h => hm ⟨y, hz, h⟩
  unfold cnt
  simp only [h]
  rw [← tsum_subtype]
  simp only [Pi.one_apply]
  rw [ENNReal.tsum_set_one]

lemma cnt_strict {z : ℕ → Option Y} (_ : Ok τ z) {n : ℕ} {y : Y} (h : z n = some y) {t : ℝ} (_ : 0 < t) (ht : t < τ y) :
    cnt τ z (τ y) + 1 ≤ cnt τ z t := by
  rw [cnt_eq, cnt_eq]
  have h1 : insert n {n | ∃ y', z n = some y' ∧ τ y < τ y'} ⊆ {n | ∃ y, z n = some y ∧ t < τ y} := by
    rintro m (rfl | ⟨y', h1, h2⟩)
    · exact ⟨y, h, ht⟩
    · exact ⟨y', h1, ht.trans h2⟩
  have h2 : n ∉ {n | ∃ y', z n = some y' ∧ τ y < τ y'} := by
    rintro ⟨y', h1, h2⟩
    rw [h] at h1; cases h1; exact lt_irrefl _ h2
  have h3 := encard_le_encard h1
  rw [encard_insert_of_notMem h2] at h3
  exact_mod_cast h3

lemma cnt_ne_top {z : ℕ → Option Y} (hz : Ok τ z) {t : ℝ} (ht : 0 < t) : ∃ k : ℕ, cnt τ z t = k := by
  rw [cnt_eq]
  have h := (hz.fin t ht)
  exact ⟨h.toFinset.card, by rw [h.encard_eq_coe_toFinset_card]; rfl⟩

lemma rk_unique {z : ℕ → Option Y} (hz : Ok τ z) {k m n : ℕ} (hm : rk τ z k m) (hn : rk τ z k n) : m = n := by
  obtain ⟨y, h1, h2⟩ := rk_iff.1 hm
  obtain ⟨y', h3, h4⟩ := rk_iff.1 hn
  have hlt : ∀ {a b : ℕ} {u v : Y}, z a = some u → z b = some v → cnt τ z (τ u) = k → cnt τ z (τ v) = k → ¬ τ u < τ v := by
    intro a b u v ha hb h1 h2 h
    have := cnt_strict hz hb (hz.pos a u ha) h
    rw [h1, h2] at this
    exact absurd this (not_le.2 (by exact_mod_cast Nat.lt_succ_self k))
  exact hz.inj m n y y' h1 h3 (le_antisymm (not_lt.1 (hlt h3 h1 h4 h2)) (not_lt.1 (hlt h1 h3 h2 h4)))

lemma sel_some {z : ℕ → Option Y} {k n : ℕ} (h : sel τ z k = some n) : rk τ z k n := by
  unfold sel at h
  split_ifs at h with h1
  cases h; exact Nat.find_spec h1

lemma sel_of_rk {z : ℕ → Option Y} (hz : Ok τ z) {k n : ℕ} (h : rk τ z k n) : sel τ z k = some n := by
  unfold sel
  rw [dite_eq_left ⟨n, h⟩]
  exact congrArg some (rk_unique hz (Nat.find_spec ⟨n, h⟩) h)

/-- The entries of `can τ z`. -/
lemma can_eq_some {z : ℕ → Option Y} (hz : Ok τ z) {k : ℕ} {y : Y} :
    can τ z k = some y ↔ ∃ n, z n = some y ∧ cnt τ z (τ y) = k := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y', h3, h4⟩ := rk_iff.1 (sel_some h1)
    rw [h2] at h3; cases h3
    exact ⟨n, h2, h4⟩
  · rintro ⟨n, h1, h2⟩
    unfold can
    rw [sel_of_rk hz (rk_iff.2 ⟨y, h1, h2⟩)]; exact h1

/-- **`can` depends only on the set of entries.** -/
lemma can_congr {z z' : ℕ → Option Y} (hz : Ok τ z) (hz' : Ok τ z') (h : ∀ y, (∃ n, z n = some y) ↔ ∃ n, z' n = some y) :
    can τ z = can τ z' := by
  have hc : ∀ t, 0 < t → cnt τ z t = cnt τ z' t := by
    intro t _
    have key : ∀ {z z' : ℕ → Option Y}, Ok τ z → (∀ y, (∃ n, z n = some y) → ∃ n, z' n = some y) →
        {n | ∃ y, z n = some y ∧ t < τ y}.encard ≤ {n | ∃ y, z' n = some y ∧ t < τ y}.encard := by
      intro z z' hz h
      have h1 : ∀ n : {n | ∃ y, z n = some y ∧ t < τ y}, ∃ m, ∃ y, z n = some y ∧ z' m = some y ∧ t < τ y := by
        rintro ⟨n, y, h1, h2⟩
        obtain ⟨m, hm⟩ := h y ⟨n, h1⟩
        exact ⟨m, y, h1, hm, h2⟩
      choose f g h2 h3 h4 using h1
      refine Function.Embedding.encard_le ⟨fun n => ⟨f n, g n, h3 n, h4 n⟩, fun a b hab => ?_⟩
      have : f a = f b := congrArg Subtype.val hab
      have h5 : g a = g b := by
        have := (h3 a).symm.trans ((congrArg z' this).trans (h3 b)); exact Option.some.inj this
      exact Subtype.ext (hz.inj _ _ _ _ (h2 a) (h2 b) (by rw [h5]))
    rw [cnt_eq, cnt_eq]
    exact congrArg _ (le_antisymm (key hz fun y => (h y).1) (key hz' fun y => (h y).2))
  funext k
  refine Option.ext fun y => ?_
  rw [can_eq_some hz, can_eq_some hz']
  constructor
  · rintro ⟨n, h1, h2⟩
    obtain ⟨m, hm⟩ := (h y).1 ⟨n, h1⟩
    exact ⟨m, hm, by rw [← hc _ (hz.pos n y h1)]; exact h2⟩
  · rintro ⟨n, h1, h2⟩
    obtain ⟨m, hm⟩ := (h y).2 ⟨n, h1⟩
    exact ⟨m, hm, by rw [hc _ (hz'.pos n y h1)]; exact h2⟩

lemma exists_can {z : ℕ → Option Y} (hz : Ok τ z) {y : Y} : (∃ n, z n = some y) ↔ ∃ k, can τ z k = some y := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨k, hk⟩ := cnt_ne_top hz (hz.pos n y h)
    exact ⟨k, (can_eq_some hz).2 ⟨n, h, hk⟩⟩
  · rintro ⟨k, h⟩
    obtain ⟨n, h1, _⟩ := (can_eq_some hz).1 h
    exact ⟨n, h1⟩

lemma can_inj {z : ℕ → Option Y} (hz : Ok τ z) {j k : ℕ} {y y' : Y} (hj : can τ z j = some y) (hk : can τ z k = some y')
    (h : τ y = τ y') : j = k := by
  obtain ⟨_, _, h2⟩ := (can_eq_some hz).1 hj
  obtain ⟨_, _, h4⟩ := (can_eq_some hz).1 hk
  rw [h, h4] at h2
  exact_mod_cast h2.symm

/-- Sums over the entries. -/
lemma tsum_can {z : ℕ → Option Y} (hz : Ok τ z) (f : Y → ℝ≥0∞) :
    ∑' k, (can τ z k).elim 0 f = ∑' n, (z n).elim 0 f := by
  have h1 : ∀ k, (can τ z k).elim 0 f = ∑' n, if rk τ z k n then (z n).elim 0 f else 0 := by
    intro k
    by_cases h : ∃ n, rk τ z k n
    · obtain ⟨n, hn⟩ := h
      rw [tsum_eq_single n fun m hm => ite_eq_right fun h => hm (rk_unique hz h hn), ite_eq_left hn, can, sel_of_rk hz hn]; rfl
    · have : sel τ z k = none := by unfold sel; rw [dite_eq_right h]
      rw [can, this]
      push Not at h
      simp [h]
  simp only [h1]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun n => ?_
  cases hn : z n with
  | none => simp
  | some y =>
    obtain ⟨k, hk⟩ := cnt_ne_top hz (hz.pos n y hn)
    rw [tsum_eq_single k, ite_eq_left (rk_iff.2 ⟨y, hn, hk⟩)]
    intro j hj
    refine ite_eq_right fun h => hj ?_
    obtain ⟨y', h1, h2⟩ := rk_iff.1 h
    rw [hn] at h1; cases h1
    rw [hk] at h2; exact_mod_cast h2.symm

/-- `can τ z` is decreasing without gaps. -/
lemma can_lt {z : ℕ → Option Y} (hz : Ok τ z) {j k : ℕ} (hjk : j < k) {y : Y} (h : can τ z k = some y) :
    ∃ y', can τ z j = some y' ∧ τ y < τ y' := by
  obtain ⟨n, h1, h2⟩ := (can_eq_some hz).1 h
  have h0 := hz.pos n y h1
  -- the entries above `y` have the ranks `0, …, k-1`
  set A := {n | ∃ y', z n = some y' ∧ τ y < τ y'} with hA
  have hfin : A.Finite := hz.fin _ h0
  have hcard : hfin.toFinset.card = k := by
    rw [cnt_eq, ← hA, hfin.encard_eq_coe_toFinset_card] at h2
    exact_mod_cast h2
  have hrk : ∀ n : A, ∃ i : ℕ, i < k ∧ rk τ z i n := by
    rintro ⟨n', y', h3, h4⟩
    obtain ⟨i, hi⟩ := cnt_ne_top hz (hz.pos n' y' h3)
    refine ⟨i, ?_, rk_iff.2 ⟨y', h3, hi⟩⟩
    have := cnt_strict hz h3 h0 h4
    rw [hi, h2] at this
    exact_mod_cast this
  choose f hf hf' using hrk
  have hinj : Function.Injective f := fun a b hab => Subtype.ext (rk_unique hz (hf' a) (by rw [hab]; exact hf' b))
  have : Fintype A := hfin.fintype
  have hsurj : j ∈ Finset.univ.image f := by
    have hsub : Finset.univ.image f ⊆ Finset.range k := by
      intro i hi
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_range.2 (hf a)
    have hc : (Finset.univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← hcard, ← Set.toFinset_card, Set.Finite.toFinset_eq_toFinset]
    rw [Finset.eq_of_subset_of_card_le hsub (by rw [hc, Finset.card_range])]
    exact Finset.mem_range.2 hjk
  obtain ⟨⟨n', y', h3, h4⟩, _, ha⟩ := Finset.mem_image.1 hsurj
  have h5 := hf' ⟨n', y', h3, h4⟩
  rw [ha] at h5
  obtain ⟨y'', h6, h7⟩ := rk_iff.1 h5
  have h8 : z n' = some y'' := h6
  rw [h3] at h8; cases h8
  exact ⟨y', (can_eq_some hz).2 ⟨n', h3, h7⟩, h4⟩

/-- A sequence which is already canonical is not changed. -/
lemma can_self {z : ℕ → Option Y} (hz : Ok τ z) (hd : ∀ j k y, j < k → z k = some y → ∃ y', z j = some y' ∧ τ y < τ y') :
    can τ z = z := by
  funext k
  refine Option.ext fun y => ?_
  rw [can_eq_some hz]
  have key : ∀ n y, z n = some y → cnt τ z (τ y) = n := by
    intro n y hn
    rw [cnt_eq]
    have : {m | ∃ y', z m = some y' ∧ τ y < τ y'} = Iio n := by
      ext m
      constructor
      · rintro ⟨y', h1, h2⟩
        by_contra hc
        rcases eq_or_lt_of_le (not_lt.1 (show ¬ m < n from hc)) with e | e
        · subst e; rw [hn] at h1; cases h1; exact lt_irrefl _ h2
        · obtain ⟨y'', h3, h4⟩ := hd n m y' e h1
          rw [hn] at h3; cases h3; exact lt_asymm h2 h4
      · intro hm; exact hd m n y hm hn
    rw [this, encard_eq_coe_toFinset_card]; simp
  constructor
  · rintro ⟨n, h1, h2⟩
    rw [key n y h1] at h2
    have : n = k := by exact_mod_cast h2
    rw [← this]; exact h1
  · intro h; exact ⟨k, h, key k y h⟩

/-! ## Change of the marks -/

lemma cnt_map (τ' : Y' → ℝ) (f : Y → Y') (hf : ∀ y, τ' (f y) = τ y) (z : ℕ → Option Y) (t : ℝ) :
    cnt τ' (fun n => (z n).map f) t = cnt τ z t := by
  unfold cnt
  refine tsum_congr fun m => ?_
  dsimp only
  cases h : z m <;> simp [hf]

/-- The numbering only sees the sizes. -/
lemma sel_congr (τ' : Y' → ℝ) {z : ℕ → Option Y} {z' : ℕ → Option Y'} (h : ∀ n, (z n).map τ = (z' n).map τ') :
    sel τ z = sel τ' z' := by
  have hc : ∀ t, cnt τ z t = cnt τ' z' t := by
    intro t
    unfold cnt
    refine tsum_congr fun m => ?_
    have := h m
    cases h1 : z m <;> cases h2 : z' m <;> simp [h1, h2] at this ⊢
    rw [this]
  have hr : ∀ k n, rk τ z k n ↔ rk τ' z' k n := by
    intro k n
    unfold rk
    have := h n
    cases h1 : z n <;> cases h2 : z' n <;> simp [h1, h2] at this ⊢
    rw [this, hc]
  funext k
  have : rk τ z k = rk τ' z' k := funext fun n => propext (hr k n)
  unfold sel
  rw [this]

lemma can_map (τ' : Y' → ℝ) (f : Y → Y') (hf : ∀ y, τ' (f y) = τ y) (z : ℕ → Option Y) (k : ℕ) :
    can τ' (fun n => (z n).map f) k = (can τ z k).map f := by
  unfold can
  have : sel τ' (fun n => (z n).map f) = sel τ z := (sel_congr τ' fun n => by cases z n <;> simp [hf]).symm
  rw [this]
  cases sel τ z k <;> simp

/-! ## Measurability -/

section Meas
variable [MeasurableSpace Y]

lemma measurable_elim {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] {o : X → Option Y} (ho : Measurable o) {c : X → Z}
    (hc : Measurable c) {f : X → Y → Z} (hf : Measurable (Function.uncurry f)) : Measurable fun x => (o x).elim (c x) (f x) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · exact measurable_of_empty _
  · have h1 : Measurable fun x => (o x).map fun y => (x, y) := MoT.S09B2A.measurable_pairing ho measurable_id
    have h2 : Measurable fun q : Option (X × Y) => q.elim (c x0) (Function.uncurry f) := MoT.S13T2.measurable_opt hf
    have h3 : MeasurableSet {x | o x = none} := ho MoT.S06P1B.measurableSet_none
    have e : (fun x => (o x).elim (c x) (f x)) =
        fun x => if o x = none then c x else ((o x).map fun y => (x, y)).elim (c x0) (Function.uncurry f) := by
      funext x
      cases h : o x <;> simp
    rw [e]
    exact Measurable.ite h3 hc (h2.comp h1)

lemma measurable_bind {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] {o : X → Option Y} (ho : Measurable o)
    {f : X → Y → Option Z} (hf : Measurable (Function.uncurry f)) : Measurable fun x => (o x).bind (f x) := by
  have e : (fun x => (o x).bind (f x)) = fun x => (o x).elim none (f x) := by
    funext x
    cases o x <;> rfl
  rw [e]
  exact measurable_elim ho measurable_const hf

lemma measurable_cnt {X : Type} [MeasurableSpace X] (hτ : Measurable τ) {z : X → ℕ → Option Y} (hz : Measurable z) {t : X → ℝ}
    (ht : Measurable t) : Measurable fun x => cnt τ (z x) (t x) := by
  unfold cnt
  refine Measurable.tsum fun m => measurable_elim ((measurable_pi_apply m).comp hz) measurable_const ?_
  exact Measurable.ite (measurableSet_lt (ht.comp measurable_fst) (hτ.comp measurable_snd)) measurable_const measurable_const

lemma measurableSet_rk (hτ : Measurable τ) (k n : ℕ) : MeasurableSet {z : ℕ → Option Y | rk τ z k n} := by
  have h : Measurable fun z : ℕ → Option Y => (z n).elim (⊤ : ℝ≥0∞) fun y => cnt τ z (τ y) :=
    measurable_elim (measurable_pi_apply n) measurable_const (measurable_cnt hτ measurable_fst (hτ.comp measurable_snd))
  have e : {z : ℕ → Option Y | rk τ z k n} = (fun z : ℕ → Option Y => (z n).elim (⊤ : ℝ≥0∞) fun y => cnt τ z (τ y)) ⁻¹' {(k : ℝ≥0∞)} := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, rk]
    cases z n <;> simp
  rw [e]; exact h (measurableSet_singleton _)

omit [MeasurableSpace Y] in
lemma sel_eq_iff {z : ℕ → Option Y} {k n : ℕ} : sel τ z k = some n ↔ rk τ z k n ∧ ∀ m < n, ¬ rk τ z k m := by
  constructor
  · intro h
    refine ⟨sel_some h, fun m hm => ?_⟩
    unfold sel at h
    split_ifs at h with h1
    cases h; exact Nat.find_min h1 hm
  · rintro ⟨h1, h2⟩
    unfold sel
    rw [dite_eq_left ⟨n, h1⟩]
    exact congrArg some ((Nat.find_eq_iff ⟨n, h1⟩).2 ⟨h1, h2⟩)

lemma measurableSet_sel (hτ : Measurable τ) (k n : ℕ) : MeasurableSet {z : ℕ → Option Y | sel τ z k = some n} := by
  simp only [sel_eq_iff, ofPred_and, ofPred_forall]
  exact (measurableSet_rk hτ k n).inter (.iInter fun m => .iInter fun _ => (measurableSet_rk hτ k m).compl)

theorem measurable_can (hτ : Measurable τ) : Measurable (can τ : (ℕ → Option Y) → ℕ → Option Y) := by
  refine measurable_pi_iff.2 fun k => measurable_generateFrom ?_
  have hs : ∀ A : Set Y, MeasurableSet A → MeasurableSet ((fun z : ℕ → Option Y => can τ z k) ⁻¹' (some '' A)) := by
    intro A hA
    have e : (fun z : ℕ → Option Y => can τ z k) ⁻¹' (some '' A) = ⋃ n, {z | sel τ z k = some n} ∩ (fun z => z n) ⁻¹' (some '' A) := by
      ext z
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, can, mem_image]
      constructor
      · rintro ⟨y, hy, h⟩
        obtain ⟨n, h1, h2⟩ := Option.bind_eq_some_iff.1 h.symm
        exact ⟨n, h1, y, hy, h2.symm⟩
      · rintro ⟨n, h1, y, hy, h2⟩
        exact ⟨y, hy, by rw [h1]; exact h2⟩
    rw [e]
    exact .iUnion fun n => (measurableSet_sel hτ k n).inter (measurable_pi_apply n (MoT.S06P1B.measurableSet_some hA))
  rintro B (rfl | ⟨A, hA, rfl⟩)
  · have e : (fun z : ℕ → Option Y => can τ z k) ⁻¹' {none} = ((fun z : ℕ → Option Y => can τ z k) ⁻¹' (some '' univ))ᶜ := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_image, mem_univ, true_and]
      cases can τ z k <;> simp
    rw [e]; exact (hs univ .univ).compl
  · exact hs A hA

end Meas

end CriticalFK.P456
