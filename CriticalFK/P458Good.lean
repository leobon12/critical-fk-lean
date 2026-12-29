import CriticalFK.P458Sort

/-! P458, part 2: good chains (finite lengths, different labels, different trunk lengths). The sorted list of a good chain is the same
ordered chain and is numbered canonically. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P458
open S42

/-- What holds almost surely for the chains. -/
structure Good (r : LChain) : Prop where
  trunk : trunk r < ⊤
  outer : outer r < ⊤
  pos : ∀ n p, r n = some p → 0 < p.2.1 ∧ 0 < p.2.2
  lab : ∀ n m p q, r n = some p → r m = some q → p.1 = q.1 → n = m
  ne : ∀ n m p q, r n = some p → r m = some q → p.2.2 = q.2.2 → n = m

/-! ## The goodness is measurable and seen by the ordered chain -/

theorem Good.same {r s : LChain} (h : SameChain r s) (H : Good r) : Good s := by
  obtain ⟨e, he⟩ := same_iff.1 h.symm
  have key : ∀ n p, s n = some p → ∃ (hn : (s n).isSome) (q : ℝ × (ℝ × ℝ)), r (e ⟨n, hn⟩) = some q ∧ q.2 = p.2 := fun n p hp => by
    have hn : (s n).isSome := by rw [hp]; rfl
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (e ⟨n, hn⟩).2
    exact ⟨hn, q, hq, he.obj ⟨n, hn⟩ p q hp hq⟩
  refine ⟨by rw [he.trunk]; exact H.trunk, by rw [he.outer]; exact H.outer, fun n p hp => ?_, fun n m p q hp hq hpq => ?_, fun n m p q hp hq hpq => ?_⟩
  · obtain ⟨hn, q, hq, h2⟩ := key n p hp
    rw [← h2]; exact H.pos _ _ hq
  · obtain ⟨hn, p', hp', h2⟩ := key n p hp
    obtain ⟨hm, q', hq', h3⟩ := key m q hq
    have a1 := he.ord ⟨n, hn⟩ ⟨m, hm⟩
    have a2 := he.ord ⟨m, hm⟩ ⟨n, hn⟩
    rw [lab_some hp', lab_some hq'] at a1 a2
    simp only [lab_some hp, lab_some hq, hpq, lt_irrefl, false_iff, not_lt] at a1 a2
    have := H.lab _ _ _ _ hp' hq' (le_antisymm a2 a1)
    exact congrArg Subtype.val (e.injective (Subtype.ext this))
  · obtain ⟨hn, p', hp', h2⟩ := key n p hp
    obtain ⟨hm, q', hq', h3⟩ := key m q hq
    have := H.ne _ _ _ _ hp' hq' (by rw [h2, h3, hpq])
    exact congrArg Subtype.val (e.injective (Subtype.ext this))

/-- A condition on one entry. -/
theorem meas_entry (n : ℕ) {A : Set (ℝ × (ℝ × ℝ))} (hA : MeasurableSet A) : MeasurableSet {r : LChain | ∀ p, r n = some p → p ∈ A} := by
  have h : Measurable fun r : LChain => (r n).elim True fun p => p ∈ A :=
    (S04J0.measurable_elim True (measurableSet_setOfPred.1 hA)).comp (measurable_pi_apply n)
  convert measurableSet_setOfPred.2 h using 1
  ext r
  show (∀ p, r n = some p → p ∈ A) ↔ (r n).elim True fun p => p ∈ A
  cases hr : r n with
  | none => simp
  | some x => exact ⟨fun h => h x rfl, fun h p hp => Option.some.inj hp ▸ h⟩

theorem meas_entry₂ (n m : ℕ) {A : Set ((ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)))} (hA : MeasurableSet A) :
    MeasurableSet {r : LChain | ∀ p q, r n = some p → r m = some q → (p, q) ∈ A} := by
  have h1 : Measurable fun q : Option (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)) => q.1.elim True fun x => (q.2, x) ∈ A :=
    meas_elim₂ (X := ℝ × (ℝ × ℝ)) (Y := ℝ × (ℝ × ℝ)) True (f := fun q => (q.2, q.1) ∈ A)
      ((measurableSet_setOfPred.1 hA).comp measurable_swap)
  have h2 : Measurable fun q : Option (ℝ × (ℝ × ℝ)) × Option (ℝ × (ℝ × ℝ)) => q.1.elim True fun x => q.2.elim True fun y => (x, y) ∈ A :=
    meas_elim₂ (X := ℝ × (ℝ × ℝ)) (Y := Option (ℝ × (ℝ × ℝ))) True (f := fun q => q.2.elim True fun y => (q.1, y) ∈ A) (h1.comp measurable_swap)
  have h3 : Measurable fun r : LChain => (r n, r m) := (measurable_pi_apply n).prodMk (measurable_pi_apply m)
  convert measurableSet_setOfPred.2 (h2.comp h3) using 1
  ext r
  show (∀ p q, r n = some p → r m = some q → (p, q) ∈ A) ↔ (r n).elim True fun x => (r m).elim True fun y => (x, y) ∈ A
  cases hr : r n with
  | none => simp
  | some x =>
    cases hr' : r m with
    | none => simp
    | some y => exact ⟨fun h => h x y rfl rfl, fun h p q hp hq => Option.some.inj hp ▸ Option.some.inj hq ▸ h⟩

theorem meas_good : MeasurableSet {r : LChain | Good r} := by
  have e : {r : LChain | Good r} = {r | trunk r < ⊤} ∩ {r | outer r < ⊤} ∩ (⋂ n, {r | ∀ p, r n = some p → p ∈ {p : ℝ × (ℝ × ℝ) | 0 < p.2.1 ∧ 0 < p.2.2}}) ∩
      (⋂ n, ⋂ m, {r | ∀ p q, r n = some p → r m = some q → (p, q) ∈ {x : (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)) | x.1.1 = x.2.1 → n = m}}) ∩
      (⋂ n, ⋂ m, {r | ∀ p q, r n = some p → r m = some q → (p, q) ∈ {x : (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)) | x.1.2.2 = x.2.2.2 → n = m}}) := by
    ext r
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨⟨⟨h.trunk, h.outer⟩, h.pos⟩, h.lab⟩, h.ne⟩, fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
  have imp : ∀ (n m : ℕ) (f g : (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)) → ℝ), Measurable f → Measurable g → MeasurableSet {x | f x = g x → n = m} :=
    fun n m f g hf hg => by
      by_cases h : n = m
      · simp [h]
      · convert (measurableSet_eq_fun hf hg).compl using 1
        ext x; simp [h]
  rw [e]
  refine ((((measurableSet_lt meas_trunk measurable_const).inter (measurableSet_lt meas_outer measurable_const)).inter
    (MeasurableSet.iInter fun n => meas_entry n ?_)).inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => meas_entry₂ n m ?_)).inter
    (MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => meas_entry₂ n m ?_)
  · exact MeasurableSet.inter (s₁ := {p : ℝ × (ℝ × ℝ) | 0 < p.2.1}) (s₂ := {p : ℝ × (ℝ × ℝ) | 0 < p.2.2})
      (measurableSet_lt measurable_const (by fun_prop)) (measurableSet_lt measurable_const (by fun_prop))
  · exact imp n m _ _ (by fun_prop) (by fun_prop)
  · exact imp n m _ _ (by fun_prop) (by fun_prop)

/-! ## The sorted list of a good chain -/

section Rank
variable {r : LChain} (H : Good r)
include H

theorem Good.fin {n : ℕ} {p : ℝ × (ℝ × ℝ)} (hp : r n = some p) : {j | Bigger (r n) (r j)}.Finite := by
  have h0 := (H.pos n p hp).2
  have h1 : ∑' j, (r j).elim 0 (fun p => ENNReal.ofReal p.2.2) ≠ ⊤ := H.trunk.ne
  refine (ENNReal.finite_const_le_of_tsum_ne_top h1 (ε := ENNReal.ofReal p.2.2) (by simpa using h0)).subset fun j hj => ?_
  change Bigger (r n) (r j) at hj
  change ENNReal.ofReal p.2.2 ≤ (r j).elim 0 fun p => ENNReal.ofReal p.2.2
  cases hq : r j with
  | none => simp [Bigger, hp, hq] at hj
  | some q =>
    simp only [Bigger, hp, hq, Option.elim_some] at hj ⊢
    exact ENNReal.ofReal_le_ofReal hj.le

/-- The rank as a number. -/
theorem Good.rk {n : ℕ} {p : ℝ × (ℝ × ℝ)} (hp : r n = some p) : rk r n = ((H.fin hp).toFinset.card : ℕ) := by
  have h1 : ∀ j, Bigger (r n) (r j) ↔ j ∈ (H.fin hp).toFinset := fun j => by simp
  unfold P458.rk
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [tsum_eq_sum (s := (H.fin hp).toFinset) fun j hj => ite_eq_right fun h => hj ((h1 j).1 h)]
  exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left ((h1 j).2 hj), Nat.cast_one]

theorem Good.card_lt {n m : ℕ} {p q : ℝ × (ℝ × ℝ)} (hp : r n = some p) (hq : r m = some q) (h : p.2.2 < q.2.2) :
    (H.fin hq).toFinset.card < (H.fin hp).toFinset.card := by
  refine Finset.card_lt_card ⟨fun j hj => ?_, fun hs => ?_⟩
  · simp only [Finite.mem_toFinset, mem_ofPred_eq] at hj ⊢
    cases hj' : r j with
    | none => simp [Bigger, hq, hj'] at hj
    | some x => simp only [Bigger, hp, hq, hj', Option.elim_some] at hj ⊢; exact h.trans hj
  · have h1 : m ∈ (H.fin hp).toFinset := by simp [Bigger, hp, hq, h]
    have h2 := hs h1
    simp [Bigger, hq] at h2

theorem Good.card_iff {n m : ℕ} {p q : ℝ × (ℝ × ℝ)} (hp : r n = some p) (hq : r m = some q) :
    (H.fin hq).toFinset.card < (H.fin hp).toFinset.card ↔ p.2.2 < q.2.2 := by
  refine ⟨fun h => ?_, H.card_lt hp hq⟩
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h1 | h1
  · obtain rfl := H.ne _ _ _ _ hp hq h1.symm
    exact lt_irrefl _ h
  · exact lt_asymm h (H.card_lt hq hp h1)

/-- Every bead has a number. -/
theorem Good.pick_card {n : ℕ} {p : ℝ × (ℝ × ℝ)} (hp : r n = some p) : pick r (H.fin hp).toFinset.card = some n := by
  refine pick_some.2 ⟨⟨by rw [hp]; rfl, H.rk hp⟩, fun m hm => ?_⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hm.1
  have h1 := hm.2
  rw [H.rk hq] at h1
  have h2 : (H.fin hq).toFinset.card = (H.fin hp).toFinset.card := by exact_mod_cast h1
  refine H.ne _ _ _ _ hq hp (le_antisymm ?_ ?_)
  · exact not_lt.1 fun h => by have := H.card_lt hp hq h; omega
  · exact not_lt.1 fun h => by have := H.card_lt hq hp h; omega

theorem Good.exists_pick {n : ℕ} (hn : (r n).isSome) : ∃ k, pick r k = some n := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hn
  exact ⟨_, H.pick_card hp⟩

theorem Good.pick_eq {k n : ℕ} {p : ℝ × (ℝ × ℝ)} (h : pick r k = some n) (hp : r n = some p) : k = (H.fin hp).toFinset.card :=
  pick_inj h (H.pick_card hp)

/-- No gaps. -/
theorem Good.gap {k n j : ℕ} {p : ℝ × (ℝ × ℝ)} (h : pick r k = some n) (hp : r n = some p) (hj : j < k) :
    ∃ m q, pick r j = some m ∧ r m = some q ∧ p.2.2 < q.2.2 := by
  have hk := H.pick_eq h hp
  let f : ℕ → ℕ := fun m => if hm : (r m).isSome then (H.fin (Option.some_get hm).symm).toFinset.card else 0
  have hf : ∀ m q (hq : r m = some q), f m = (H.fin hq).toFinset.card := fun m q hq => by
    have hm : (r m).isSome := by rw [hq]; rfl
    simp only [f, dite_eq_left hm]
  have h1 : (H.fin hp).toFinset.image f = Finset.range k := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
      simp only [Finite.mem_toFinset, mem_ofPred_eq] at hm
      cases hq : r m with
      | none => simp [Bigger, hp, hq] at hm
      | some q =>
        simp only [Bigger, hp, hq, Option.elim_some] at hm
        rw [Finset.mem_range, hf m q hq, hk]
        exact H.card_lt hp hq hm
    · rw [Finset.card_range, Finset.card_image_of_injOn, ← hk]
      intro m hm m' hm' he
      simp only [Finset.mem_coe, Finite.mem_toFinset, mem_ofPred_eq] at hm hm'
      cases hq : r m with
      | none => simp [Bigger, hp, hq] at hm
      | some q =>
        cases hq' : r m' with
        | none => simp [Bigger, hp, hq'] at hm'
        | some q' =>
          have he' : f m = f m' := he
          rw [hf m q hq, hf m' q' hq'] at he'
          have h3 := H.pick_card hq
          rw [he', H.pick_card hq'] at h3
          exact (Option.some.inj h3).symm
  have h2 : j ∈ (H.fin hp).toFinset.image f := by rw [h1]; exact Finset.mem_range.2 hj
  obtain ⟨m, hm, hmj⟩ := Finset.mem_image.1 h2
  simp only [Finite.mem_toFinset, mem_ofPred_eq] at hm
  cases hq : r m with
  | none => simp [Bigger, hp, hq] at hm
  | some q =>
    simp only [Bigger, hp, hq, Option.elim_some] at hm
    refine ⟨m, q, ?_, hq, hm⟩
    rw [← hmj, hf m q hq]; exact H.pick_card hq

end Rank

/-- Trunk before a bead: strictly increasing in the label. -/
theorem Good.before_lt {r : LChain} (H : Good r) {n m : ℕ} {p q : ℝ × (ℝ × ℝ)} (hp : r n = some p) (hq : r m = some q) :
    trunkBefore r n < trunkBefore r m ↔ p.1 < q.1 := by
  have fin : ∀ k, S42.trunk (fun j => if MoT.lab r j < MoT.lab r k then r j else none) ≠ ⊤ := fun k => by
    refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) H.trunk).ne
    show ((if MoT.lab r j < MoT.lab r k then r j else none).elim 0 fun p => ENNReal.ofReal p.2.2) ≤ _
    split_ifs
    · exact le_rfl
    · exact zero_le
  have mono : ∀ {n m : ℕ} {p q : ℝ × (ℝ × ℝ)}, r n = some p → r m = some q → p.1 ≤ q.1 → trunkBefore r n ≤ trunkBefore r m := by
    intro n m p q hp hq h
    refine ENNReal.toReal_mono (fin m) (ENNReal.tsum_le_tsum fun j => ?_)
    show ((if MoT.lab r j < MoT.lab r n then r j else none).elim 0 fun p => ENNReal.ofReal p.2.2) ≤
      (if MoT.lab r j < MoT.lab r m then r j else none).elim 0 fun p => ENNReal.ofReal p.2.2
    by_cases hj : MoT.lab r j < MoT.lab r n
    · rw [ite_eq_left hj, ite_eq_left (hj.trans_le (by rw [lab_some hp, lab_some hq]; exact h))]
    · rw [ite_eq_right hj]; exact zero_le
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn; exact absurd (mono hq hp (not_lt.1 hn)) (not_le.2 h)
  · refine (ENNReal.toReal_lt_toReal (fin n) (fin m)).2 ?_
    refine ENNReal.tsum_lt_tsum (i := n) (fin n) (fun j => ?_) ?_
    · show ((if MoT.lab r j < MoT.lab r n then r j else none).elim 0 fun p => ENNReal.ofReal p.2.2) ≤
        (if MoT.lab r j < MoT.lab r m then r j else none).elim 0 fun p => ENNReal.ofReal p.2.2
      by_cases hj : MoT.lab r j < MoT.lab r n
      · rw [ite_eq_left hj, ite_eq_left (hj.trans (by rw [lab_some hp, lab_some hq]; exact h))]
      · rw [ite_eq_right hj]; exact zero_le
    · show ((if MoT.lab r n < MoT.lab r n then r n else none).elim 0 fun p => ENNReal.ofReal p.2.2) <
        (if MoT.lab r n < MoT.lab r m then r n else none).elim 0 fun p => ENNReal.ofReal p.2.2
      rw [ite_eq_right (lt_irrefl _), ite_eq_left (by rw [lab_some hp, lab_some hq]; exact h), hp]
      simpa using (H.pos n p hp).2

theorem srt_some {r : LChain} {k n : ℕ} {p : ℝ × (ℝ × ℝ)} (h : pick r k = some n) (hp : r n = some p) :
    srt r k = some (trunkBefore r n, p.2) := by
  simp [srt, h, hp]

theorem srt_eq_some {r : LChain} {k : ℕ} {x : ℝ × (ℝ × ℝ)} (h : srt r k = some x) :
    ∃ n p, pick r k = some n ∧ r n = some p ∧ x = (trunkBefore r n, p.2) := by
  unfold srt at h
  obtain ⟨n, hn, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h2
  exact ⟨n, q, hn, hq, rfl⟩

/-- **The sorted list is the same ordered chain.** -/
theorem Good.srt_same {r : LChain} (H : Good r) : SameChain (srt r) r := by
  have h0 : ∀ k : {k // (srt r k).isSome}, ∃ n, pick r k = some n ∧ (r n).isSome := fun k => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 k.2
    obtain ⟨n, p, h1, h2, -⟩ := srt_eq_some hx
    exact ⟨n, h1, by rw [h2]; rfl⟩
  choose f hf1 hf2 using h0
  have hbij : Function.Bijective fun k => (⟨f k, hf2 k⟩ : {n // (r n).isSome}) := by
    refine ⟨fun k k' h => ?_, fun n => ?_⟩
    · have h1 : f k = f k' := congrArg Subtype.val h
      have h2 := hf1 k'
      rw [← h1] at h2
      exact Subtype.ext (pick_inj (hf1 k) h2)
    · obtain ⟨k, hk⟩ := H.exists_pick n.2
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 n.2
      have hs : (srt r k).isSome := by rw [srt_some hk hp]; rfl
      refine ⟨⟨k, hs⟩, Subtype.ext ?_⟩
      have := hf1 ⟨k, hs⟩
      rw [hk] at this
      exact (Option.some.inj this).symm
  refine same_iff.2 ⟨Equiv.ofBijective _ hbij, fun k x q hx hq => ?_, fun k k' => ?_⟩
  · have hq' : r (f k) = some q := hq
    rw [srt_some (hf1 k) hq'] at hx
    rw [← Option.some.inj hx]
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (hf2 k)
    obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 (hf2 k')
    show MoT.lab (srt r) k < MoT.lab (srt r) k' ↔ MoT.lab r (f k) < MoT.lab r (f k')
    rw [lab_some (srt_some (hf1 k) hp), lab_some (srt_some (hf1 k') hp'), lab_some hp, lab_some hp']
    exact H.before_lt hp hp'

theorem Good.srt_good {r : LChain} (H : Good r) : Good (srt r) := H.same H.srt_same.symm

theorem Good.srt_canon {r : LChain} (H : Good r) : Canon (srt r) := by
  intro k x hx
  obtain ⟨n, p, hn, hp, rfl⟩ := srt_eq_some hx
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨e, he⟩ := same_iff.1 H.srt_same
    have hk : (srt r k).isSome := by rw [hx]; rfl
    have h1 := he.before ⟨k, hk⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (e ⟨k, hk⟩).2
    have h2 := he.obj ⟨k, hk⟩ _ q hx hq
    have h3 := H.ne _ _ _ _ hq hp (by rw [h2])
    rw [h1, h3]
  · obtain ⟨m, q, hm, hq, hlt⟩ := H.gap hn hp hj
    exact ⟨_, srt_some hm hq, hlt⟩

end CriticalFK.P458
