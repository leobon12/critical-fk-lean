import CriticalFK.S42Statements
import MoT.S04J0

/-! P458, part 1: the beads of a chain sorted by decreasing trunk length. The sorted list is a measurable function of the ordered chain. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P458
open S42

/-! ## Measurability -/

theorem meas_countable {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β] [Countable ι] (c : α → ι)
    (hc : ∀ i, MeasurableSet {a | c a = i}) (F : ι → α → β) (hF : ∀ i, Measurable (F i)) : Measurable fun a => F (c a) a := by
  intro B hB
  have : (fun a => F (c a) a) ⁻¹' B = ⋃ i, ({a | c a = i} ∩ F i ⁻¹' B) := by
    ext a; simp
  rw [this]
  exact MeasurableSet.iUnion fun i => (hc i).inter (hF i hB)

theorem meas_isSome {X : Type} [MeasurableSpace X] : MeasurableSet {o : Option X | o.isSome} := by
  have h : Measurable fun o : Option X => o.elim False fun _ => True := S04J0.measurable_elim False measurable_const
  convert measurableSet_setOfPred.2 h using 1
  ext o; cases o <;> simp

/-- Two entries. -/
theorem meas_elim₂ {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [Inhabited X] (c : Z) {f : X × Y → Z}
    (hf : Measurable f) : Measurable fun q : Option X × Y => q.1.elim c fun x => f (x, q.2) := by
  have h1 : Measurable fun o : Option X => o.elim default id := S04J0.measurable_elim default measurable_id
  have h3 : MeasurableSet {q : Option X × Y | q.1.isSome} := measurable_fst meas_isSome
  have h4 : Measurable fun q : Option X × Y => if q.1.isSome then f (q.1.elim default id, q.2) else c :=
    Measurable.ite h3 (hf.comp ((h1.comp measurable_fst).prodMk measurable_snd)) measurable_const
  refine cast (congrArg Measurable ?_) h4
  funext q
  obtain ⟨_ | x, y⟩ := q <;> simp

theorem meas_lab (n : ℕ) : Measurable fun r : LChain => lab r n := by
  have e : (fun r : LChain => lab r n) = fun r => (r n).elim 0 Prod.fst := by
    funext r; unfold lab; cases r n <;> simp
  rw [e]
  exact (S04J0.measurable_elim 0 measurable_fst).comp (measurable_pi_apply n)

theorem meas_trunk : Measurable trunk :=
  Measurable.tsum fun n => (S04J0.measurable_elim 0 (measurable_snd.comp measurable_snd).ennreal_ofReal).comp (measurable_pi_apply n)

theorem meas_outer : Measurable outer :=
  Measurable.tsum fun n => (S04J0.measurable_elim 0 (measurable_fst.comp measurable_snd).ennreal_ofReal).comp (measurable_pi_apply n)

theorem meas_before (k : ℕ) : Measurable fun r : LChain => trunkBefore r k := by
  refine (meas_trunk.comp (measurable_pi_iff.2 fun j => ?_)).ennreal_toReal
  exact Measurable.ite (measurableSet_lt (meas_lab j) (meas_lab k)) (measurable_pi_apply j) measurable_const

/-! ## The rank -/

/-- The entry `o'` has a larger trunk than the entry `o`. -/
def Bigger (o o' : Option (ℝ × (ℝ × ℝ))) : Prop := o.elim False fun p => o'.elim False fun q => p.2.2 < q.2.2

theorem meas_bigger : MeasurableSet {q : Option (ℝ × (ℝ × ℝ)) × Option (ℝ × (ℝ × ℝ)) | Bigger q.1 q.2} := by
  have h2 : Measurable fun q : Option (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)) => q.1.elim False fun x => q.2.2.2 < x.2.2 :=
    meas_elim₂ (X := ℝ × (ℝ × ℝ)) (Y := ℝ × (ℝ × ℝ)) False (f := fun q => q.2.2.2 < q.1.2.2)
      (measurableSet_setOfPred.1 (measurableSet_lt (by fun_prop) (by fun_prop)))
  exact measurableSet_setOfPred.2 (meas_elim₂ (X := ℝ × (ℝ × ℝ)) (Y := Option (ℝ × (ℝ × ℝ))) False
    (f := fun q => q.2.elim False fun x => q.1.2.2 < x.2.2) (h2.comp measurable_swap))

/-- The number of beads with a larger trunk. -/
def rk (r : LChain) (n : ℕ) : ℝ≥0∞ := ∑' j, if Bigger (r n) (r j) then 1 else 0

theorem meas_rk (n : ℕ) : Measurable fun r : LChain => rk r n :=
  Measurable.tsum fun j => by
    have h : Measurable fun r : LChain => (r n, r j) := (measurable_pi_apply n).prodMk (measurable_pi_apply j)
    exact Measurable.ite (h meas_bigger) measurable_const measurable_const

/-- `n` is the only bead with rank `k`. -/
def At (r : LChain) (k n : ℕ) : Prop := (r n).isSome ∧ rk r n = k

def pick (r : LChain) (k : ℕ) : Option ℕ := if h : ∃! n, At r k n then some h.choose else none

theorem pick_some {r : LChain} {k n : ℕ} : pick r k = some n ↔ At r k n ∧ ∀ m, At r k m → m = n := by
  unfold pick
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · rintro ⟨h1, -⟩; exact (h.choose_spec.2 n h1).symm
  · simp only [false_iff]
    rintro ⟨h1, h2⟩
    exact h ⟨n, h1, h2⟩

theorem pick_inj {r : LChain} {k k' n : ℕ} (h : pick r k = some n) (h' : pick r k' = some n) : k = k' := by
  have h1 := (pick_some.1 h).1.2
  rw [(pick_some.1 h').1.2] at h1
  exact_mod_cast h1.symm

theorem meas_at (k n : ℕ) : MeasurableSet {r | At r k n} :=
  MeasurableSet.inter (s₁ := {r : LChain | (r n).isSome}) (s₂ := {r | rk r n = k})
    (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × (ℝ × ℝ))) n meas_isSome) (meas_rk n (measurableSet_singleton _))

theorem meas_pick (k : ℕ) (o : Option ℕ) : MeasurableSet {r | pick r k = o} := by
  have h : ∀ n, MeasurableSet {r | pick r k = some n} := fun n => by
    simp only [pick_some]
    refine MeasurableSet.inter (s₁ := {r | At r k n}) (s₂ := {r | ∀ m, At r k m → m = n}) (meas_at k n) ?_
    have : {r : LChain | ∀ m, At r k m → m = n} = ⋂ m, {r | At r k m → m = n} := by ext r; simp
    rw [this]
    refine MeasurableSet.iInter fun m => ?_
    by_cases hm : m = n
    · simp [hm]
    · have h3 : {r : LChain | At r k m → m = n} = {r | At r k m}ᶜ := by ext r; simp [hm]
      rw [h3]; exact (meas_at k m).compl
  cases o with
  | some n => exact h n
  | none =>
    have : {r | pick r k = none} = (⋃ n, {r | pick r k = some n})ᶜ := by
      ext r; simp [Option.eq_none_iff_forall_ne_some]
    rw [this]
    exact (MeasurableSet.iUnion h).compl

/-- **The sorted chain**: numbers by decreasing trunk, the label is the trunk length before. -/
def srt (r : LChain) : LChain := fun k => (pick r k).bind fun n => (r n).map fun p => (trunkBefore r n, p.2)

theorem meas_srt : Measurable srt := by
  refine measurable_pi_iff.2 fun k => ?_
  refine meas_countable (fun r : LChain => pick r k) (meas_pick k)
    (fun o r => o.bind fun n => (r n).map fun p => (trunkBefore r n, p.2)) fun o => ?_
  cases o with
  | none => exact measurable_const
  | some n =>
    have h : Measurable fun q : Option (ℝ × (ℝ × ℝ)) × ℝ => q.1.elim none fun p => some (q.2, p.2) :=
      meas_elim₂ none (f := fun q : (ℝ × (ℝ × ℝ)) × ℝ => some (q.2, q.1.2)) (measurable_some.comp (by fun_prop))
    have h2 := h.comp ((measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × (ℝ × ℝ))) n).prodMk (meas_before n))
    refine cast (congrArg Measurable ?_) h2
    funext r
    simp only [Function.comp, Option.bind_some]
    cases r n <;> rfl

/-! ## The order is all that counts -/

section Same
variable {r s : LChain}

theorem get_some {o : Option (ℝ × (ℝ × ℝ))} {p} (h : o = some p) (h' : o.isSome) : o.get h' = p := by subst h; rfl

theorem sum_same (e : {n // (r n).isSome} ≃ {n // (s n).isSome}) (F G : ℕ → ℝ≥0∞) (hF : ∀ n, r n = none → F n = 0)
    (hG : ∀ n, s n = none → G n = 0) (h : ∀ n, F n.1 = G (e n).1) : ∑' n, F n = ∑' n, G n := by
  have h1 : ∑' n : {n // (r n).isSome}, F n = ∑' n, F n := tsum_subtype_eq_of_support_subset (s := {n | (r n).isSome}) fun n hn => by
    by_contra hc
    exact hn (hF n (by simpa using hc))
  have h2 : ∑' n : {n // (s n).isSome}, G n = ∑' n, G n := tsum_subtype_eq_of_support_subset (s := {n | (s n).isSome}) fun n hn => by
    by_contra hc
    exact hn (hG n (by simpa using hc))
  rw [← h1, ← h2, ← e.tsum_eq]
  exact tsum_congr h

/-- `SameChain` in terms of the entries. -/
structure Iso (r s : LChain) (e : {n // (r n).isSome} ≃ {n // (s n).isSome}) : Prop where
  obj : ∀ (n : {n // (r n).isSome}) (p q : ℝ × (ℝ × ℝ)), r n = some p → s (e n) = some q → q.2 = p.2
  ord : ∀ n m : {n // (r n).isSome}, lab r n < lab r m ↔ lab s (e n) < lab s (e m)

theorem lab_get {X : Type} {r : RawChain X} {n : ℕ} (h : (r n).isSome) : lab r n = ((r n).get h).1 := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
  simp [lab, hp]

theorem lab_some {X : Type} {r : RawChain X} {n : ℕ} {p : ℝ × X} (h : r n = some p) : lab r n = p.1 := by simp [lab, h]

theorem same_iff : SameChain r s ↔ ∃ e, Iso r s e := by
  refine exists_congr fun e => ⟨fun ⟨h1, h2⟩ => ⟨fun n p q hp hq => ?_, fun n m => ?_⟩, fun h => ⟨fun n => ?_, fun n m => ?_⟩⟩
  · have := h1 n
    rw [get_some hp, get_some hq] at this
    exact this.symm
  · rw [lab_get n.2, lab_get m.2, lab_get (e n).2, lab_get (e m).2]; exact h2 n m
  · exact (h.obj n _ _ (Option.some_get _).symm (Option.some_get _).symm).symm
  · rw [← lab_get n.2, ← lab_get m.2, ← lab_get (e n).2, ← lab_get (e m).2]; exact h.ord n m

variable {e : {n // (r n).isSome} ≃ {n // (s n).isSome}}

theorem Iso.elim (h : Iso r s e) {Z : Type} (c : Z) (f : ℝ × ℝ → Z) (n : {n // (r n).isSome}) :
    (r n).elim c (fun p => f p.2) = (s (e n)).elim c fun p => f p.2 := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 n.2
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (e n).2
  rw [hp, hq]
  simp only [Option.elim_some, h.obj n p q hp hq]

theorem Iso.trunk (h : Iso r s e) : trunk r = trunk s :=
  sum_same e _ _ (fun n hn => by simp [hn]) (fun n hn => by simp [hn]) fun n => h.elim 0 (fun p => ENNReal.ofReal p.2) n

theorem Iso.outer (h : Iso r s e) : outer r = outer s :=
  sum_same e _ _ (fun n hn => by simp [hn]) (fun n hn => by simp [hn]) fun n => h.elim 0 (fun p => ENNReal.ofReal p.1) n

theorem Iso.before (h : Iso r s e) (n : {n // (r n).isSome}) : trunkBefore r n = trunkBefore s (e n) := by
  unfold trunkBefore S42.trunk
  congr 1
  refine sum_same e _ _ (fun m hm => by simp [hm]) (fun m hm => by simp [hm]) fun m => ?_
  have := h.ord m n
  show ((if lab r m < lab r n then r m else none).elim 0 fun p => ENNReal.ofReal p.2.2) =
    (if lab s (e m) < lab s (e n) then s (e m) else none).elim 0 fun p => ENNReal.ofReal p.2.2
  by_cases hl : lab r m < lab r n
  · rw [ite_eq_left hl, ite_eq_left (this.1 hl)]; exact h.elim 0 (fun p => ENNReal.ofReal p.2) m
  · rw [ite_eq_right hl, ite_eq_right (fun hh => hl (this.2 hh))]

theorem Iso.rk (h : Iso r s e) (n : {n // (r n).isSome}) : rk r n = rk s (e n) := by
  refine sum_same e _ _ (fun m hm => ?_) (fun m hm => ?_) fun m => ?_
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 n.2
    simp [Bigger, hm, hp]
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (e n).2
    simp [Bigger, hm, hp]
  · have : Bigger (r n) (r m) ↔ Bigger (s (e n)) (s (e m)) := by
      unfold Bigger
      rw [h.elim False (fun p => (r m).elim False fun q => p.2 < q.2.2) n]
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (e n).2
      rw [hp]
      exact iff_of_eq (h.elim False (fun q => p.2.2 < q.2) m)
    simp only [this]

theorem Iso.pick (h : Iso r s e) {k : ℕ} {n : {n // (r n).isSome}} (hn : pick r k = some n.1) : pick s k = some (e n).1 := by
  obtain ⟨h1, h2⟩ := pick_some.1 hn
  refine pick_some.2 ⟨⟨(e n).2, by rw [← h.rk]; exact h1.2⟩, fun m hm => ?_⟩
  have h3 := h2 (e.symm ⟨m, hm.1⟩).1 ⟨(e.symm ⟨m, hm.1⟩).2, by rw [h.rk, Equiv.apply_symm_apply]; exact hm.2⟩
  have h4 : e.symm ⟨m, hm.1⟩ = n := Subtype.ext h3
  rw [← h4, Equiv.apply_symm_apply]

theorem Iso.srt_some (h : Iso r s e) {k : ℕ} {p : ℝ × (ℝ × ℝ)} (hp : srt r k = some p) : srt s k = some p := by
  unfold srt at hp ⊢
  obtain ⟨n, hn, h2⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h2
  have hs : (r n).isSome := by rw [hq]; rfl
  rw [h.pick (n := ⟨n, hs⟩) hn, Option.bind_some]
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 (e ⟨n, hs⟩).2
  rw [hq', Option.map_some, ← h.before, h.obj _ _ _ hq hq']

/-- **The sorted list depends on the ordered chain only.** -/
theorem srt_congr (h : SameChain r s) : srt r = srt s := by
  obtain ⟨e, he⟩ := same_iff.1 h
  obtain ⟨e', he'⟩ := same_iff.1 h.symm
  funext k
  exact Option.ext fun p => ⟨fun h => he.srt_some h, fun h => he'.srt_some h⟩

end Same

/-- A chain which is numbered canonically. -/
def Canon (r : LChain) : Prop := ∀ k p, r k = some p → p.1 = trunkBefore r k ∧ ∀ j < k, ∃ q, r j = some q ∧ p.2.2 < q.2.2

theorem Canon.rk {r : LChain} (h : Canon r) {n : ℕ} (hn : (r n).isSome) : rk r n = n := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hn
  have h1 : ∀ j, Bigger (r n) (r j) ↔ j ∈ Finset.range n := fun j => by
    rw [Finset.mem_range]
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · by_contra hle
      cases hq : r j with
      | none => simp [Bigger, hp, hq] at hj
      | some q =>
        simp only [Bigger, hp, hq, Option.elim_some] at hj
        rcases (not_lt.1 hle).eq_or_lt with h2 | h2
        · subst h2; rw [hp] at hq; obtain rfl := Option.some.inj hq; exact lt_irrefl _ hj
        · obtain ⟨p', hp', h3⟩ := (h j q hq).2 n h2
          rw [hp] at hp'; obtain rfl := Option.some.inj hp'
          exact lt_asymm hj h3
    · obtain ⟨q, hq, h2⟩ := (h n p hp).2 j hj
      simpa [Bigger, hp, hq] using h2
  unfold P458.rk
  simp only [h1]
  rw [tsum_eq_sum (s := Finset.range n) fun j hj => ite_eq_right hj, Finset.sum_congr rfl fun j hj => ite_eq_left hj]
  simp

/-- **A canonical chain is the sorted list of its ordered chain.** -/
theorem Canon.srt {r : LChain} (h : Canon r) : srt r = r := by
  have hpick : ∀ k, (r k).isSome → pick r k = some k := fun k hk => pick_some.2 ⟨⟨hk, h.rk hk⟩, fun m hm => by
    have := hm.2; rw [h.rk hm.1] at this; exact_mod_cast this⟩
  funext k
  unfold P458.srt
  cases hk : r k with
  | some p =>
    rw [hpick k (by rw [hk]; rfl), Option.bind_some, hk, Option.map_some, ← (h k p hk).1]
  | none =>
    cases hp : pick r k with
    | none => rfl
    | some n =>
      have h1 := (pick_some.1 hp).1
      have h2 := h1.2; rw [h.rk h1.1] at h2
      have h3 : n = k := by exact_mod_cast h2
      subst h3
      exact absurd h1.1 (by simp [hk])

end CriticalFK.P458
