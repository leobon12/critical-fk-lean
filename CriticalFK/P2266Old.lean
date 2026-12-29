import CriticalFK.P2266Rim
import CriticalFK.P2261Off

/-! P2266, part 2, one finite map. The rim of a fresh caller carries no label which was old and eligible at a caller above it (`Held.fresh`): a child behind a face has only new labels, a child behind a bridge is fresh
only if no eligible label is left. So the rims of two different fresh callers have no common label (`rims_apart`). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2266
open I01 S08 S03 P799 P961 P965 P872 P865 P1514 P1647 P1648
open P873 (child nameDarts)

variable {x : PalmSample} {n a : S12.Address} {S : List (ℕ × ℕ)}

theorem detached_kind (c : FanCaller (ST1.representative x.2.1.1.1)) (e : PeelEvent (ST1.representative x.2.1.1.1)) :
    ((detachedCaller x.2.1 c e).fresh = true → (detachedCaller x.2.1 c e).eligible = (detachedCaller x.2.1 c e).disk.boundary) ∧
    ((detachedCaller x.2.1 c e).fresh = false → (detachedCaller x.2.1 c e).sourceIndex = 0) := by
  unfold detachedCaller
  cases e.step with
  | face s r => exact ⟨fun _ => rfl, fun h => by cases h⟩
  | bridge s j =>
    dsimp only
    split_ifs
    · exact ⟨fun _ => rfl, fun h => by cases h⟩
    · exact ⟨fun h => (by cases h), fun _ => rfl⟩

theorem is_child (h1 : n ≠ []) (h2 : n ≠ [0]) : ∃ b s, n = child b s := by
  rcases List.eq_nil_or_concat n with rfl | ⟨l, i, rfl⟩
  · exact absurd rfl h1
  rcases eq_or_ne l [] with rfl | hl
  · cases i with
    | zero => exact absurd rfl h2
    | succ i => exact ⟨[], i, by simp [child]⟩
  · exact ⟨l, i, by simp [child, hl]⟩

theorem caller_kind {c : FanCaller (ST1.representative x.2.1.1.1)} (h : mosaicCaller x n = some c) :
    (c.fresh = true → c.eligible = c.disk.boundary) ∧ (c.fresh = false → c.sourceIndex = 0) := by
  by_cases h1 : n = []
  · subst h1
    obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨fun _ => rfl, fun h => by cases h⟩
  by_cases h2 : n = [0]
  · subst h2
    obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨fun _ => rfl, fun h => by cases h⟩
  obtain ⟨b, s, rfl⟩ := is_child h1 h2
  obtain ⟨c', e, -, -, rfl⟩ := birth_full h
  exact detached_kind c' e

/-- The labels of S are old in the disk of the caller, and eligible as far as they are on its rim. -/
def Held (x : PalmSample) (S : List (ℕ × ℕ)) (n : S12.Address) : Prop :=
  ∃ c, mosaicCaller x n = some c ∧ OldBoundary (Lb S) c.disk ∧ ∀ v ∈ Lb S, v ∈ c.disk.boundary → v ∈ c.eligible

theorem Held.of_fresh {c : FanCaller (ST1.representative x.2.1.1.1)} (h : mosaicCaller x n = some c) (hS : OldBoundary (Lb S) c.disk) (hf : c.fresh = true) : Held x S n :=
  ⟨c, h, hS, fun _ _ hv => (caller_kind h).1 hf ▸ hv⟩

theorem Held.of_none {c : FanCaller (ST1.representative x.2.1.1.1)} (h : mosaicCaller x n = some c) (hS : ∀ v ∈ Lb S, ∀ d ∈ range c.disk.dart, sideNumber d ≠ v) : Held x S n := by
  refine ⟨c, h, fun d hd => (hS _ hd _ ⟨d, rfl⟩ rfl).elim, fun v hv hm => ?_⟩
  obtain ⟨d, hd, e⟩ := slot_of hm
  exact (hS v hv d hd e).elim

/-- The labels which a child inherits. -/
theorem old_child {c : FanCaller (ST1.representative x.2.1.1.1)} (hc : mosaicCaller x n = some c) {l : ℕ} {z e} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e)
    (hS : OldBoundary (Lb S) z.disk) : OldBoundary (Lb S) e.child ∧ ∀ v ∈ Lb S, v ∈ e.child.boundary → v ∈ z.disk.boundary := by
  obtain ⟨z', hz', hv, -, hs, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨f, hf, hfe⟩ := (P659.event_sub hv).1
  refine ⟨oldBoundary_sub hS hf hfe, fun v h1 h2 => ?_⟩
  obtain ⟨d, hd, h3⟩ := slot_of h2
  exact old_mem hS h1 ⟨d, hs.child hd, h3⟩

/-- **To a child.** -/
theorem Held.kid (H : Held x S n) {s : ℕ} {d : FanCaller (ST1.representative x.2.1.1.1)} (hd : mosaicCaller x (child n s) = some d) :
    Held x S (child n s) ∧ (d.fresh = true → ∀ v ∈ Lb S, v ∉ d.disk.boundary) := by
  obtain ⟨c, h1, h2, h3⟩ := H
  obtain ⟨c', e, k1, k2, rfl⟩ := birth_full hd
  cases h1.symm.trans k1
  obtain ⟨z, hz, hv, -⟩ := step_data h1 k2
  have hS : OldBoundary (Lb S) z.disk := old_state h1 (Nat.zero_le _) (P874.requestState_zero h1) hz h2
  obtain ⟨m1, m2⟩ := old_child h1 hz k2 hS
  have m3 : ∀ v ∈ Lb S, v ∈ e.child.boundary → v ∈ c.eligible := fun v q1 q2 =>
    h3 v q1 (old_later h1 (Nat.zero_le _) (P874.requestState_zero h1) hz h2 (m2 v q1 q2) q1)
  have key : ∀ v ∈ Lb S, v ∈ e.child.boundary → v ∈ (detachedCaller x.2.1 c e).eligible ∧ (detachedCaller x.2.1 c e).fresh = false := by
    intro v q1 q2
    unfold detachedCaller
    cases hs : e.step with
    | face s' r => exact (face_child_new hv hS hs v q2 q1).elim
    | bridge s' j =>
      have q3 : v ∈ c.eligible.filter (· ∈ e.child.boundary) := List.mem_filter.2 ⟨m3 v q1 q2, by simpa using q2⟩
      dsimp only
      rw [ite_eq_right (List.ne_nil_of_mem q3)]
      exact ⟨q3, rfl⟩
  refine ⟨⟨_, hd, by rw [P505.detachedCaller_disk]; exact m1, fun v q1 q2 => (key v q1 (by rwa [P505.detachedCaller_disk] at q2)).1⟩, fun hf v q1 q2 => ?_⟩
  have := (key v q1 (by rwa [P505.detachedCaller_disk] at q2)).2
  rw [hf] at this; cases this

theorem Held.down (H : Held x S n) (h : Under n a) {d : FanCaller (ST1.representative x.2.1.1.1)} (hd : mosaicCaller x a = some d) : Held x S a := by
  induction h generalizing d with
  | refl => exact H
  | @tail v w h1 h2 ih =>
    obtain ⟨s, rfl⟩ := h2
    obtain ⟨c, hc, -⟩ := under_some (.single ⟨s, rfl⟩) hd
    exact ((ih hc).kid hd).1

/-- **A fresh caller strictly below** sees none of the labels. -/
theorem Held.fresh (H : Held x S n) {s : ℕ} (h : Under (child n s) a) {d : FanCaller (ST1.representative x.2.1.1.1)} (hd : mosaicCaller x a = some d) (hf : d.fresh = true) :
    ∀ v ∈ Lb S, v ∉ d.disk.boundary := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨v, h1, s', rfl⟩
  · exact (H.kid hd).2 hf
  · obtain ⟨c, hc, -⟩ := under_some (.single ⟨s', rfl⟩) hd
    exact ((H.down (.head ⟨s, rfl⟩ h1) hc).kid hd).2 hf

/-- **Two fresh rims have no common label.** -/
theorem rims_apart {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} (T : Sit x P q m) (B : Births x q) (hn : Named q n) (ha : Named q a) (hne : n ≠ a)
    {c d : FanCaller (ST1.representative x.2.1.1.1)} (hc : mosaicCaller x n = some c) (hd : mosaicCaller x a = some d) (h0 : 0 < (mosaicTrace x n).length) (h0' : 0 < (mosaicTrace x a).length)
    (hf : c.fresh = true) (hf' : d.fresh = true) : ∀ v ∈ c.disk.boundary, v ∉ d.disk.boundary := by
  have lab : ∀ l : List ℕ, Lb (l.map fun v => (v, 0)) = l := fun l => by simp [Lb, Function.comp_def]
  have own : ∀ {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}, mosaicCaller x n = some c → 0 < (mosaicTrace x n).length → c.fresh = true → Held x (c.disk.boundary.map fun v => (v, 0)) n :=
    fun {n c} hc h0 hf => .of_fresh hc (by rw [lab]; exact oldBoundary_of_subset (disk_inj hc h0) fun _ h => h) hf
  rcases nest T B hn ha with k | ⟨s, k⟩ | ⟨s, k⟩ | k
  · exact absurd k hne
  · have := (own hc h0 hf).fresh k hd hf'
    rwa [lab] at this
  · have := (own hd h0' hf').fresh k hc hf
    rw [lab] at this
    exact fun v h1 h2 => this v h2 h1
  · intro v h1 h2
    obtain ⟨d1, q1, q2⟩ := slot_of h1
    obtain ⟨d2, q3, q4⟩ := slot_of h2
    obtain rfl := P656.sideNumber_injective (q2.trans q4.symm)
    rw [nameDarts_eq hc, nameDarts_eq hd] at k
    exact Set.disjoint_left.mp k q1 q3

end CriticalFK.P2266
