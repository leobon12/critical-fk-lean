import CriticalFK.P1921Shape
import CriticalFK.P1595Tree
import CriticalFK.P1648New

/-! P1921: which entries of a private list are eligible for a caller is read off the moves of its ancestors: two maps with
the same moves have the same eligible slots on the rim of the birth. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1921
open I01 S03 S08 S48 P490 P656 P659 F14 P1595

variable {k k' : ℕ} {x : FiniteSample k} {x' : FiniteSample k'}

theorem runs_pos {z : PeelState (ST1.representative x.1.1)} {a} (h : IsPeelEvent x z a) {s runs} (hs : a.step = .face s runs) :
    0 < runs.length := by
  have h1 := h.2.2.2.1
  rw [hs] at h1
  exact (Option.ite_none_right_eq_some.mp h1).1.1

/-- Two steps with the same move. -/
theorem forget_cases {a b : Step} (ha : ∀ s r, a = .face s r → 0 < r.length) (hb : ∀ s r, b = .face s r → 0 < r.length)
    (h : forgetStep a = forgetStep b) : (∃ s j, a = .bridge s j ∧ b = .bridge s j) ∨
      ∃ s r r', a = .face s r ∧ b = .face s r' ∧ r.length = r'.length := by
  have h1 : a.side = b.side := congrArg Prod.fst h
  have h2 : a.increment = b.increment := congrArg Prod.snd h
  cases a with
  | bridge s j =>
    cases b with
    | bridge s' j' =>
      simp only [Step.side, Step.increment] at h1 h2
      subst h1
      exact .inl ⟨s, j, rfl, by rw [show j' = j by omega]⟩
    | face s' r =>
      have := hb _ _ rfl
      simp only [Step.increment] at h2
      omega
  | face s r =>
    have := ha _ _ rfl
    cases b with
    | bridge s' j' => simp only [Step.increment] at h2; omega
    | face s' r' =>
      simp only [Step.side, Step.increment] at h1 h2
      subst h1
      exact .inr ⟨s, r, r', rfl, rfl, by omega⟩

/-- `P1595.trace_marks`, with equal moves only. -/
theorem trace_marks (fuel : ℕ) : ∀ (fuel' : ℕ)
    (z : PeelState (ST1.representative x.1.1)) (z' : PeelState (ST1.representative x'.1.1)) (e e' : List ℕ),
    P799.OldBoundary e z.disk → P799.OldBoundary e' z'.disk →
    marksOf e (frameRim z.frame) = marksOf e' (frameRim z'.frame) → ∀ L,
    ((peelTrace x fuel z).take L).map (fun a => forgetStep a.step) = ((peelTrace x' fuel' z').take L).map (fun a => forgetStep a.step) →
    ∀ (i : ℕ) (a : PeelEvent (ST1.representative x.1.1)) (a' : PeelEvent (ST1.representative x'.1.1)),
      ((peelTrace x fuel z).take L)[i]? = some a → ((peelTrace x' fuel' z').take L)[i]? = some a' →
      ∀ s j, a.step = .bridge s j → marksOf e a.child.boundary = marksOf e' a'.child.boundary := by
  induction fuel with
  | zero => intro fuel' z z' e e' _ _ _ L _ i a a' ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro fuel' z z' e e' ho ho' hm L hs i a a' ha ha' s j hj
    cases L with
    | zero => simp at ha
    | succ L =>
    cases fuel' with
    | zero => simp [peelTrace] at ha'
    | succ fuel' =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at ha
    | some b =>
    cases hn' : nextPeel x' z' with
    | none => simp [peelTrace, hn'] at ha'
    | some b' =>
      simp only [peelTrace, hn, hn', List.take_succ_cons, List.map_cons, List.cons.injEq] at ha ha' hs
      have hb := nextPeel_some hn
      have hb' := nextPeel_some hn'
      have h1 := event_marks hb ho
      have h2 := event_marks hb' ho'
      have hc := forget_cases (fun _ _ => runs_pos hb) (fun _ _ => runs_pos hb') hs.1
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ha'
        subst ha ha'
        rcases hc with ⟨s1, j1, h3, h4⟩ | ⟨s1, r, r', h3, -⟩
        · rw [h1.2 s1 j1 h3, h2.2 s1 j1 h4, hm, h3, h4]
        · rw [h3] at hj; cases hj
      | succ i =>
        simp only [List.getElem?_cons_succ] at ha ha'
        refine ih fuel' b.after b'.after e e' (P799.oldBoundary_after hb ho)
          (P799.oldBoundary_after hb' ho') ?_ L hs.2 i a a' ha ha' s j hj
        rw [h1.1, h2.1, hm]
        rcases hc with ⟨s1, j1, h3, h4⟩ | ⟨s1, r, r', h3, h4, h5⟩
        · rw [h3, h4]
        · rw [h3, h4]
          cases s1 <;> simp only [nextMarks, h5]

/-- The rim of a caller from its active slot. -/
def rimOf (d : FanCaller (ST1.representative x.1.1)) : List ℕ := d.disk.boundary.rotate d.sourceIndex

theorem child_marks {d : FanCaller (ST1.representative x.1.1)} {d' : FanCaller (ST1.representative x'.1.1)} (hv : CallerValid d)
    (hv' : CallerValid d') {t t' : ℕ} (ho : P799.OldBoundary [t] d.disk) (ho' : P799.OldBoundary [t'] d'.disk)
    (hm : marksOf [t] (rimOf d) = marksOf [t'] (rimOf d')) {L : ℕ}
    (hs : ((callerTrace x d).take L).map (fun a => forgetStep a.step) = ((callerTrace x' d').take L).map (fun a => forgetStep a.step))
    {i : ℕ} {e e'} (he : (callerTrace x d)[i]? = some e) (he' : (callerTrace x' d')[i]? = some e') (hi : i < L)
    {s j} (hj : e.step = .bridge s j) : marksOf [t] e.child.boundary = marksOf [t'] e'.child.boundary := by
  cases ht : d.target x with
  | none => simp [callerTrace, ht] at he
  | some u =>
  cases ht' : d'.target x' with
  | none => simp [callerTrace, ht'] at he'
  | some u' =>
    have hrim : ∀ {m : ℕ} {y : FiniteSample m} {c : FanCaller (ST1.representative y.1.1)} {t : ℕ}
        (_ : CallerValid c) (_ : c.target y = some t), frameRim (frameAt c.disk.boundary c.sourceIndex
          (c.disk.boundary.idxOf t)) = c.disk.boundary.rotate c.sourceIndex := by
      intro m y c t hc ht
      obtain ⟨E, r, hr⟩ := P480.rer_exists c.sourceIndex c.disk.filling
      rw [← (caller_initial_root hc ht hr).rim (caller_initial hc ht)]
      exact atRoot_boundary _ hr
    have het : ((callerTrace x d).take L)[i]? = some e := by rw [List.getElem?_take_of_lt hi]; exact he
    have het' : ((callerTrace x' d').take L)[i]? = some e' := by rw [List.getElem?_take_of_lt hi]; exact he'
    simp only [callerTrace, ht, ht', routeTrace] at hs het het'
    refine trace_marks _ _ _ _ _ _ ho ho' ?_ L hs i e e' het het' s j hj
    dsimp only
    rw [hrim hv ht, hrim hv' ht']
    exact hm

/-- A caller below its birth. -/
structure Kin (d : FanCaller (ST1.representative x.1.1)) : Prop where
  valid : CallerValid d
  old : P799.OldBoundary d.originalRim d.disk
  elig : ∀ t ∈ d.originalRim, t ∈ d.eligible ↔ t ∈ d.disk.boundary
  nodup : d.originalRim.Nodup

theorem kin_fresh (D : EmbeddedDisk (ST1.representative x.1.1)) (hD : Function.Injective D.dart) (b : Bool) :
    Kin (freshCaller x D b) where
  valid := fresh_valid D hD b
  old := P799.oldBoundary_of_subset hD fun t ht => by simpa [freshCaller] using ht
  elig := fun t _ => Iff.rfl
  nodup := by simpa [freshCaller] using boundary_nodup D hD

theorem kin_detached {d : FanCaller (ST1.representative x.1.1)} (K : Kin d) {e} (he : e ∈ callerTrace x d)
    (ho : P799.OldBoundary d.originalRim e.child) (hsub : range e.child.dart ⊆ range d.disk.dart) : Kin (detachedCaller x d e) := by
  have hv := detached_valid he
  rcases P1595.detached_cases (x := x) d e with ⟨b, h⟩ | h
  · rw [h]; exact kin_fresh _ (trace_child_injective d he) b
  · rw [h] at hv ⊢
    refine ⟨hv, ho, fun t ht => ?_, K.nodup⟩
    simp only [List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun h => ⟨(K.elig t ht).2 ?_, h⟩⟩
    obtain ⟨i, -, a, -, ha⟩ := (boundary_mem _).1 h
    obtain ⟨a', ha'⟩ := hsub ⟨a, rfl⟩
    rw [← ha'] at ha
    obtain ⟨i, hi⟩ := K.old a' (by rw [ha]; exact ht)
    exact P1312.mem_boundary.2 ⟨a', ⟨i, hi⟩, ha⟩

/-- Same rims, same places on them. -/
def Rel (d : FanCaller (ST1.representative x.1.1)) (d' : FanCaller (ST1.representative x'.1.1)) : Prop :=
  d.originalRim.length = d'.originalRim.length ∧ ∀ (p t t' : ℕ), d.originalRim[p]? = some t → d'.originalRim[p]? = some t' →
    marksOf [t] (rimOf d) = marksOf [t'] (rimOf d')

theorem rel_fresh {D : EmbeddedDisk (ST1.representative x.1.1)} {D' : EmbeddedDisk (ST1.representative x'.1.1)} {b b' : Bool}
    (hD : Function.Injective D.dart) (hD' : Function.Injective D'.dart)
    (h : (freshCaller x D b).originalRim.length = (freshCaller x' D' b').originalRim.length) :
    Rel (freshCaller x D b) (freshCaller x' D' b') := by
  refine ⟨h, fun p t t' ht ht' => ?_⟩
  have h1 := (kin_fresh (x := x) D hD b).nodup
  have h2 := (kin_fresh (x := x') D' hD' b').nodup
  change marksOf [t] (freshCaller x D b).originalRim = marksOf [t'] (freshCaller x' D' b').originalRim
  generalize (freshCaller x D b).originalRim = R at *
  generalize (freshCaller x' D' b').originalRim = R' at *
  obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.1 ht
  obtain ⟨hp', rfl⟩ := List.getElem?_eq_some_iff.1 ht'
  refine List.ext_getElem (by simp [marksOf, h]) fun i hi hi' => ?_
  simp only [marksOf, List.getElem_map, List.mem_singleton, h1.getElem_inj_iff, h2.getElem_inj_iff]

/-- An entry of the list is chosen iff its slot is seen on the rim, not at the active place. -/
theorem chosen {d : FanCaller (ST1.representative x.1.1)} (K : Kin d) {t : ℕ} (ht : t ∈ d.originalRim) :
    (t ∈ d.eligible ∧ t ≠ d.active) ↔ ∃ i : ℕ, 1 ≤ i ∧ (marksOf [t] (rimOf d))[i]? = some true := by
  have hn : (rimOf d).Nodup := by unfold rimOf; exact List.nodup_rotate.2 (boundary_nodup _ K.valid.1)
  have hm : t ∈ d.eligible ↔ t ∈ rimOf d := by rw [K.elig t ht, rimOf, List.mem_rotate]
  have hi : ∀ i : ℕ, (marksOf [t] (rimOf d))[i]? = some true ↔ (rimOf d)[i]? = some t := by
    intro i
    simp only [marksOf, List.getElem?_map, Option.map_eq_some_iff, List.mem_singleton, decide_eq_true_eq, exists_eq_right]
  have h0 : t ∈ rimOf d → (d.active = t ↔ (rimOf d)[0]? = some t) := by
    intro h
    have hlen : 0 < d.disk.boundary.length := by
      rw [rimOf, List.mem_rotate] at h; exact List.length_pos_of_mem h
    have hs : d.sourceIndex < d.disk.boundary.length := by
      rw [boundary_length] at hlen ⊢; exact K.valid.2.2.resolve_right (by omega)
    rw [rimOf, List.getElem?_rotate hlen, Nat.zero_add, Nat.mod_eq_of_lt hs, FanCaller.active, List.getElem?_eq_getElem hs]
    simp
  simp only [hi]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (hm.1 h1)
    refine ⟨i, ?_, hi⟩
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact absurd ((h0 (hm.1 h1)).2 hi).symm h2
    · exact h
  · rintro ⟨i, h1, h2⟩
    have h3 := List.mem_of_getElem? h2
    refine ⟨hm.2 h3, fun h => ?_⟩
    have h4 := (h0 h3).1 h.symm
    obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.1 h2
    obtain ⟨g3, g4⟩ := List.getElem?_eq_some_iff.1 h4
    have := hn.getElem_inj_iff.1 (g2.trans g4.symm)
    omega

end CriticalFK.P1921
