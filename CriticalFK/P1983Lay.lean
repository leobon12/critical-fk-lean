import CriticalFK.P1893Parts
import CriticalFK.P1921Shape
import CriticalFK.P872Root

/-! P1983: the geometry of one map whose pieces are laid out without gaps and without overlaps (`Lay`): they have no dart and no triangle in
common, and different callers are different disks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1983
open I01 S03 P873 P872 P865
open P1302 (callers childStep)
open P1598 (rq pc pc_request)

/-- The order of the pieces of one map. -/
structure Lay (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (y : PalmSample) : Prop where
  valid : ∀ i r, (rq c)[i]? = some r → (pc c y P m i r).Valid P (rq c) m
  sep : ∀ i r j s, (rq c)[i]? = some r → (rq c)[j]? = some s → i ≠ j → (pc c y P m i r).Separate (pc c y P m j s)
  live : ∀ a ∈ callers c, Live y a
  blue : 0 < palmBlue y
  nil : [] ∈ callers c
  red : [0] ∈ callers c
  term : ∀ a ∈ callers c, ∃ (j : ℕ) (t : MosaicTime), (rq c)[j]? = some (.terminal a t)
  /-- a child leaves at a designated jump -/
  kid : ∀ a s, child a s ∈ callers c → ∃ i r, (rq c)[i]? = some r ∧ r.isJump = true ∧ r.address = a ∧
    childStep y (child a s) = some (pc c y P m i r).first
  inj : ∀ a s s', child a s ∈ callers c → child a s' ∈ callers c → childStep y (child a s) = childStep y (child a s') → s = s'
  /-- the disk of a designated jump is a caller -/
  closed : ∀ i r, (rq c)[i]? = some r → r.isJump = true → ∃ s, child r.address s ∈ callers c ∧
    childStep y (child r.address s) = some (pc c y P m i r).first
  once : ∀ i r j s, (rq c)[i]? = some r → (rq c)[j]? = some s → i ≠ j → r.isJump = true → s.isJump = true → r.address = s.address →
    (pc c y P m i r).first = (pc c y P m j s).first → isRing r = true ∧ isRing s = true
  nogap : P1300.NoGap (finiteMosaicPieces y P c.key.requests m)
  ring : ∀ i r, (rq c)[i]? = some r → isRing r = true → ∀ e, (mosaicTrace y r.address)[(pc c y P m i r).first]? = some e →
    ∀ s runs, e.step = .face s runs → ∀ o < runs.length, ∃ j r', (rq c)[j]? = some r' ∧ isRing r' = true ∧ r'.address = r.address ∧
      (pc c y P m j r').first = (pc c y P m i r).first ∧ (pc c y P m j r').outerStart ≤ o ∧ o < (pc c y P m j r').outerStop
  central : ∀ o < palmBlue y, ∃ j t u, (rq c)[j]? = some (.central t u) ∧ (pc c y P m j (.central t u)).outerStart ≤ o ∧
    o < (pc c y P m j (.central t u)).outerStop

theorem address_mem {c : FiniteChartCode} {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) : r.address ∈ callers c :=
  P1597.mem_callers.2 ⟨r, List.mem_of_getElem? hi, .refl⟩

theorem up_mem {c : FiniteChartCode} {a b : S12.Address} (h : Under a b) (hb : b ∈ callers c) : a ∈ callers c := by
  obtain ⟨r, hr, hu⟩ := P1597.mem_callers.1 hb
  exact P1597.mem_callers.2 ⟨r, hr, h.trans hu⟩

/-- Two callers: equal, one above the other, below different children, or below different roots. -/
theorem two_callers (a b : S12.Address) : a = b ∨ (∃ s, Under (child a s) b) ∨ (∃ s, Under (child b s) a) ∨
    (∃ d s s', s ≠ s' ∧ Under (child d s) a ∧ Under (child d s') b) ∨ (Under [] a ∧ Under [0] b) ∨ (Under [0] a ∧ Under [] b) := by
  have key : ∀ {ρ}, Under ρ a → Under ρ b → a = b ∨ (∃ s, Under (child a s) b) ∨ (∃ s, Under (child b s) a) ∨
      (∃ d s s', s ≠ s' ∧ Under (child d s) a ∧ Under (child d s') b) := by
    intro ρ h h'
    rcases under_cases h h' with h | h | h
    · rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
      · exact .inl h
      · exact .inr (.inl ⟨s, hw⟩)
    · rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
      · exact .inl h.symm
      · exact .inr (.inr (.inl ⟨s, hw⟩))
    · exact .inr (.inr (.inr h))
  rcases under_root a with h | h <;> rcases under_root b with h' | h'
  · exact (key h h').imp_right fun h => h.imp_right fun h => h.imp_right .inl
  · tauto
  · tauto
  · exact (key h h').imp_right fun h => h.imp_right fun h => h.imp_right .inl

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {y : PalmSample}

namespace Lay
variable (L : Lay c P m y)
include L

theorem caller {a : S12.Address} (ha : a ∈ callers c) : ∃ d, mosaicCaller y a = some d := (L.live a ha).imp fun _ h => h.1

/-- The step at which a child leaves. -/
theorem birth {a : S12.Address} {s : ℕ} (h : child a s ∈ callers c) : ∃ i r e, (rq c)[i]? = some r ∧ r.isJump = true ∧ r.address = a ∧
    childStep y (child a s) = some (pc c y P m i r).first ∧ (mosaicTrace y a)[(pc c y P m i r).first]? = some e ∧
    nameDarts y (child a s) = range e.child.dart ∧ nameCell y (child a s) = e.child.cell := by
  obtain ⟨i, r, hi, hr, ha, hs⟩ := L.kid a s h
  obtain ⟨d, hd⟩ := L.caller h
  obtain ⟨l, e, h1, h2, h3⟩ := P1597.childStep_child hd
  cases hs.symm.trans h1
  exact ⟨i, r, e, hi, hr, ha, hs, h2, by rw [nameDarts_eq hd, h3], by simp [nameCell, hd, h3]⟩

theorem root_apart : Disjoint (nameDarts y []) (nameDarts y [0]) ∧ (Disjoint (ringStuff y) (nameDarts y []) ∧
    Disjoint (ringStuff y) (nameDarts y [0])) ∧ nameCell y [] ∪ nameCell y [0] ∪ (centralPanel y).slice 0 (palmBlue y) = univ := by
  obtain ⟨d, hd⟩ := L.caller L.nil
  exact roots_split (cut_of hd) L.blue

theorem under_darts {a b : S12.Address} (h : Under a b) (hb : b ∈ callers c) : nameDarts y b ⊆ nameDarts y a := by
  obtain ⟨d, hd⟩ := L.caller hb
  exact (under_some h hd).choose_spec.2

/-- Callers below different children have no dart in common. -/
theorem kids_apart {d : S12.Address} {s s' : ℕ} (hs : s ≠ s') (h : child d s ∈ callers c) (h' : child d s' ∈ callers c) :
    Disjoint (nameDarts y (child d s)) (nameDarts y (child d s')) := by
  obtain ⟨ca, hca⟩ := L.caller (up_mem (.single ⟨s, rfl⟩) h)
  obtain ⟨i, r, e, -, -, -, h1, h2, h3, -⟩ := L.birth h
  obtain ⟨i', r', e', -, -, -, h1', h2', h3', -⟩ := L.birth h'
  rw [h3, h3']
  refine (at_disj hca fun hl => ?_).mono (child_at hca h2) (child_at hca h2')
  exact hs (L.inj d s s' h h' (by rw [h1, h1', hl]))

/-! ### What a piece takes -/

omit L in
theorem fresh_stuff {i a} : stuff (pc c y P m i (.fresh a)) = ∅ := by
  refine eq_empty_of_forall_notMem fun d hd => ?_
  rcases stuff_cases hd with h | ⟨t, -, h⟩ <;> exact h

theorem in_name {i r} (hi : (rq c)[i]? = some r) (hr : ¬ IsCentral r) : stuff (pc c y P m i r) ⊆ nameDarts y r.address := by
  obtain ⟨d, hd⟩ := L.caller (address_mem hi)
  cases r with
  | central t u => exact (hr ⟨t, u, rfl⟩).elim
  | fresh a => rw [fresh_stuff]; exact empty_subset _
  | sweep a t u => exact (sweep_own hd P _ m i t u).trans fun _ ⟨l, _, _, h⟩ => st_sub hd l (at_sub l h)
  | terminal a t => exact (stop_own hd P _ m i t).trans (st_sub hd _)
  | _ =>
    obtain ⟨e, z, he, -⟩ := jump_read hd rfl rfl (L.valid i _ hi)
    exact (jump_own hd rfl rfl (L.valid i _ hi) he).trans fun _ h => st_sub hd _ (at_sub _ h.1)

omit L in
theorem central_stuff {i t u} (hv : (pc c y P m i (.central t u)).Valid P (rq c) m) : stuff (pc c y P m i (.central t u)) ⊆ ringStuff y := by
  rintro d (h | ⟨f, hf, rfl⟩)
  · exact h.elim
  · exact ⟨f, (show range _ ⊆ (centralPanel y).slice _ _ from hf).trans (slice_mono _ (Nat.zero_le _) hv.2.2.2.2.2.2.2.2.2.2), rfl⟩

/-- Sweeps, jumps and the terminal of one caller take different steps. -/
theorem same_caller {i r j s} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (hij : i ≠ j) (hr : ¬ IsCentral r) (hs : ¬ IsCentral s)
    (ha : r.address = s.address) : Disjoint (stuff (pc c y P m i r)) (stuff (pc c y P m j s)) := by
  obtain ⟨d, hd⟩ := L.caller (address_mem hi)
  have hS := L.sep i r j s hi hj hij
  have hS' := L.sep j s i r hj hi hij.symm
  have B : ∀ {l l'}, l ≠ l' → Disjoint (At y r.address l) (At y r.address l') := at_disj hd
  by_cases hfr : ∃ a, r = .fresh a
  · obtain ⟨a, rfl⟩ := hfr; rw [fresh_stuff]; exact empty_disjoint _
  by_cases hfs : ∃ a, s = .fresh a
  · obtain ⟨a, rfl⟩ := hfs; rw [fresh_stuff]; exact disjoint_empty _
  -- the steps of a piece which is no terminal
  have own : ∀ {k v}, (rq c)[k]? = some v → v.address = r.address → ¬ IsCentral v → (∀ a, v ≠ .fresh a) → (∀ a t, v ≠ .terminal a t) →
      stuff (pc c y P m k v) ⊆ Between y r.address (pc c y P m k v).first (pc c y P m k v).last := by
    intro k v hk hv h1 h2 h3
    have hd' : mosaicCaller y v.address = some d := by rw [hv]; exact hd
    rw [← hv]
    cases v with
    | central t u => exact (h1 ⟨t, u, rfl⟩).elim
    | fresh a => exact (h2 a rfl).elim
    | terminal a t => exact (h3 a t rfl).elim
    | sweep a t u => exact sweep_own hd' P _ m k t u
    | _ =>
      obtain ⟨e, z, he, -, hl, -⟩ := jump_read hd' rfl rfl (L.valid k _ hk)
      refine (jump_own hd' rfl rfl (L.valid k _ hk) he).trans fun _ h => ⟨_, le_rfl, ?_, h.1⟩
      exact lt_of_lt_of_eq (Nat.lt_succ_self _) hl.symm
  have stop : ∀ {k v b t}, (rq c)[k]? = some v → v = .terminal b t → v.address = r.address →
      stuff (pc c y P m k v) ⊆ St y r.address (pc c y P m k v).first := by
    rintro k _ b t hk rfl hv
    have hd' : mosaicCaller y b = some d := by rw [← hd]; exact congrArg _ hv
    rw [← hv]
    exact stop_own hd' P _ m k t
  have two : ∀ {A B : Darts y} {a b T}, A ⊆ Between y r.address a b → B ⊆ St y r.address T → b ≤ T → Disjoint A B := by
    intro A B a b T h1 h2 h3
    refine Set.disjoint_left.2 fun e he he' => ?_
    obtain ⟨l, -, h4, h5⟩ := h1 he
    exact Set.disjoint_left.1 (at_st hd (h4.trans_le h3)) h5 (h2 he')
  unfold MosaicPiece.Separate at hS hS'
  rw [pc_request, pc_request] at hS hS'
  by_cases htr : ∃ a t, r = .terminal a t
  · obtain ⟨a, t, htr⟩ := htr
    have h1 := stop hi htr rfl
    by_cases hts : ∃ a t, s = .terminal a t
    · obtain ⟨a', t', rfl⟩ := hts; subst htr; exact (hS ha).elim
    · have h2 := own hj ha.symm hs (fun a h => hfs ⟨a, h⟩) fun a t h => hts ⟨a, t, h⟩
      refine (two h2 h1 ?_).symm
      subst htr
      cases s <;> first | exact hS ha.symm | exact absurd ⟨_, _, rfl⟩ hs | exact absurd ⟨_, rfl⟩ hfs | exact absurd ⟨_, _, rfl⟩ hts
  have h1 := own hi rfl hr (fun a h => hfr ⟨a, h⟩) fun a t h => htr ⟨a, t, h⟩
  by_cases hts : ∃ a t, s = .terminal a t
  · obtain ⟨a, t, hts⟩ := hts
    refine two h1 (stop hj hts ha.symm) ?_
    subst hts
    cases r <;> first | exact hS' ha | exact absurd ⟨_, _, rfl⟩ hr | exact absurd ⟨_, rfl⟩ hfr | exact absurd ⟨_, _, rfl⟩ htr
  have h2 := own hj ha.symm hs (fun a h => hfs ⟨a, h⟩) fun a t h => hts ⟨a, t, h⟩
  have hS2 : (pc c y P m i r).last ≤ (pc c y P m j s).first ∨ (pc c y P m j s).last ≤ (pc c y P m i r).first ∨
      (r.isJump = true ∧ s.isJump = true ∧ (pc c y P m i r).first = (pc c y P m j s).first ∧
        ((pc c y P m i r).outerStop ≤ (pc c y P m j s).outerStart ∨ (pc c y P m j s).outerStop ≤ (pc c y P m i r).outerStart)) := by
    cases r <;> first | exact absurd ⟨_, _, rfl⟩ hr | exact absurd ⟨_, rfl⟩ hfr | exact absurd ⟨_, _, rfl⟩ htr | skip
    all_goals cases s <;> first | exact absurd ⟨_, _, rfl⟩ hs | exact absurd ⟨_, rfl⟩ hfs | exact absurd ⟨_, _, rfl⟩ hts | exact hS ha
  rcases hS2 with h | h | ⟨j1, j2, hf, hO⟩
  · exact (between_disj hd (.inl h)).mono h1 h2
  · exact (between_disj hd (.inr h)).mono h1 h2
  -- two slices of one ring
  obtain ⟨r1, r2⟩ := L.once i r j s hi hj hij j1 j2 ha hf
  obtain ⟨-, e, z, sd, runs, -, he, hz, -, -, hst, -, hle, hc1⟩ := ring_read r1 (L.valid i r hi)
  obtain ⟨-, e', z', sd', runs', -, he', hz', -, -, hst', -, hle', hc2⟩ := ring_read r2 (L.valid j s hj)
  rw [← ha, ← hf] at he' hz'
  cases he.symm.trans he'
  cases hz.symm.trans hz'
  cases hst.symm.trans hst'
  have hx : Exact z.disk := (state_anti hd (Nat.zero_le _) (P874.requestState_zero hd) hz).1
  obtain ⟨z2, hz2, hpe, -⟩ := step_data hd he
  cases hz.symm.trans hz2
  have hout : (facePanel y.2.1 z e).outer = runs.length := by
    have := event_cover hx hpe
    rw [hst] at this
    exact this.1
  have e1 : (pc c y P m i r).cell = (facePanel y.2.1 z e).slice (pc c y P m i r).outerStart (pc c y P m i r).outerStop := by
    rcases hc1 with h | ⟨a1, a2, h⟩
    · exact h
    · erw [h, a1, a2, hout]
  have e2 : (pc c y P m j s).cell = (facePanel y.2.1 z e).slice (pc c y P m j s).outerStart (pc c y P m j s).outerStop := by
    rcases hc2 with h | ⟨a1, a2, h⟩
    · exact h
    · erw [h, a1, a2, hout]
  have o1 : (pc c y P m i r).ownedDarts = ∅ := by
    unfold MosaicPiece.ownedDarts; rw [pc_request]; cases r <;> first | rfl | cases r1
  have o2 : (pc c y P m j s).ownedDarts = ∅ := by
    unfold MosaicPiece.ownedDarts; rw [pc_request]; cases s <;> first | rfl | cases r2
  refine Set.disjoint_left.2 fun t h h' => ?_
  rcases stuff_cases h with g | ⟨f, rfl, g⟩
  · rw [o1] at g; exact g
  rcases stuff_cases h' with g' | ⟨f', hf', g'⟩
  · rw [o2] at g'; exact g'
  cases hf'
  rw [e1] at g
  rw [e2] at g'
  obtain ⟨o, a1, a2, a3, a4⟩ := slice_letter hx hpe.1.1 g g'
  omega

/-- No piece of a caller meets a disk which the chart enters. -/
theorem kid_free {i r s} (hi : (rq c)[i]? = some r) (hr : ¬ IsCentral r) (hs : child r.address s ∈ callers c) :
    Disjoint (stuff (pc c y P m i r)) (nameDarts y (child r.address s)) := by
  obtain ⟨d, hd⟩ := L.caller (address_mem hi)
  obtain ⟨j, v, e, hj, hv, ha, -, he, hn, -⟩ := L.birth hs
  rw [hn]
  have hch := child_at hd he
  have hl : (pc c y P m j v).last = (pc c y P m j v).first + 1 := by
    obtain ⟨-, -, -, -, h, -⟩ := jump_read (c := d) (by rw [ha]; exact hd) hv rfl (L.valid j v hj)
    exact h
  by_cases hjr : r.isJump = true
  · obtain ⟨e', z, he', -⟩ := jump_read hd hjr rfl (L.valid i _ hi)
    have h1 := jump_own hd hjr rfl (L.valid i _ hi) he'
    refine Set.disjoint_left.2 fun t h h' => ?_
    by_cases hf : (pc c y P m i r).first = (pc c y P m j v).first
    · have he' : (mosaicTrace y r.address)[(pc c y P m i r).first]? = some e' := he'
      rw [hf] at he'
      cases he.symm.trans he'
      exact (h1 h).2 h'
    · exact Set.disjoint_left.1 (at_disj hd hf) (h1 h).1 (hch h')
  cases r with
  | central t u => exact (hr ⟨t, u, rfl⟩).elim
  | fresh a => rw [fresh_stuff]; exact empty_disjoint _
  | sweep a t u =>
    have hS := L.sep i _ j v hi hj (by rintro rfl; cases hi.symm.trans hj; cases hv)
    have hS2 : (pc c y P m i (.sweep a t u)).last ≤ (pc c y P m j v).first ∨ (pc c y P m j v).last ≤ (pc c y P m i (.sweep a t u)).first := by
      unfold MosaicPiece.Separate at hS
      rw [pc_request, pc_request] at hS
      cases v <;> simp only [MosaicRequest.isJump, reduceCtorEq] at hv <;>
        simpa only [MosaicRequest.isJump, Bool.false_eq_true, false_and, or_false] using hS ha.symm
    refine Set.disjoint_left.2 fun f h h' => ?_
    obtain ⟨l, h1, h2, h3⟩ := sweep_own hd P _ m i _ _ h
    refine Set.disjoint_left.1 (at_disj hd (show l ≠ (pc c y P m j v).first from ?_)) h3 (hch h')
    rintro rfl
    have h1 : (pc c y P m i (.sweep a t u)).first ≤ (pc c y P m j v).first := h1
    have h2 : (pc c y P m j v).first < (pc c y P m i (.sweep a t u)).last := h2
    omega
  | terminal a t =>
    have hS := L.sep i _ j v hi hj (by rintro rfl; cases hi.symm.trans hj; cases hv)
    have hS2 : (pc c y P m j v).last ≤ (pc c y P m i (.terminal a t)).first := by
      unfold MosaicPiece.Separate at hS
      rw [pc_request, pc_request] at hS
      cases v <;> simp only [MosaicRequest.isJump, reduceCtorEq] at hv <;> exact hS ha
    have h3 : (pc c y P m j v).first < (pc c y P m i (.terminal a t)).first := by omega
    exact ((at_st hd h3).mono hch (stop_own hd P _ m i t)).symm
  | _ => exact (hjr rfl).elim

/-- **Two pieces have nothing in common.** -/
theorem apart {i r j s} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (hij : i ≠ j) :
    Disjoint (stuff (pc c y P m i r)) (stuff (pc c y P m j s)) := by
  obtain ⟨R1, ⟨R2, R3⟩, -⟩ := L.root_apart
  have cen : ∀ {i r j s}, (rq c)[i]? = some r → (rq c)[j]? = some s → IsCentral r → ¬ IsCentral s →
      Disjoint (stuff (pc c y P m i r)) (stuff (pc c y P m j s)) := by
    rintro i _ j s hi hj ⟨t, u, rfl⟩ hs
    have h1 := central_stuff (L.valid i _ hi)
    have h2 := L.in_name hj hs
    rcases under_root s.address with h | h
    · exact R2.mono h1 (h2.trans (L.under_darts h (address_mem hj)))
    · exact R3.mono h1 (h2.trans (L.under_darts h (address_mem hj)))
  by_cases hr : IsCentral r <;> by_cases hs : IsCentral s
  · obtain ⟨t, u, rfl⟩ := hr
    obtain ⟨t', u', rfl⟩ := hs
    have hS : (pc c y P m i (.central t u)).outerStop ≤ (pc c y P m j (.central t' u')).outerStart ∨
      (pc c y P m j (.central t' u')).outerStop ≤ (pc c y P m i (.central t u)).outerStart := L.sep i _ j _ hi hj hij
    refine Set.disjoint_left.2 fun d h h' => ?_
    rcases stuff_cases h with g | ⟨f, rfl, g⟩
    · exact g
    rcases stuff_cases h' with g' | ⟨f', hf', g'⟩
    · exact g'
    cases hf'
    obtain ⟨o, a1, a2, a3, a4⟩ := central_letter (show _ ∈ (centralPanel y).slice (pc c y P m i (.central t u)).outerStart (pc c y P m i (.central t u)).outerStop from g)
      (show _ ∈ (centralPanel y).slice (pc c y P m j (.central t' u')).outerStart (pc c y P m j (.central t' u')).outerStop from g')
    omega
  · exact cen hi hj hr hs
  · exact (cen hj hi hs hr).symm
  have h1 := L.in_name hi hr
  have h2 := L.in_name hj hs
  have m1 := address_mem hi
  have m2 := address_mem hj
  rcases two_callers r.address s.address with h | ⟨v, h⟩ | ⟨v, h⟩ | ⟨d, v, v', hv, h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact L.same_caller hi hj hij hr hs h
  · exact (L.kid_free hi hr (up_mem h m2)).mono_right (h2.trans (L.under_darts h m2))
  · exact ((L.kid_free hj hs (up_mem h m1)).mono_right (h1.trans (L.under_darts h m1))).symm
  · exact (L.kids_apart hv (up_mem h m1) (up_mem h' m2)).mono (h1.trans (L.under_darts h m1)) (h2.trans (L.under_darts h' m2))
  · exact R1.mono (h1.trans (L.under_darts h m1)) (h2.trans (L.under_darts h' m2))
  · exact R1.symm.mono (h1.trans (L.under_darts h m1)) (h2.trans (L.under_darts h' m2))

/-- **Different names, different disks.** -/
theorem keys {a b : S12.Address} (ha : a ∈ callers c) (hb : b ∈ callers c) (hab : a ≠ b) : KeyNe y a b := by
  obtain ⟨R1, -⟩ := L.root_apart
  have low : ∀ {a b v}, a ∈ callers c → b ∈ callers c → Under (child a v) b → KeyNe y a b := by
    intro a b v ha hb h
    obtain ⟨d, hd⟩ := L.caller ha
    obtain ⟨i, r, e, -, -, -, -, he, hn, -⟩ := L.birth (up_mem h hb)
    exact keyNe_of_misses (child_misses hd he) (hn ▸ L.under_darts h hb)
  rcases two_callers a b with h | ⟨v, h⟩ | ⟨v, h⟩ | ⟨d, v, v', hv, h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact (hab h).elim
  · exact low ha hb h
  · exact (low hb ha h).symm
  · exact keyNe_of_disjoint (L.live a ha) ((L.kids_apart hv (up_mem h ha) (up_mem h' hb)).mono (L.under_darts h ha) (L.under_darts h' hb))
  · exact keyNe_of_disjoint (L.live a ha) (R1.mono (L.under_darts h ha) (L.under_darts h' hb))
  · exact keyNe_of_disjoint (L.live a ha) (R1.symm.mono (L.under_darts h ha) (L.under_darts h' hb))

end Lay
end CriticalFK.P1983
