import CriticalFK.P1619Shape

/-! P1619: all integers of a chart, and its axes, are the same in both maps. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1619
open I01 P594 S03 P656 P1158 P1616

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {φ : Equiv.Perm ℕ}

theorem mosaic_append (a b : List ℕ) : ∀ g : FC x, descendMosaicCaller x g (a ++ b) =
    (descendMosaicCaller x g a).bind fun d => descendMosaicCaller x d b := by
  induction a with
  | nil => intro g; rfl
  | cons i a ih =>
    intro g
    simp only [List.cons_append, descendMosaicCaller, bind, ih]
    cases Encodable.decode (α := Bool × ℚ × ℕ) i with
    | none => rfl
    | some q =>
      obtain ⟨f, q, r⟩ := q
      simp only [Option.bind_some]
      split_ifs
      · rfl
      · simp only [Option.bind_assoc]

theorem mosaic_sub (a : List ℕ) : ∀ {c d : FC x}, descendMosaicCaller x c a = some d → rg d.disk ⊆ rg c.disk := by
  induction a with
  | nil => rintro c d h; cases h; exact subset_rfl
  | cons i a ih =>
    intro c d hd
    simp only [descendMosaicCaller, bind, Option.bind_eq_some_iff] at hd
    obtain ⟨⟨f, q, r⟩, -, hd⟩ := hd
    split_ifs at hd
    simp only [Option.bind_eq_some_iff] at hd
    obtain ⟨j, -, e, he, hd⟩ := hd
    obtain ⟨i', hi'⟩ := det_child (List.mem_of_getElem? he)
    exact (ih hd).trans ((P913.children_split c).2 _ (List.mem_of_getElem? hi'))

theorem prefix_sub {a : S12.Address} {c : FC x} (h : mosaicCaller x a = some c) (j : ℕ) :
    a.take j = [] ∨ ∃ d, mosaicCaller x (a.take j) = some d ∧ rg c.disk ⊆ rg d.disk := by
  have key : ∀ (g : FC x) (b : List ℕ) (n : ℕ), descendMosaicCaller x g b = some c → ∃ d,
      descendMosaicCaller x g (b.take n) = some d ∧ rg c.disk ⊆ rg d.disk := by
    intro g b n h1
    rw [← List.take_append_drop n b, mosaic_append] at h1
    obtain ⟨d, hd, h1⟩ := Option.bind_eq_some_iff.1 h1
    exact ⟨d, hd, mosaic_sub _ h1⟩
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.1 h
  rcases a with _ | ⟨_ | i, a⟩ <;> rcases j with _ | j
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · obtain ⟨d, hd, hs⟩ := key _ a j h
    exact .inr ⟨d, Option.bind_eq_some_iff.2 ⟨pair, hp, hd⟩, hs⟩
  · exact .inl rfl
  · obtain ⟨d, hd, hs⟩ := key _ (i :: a) (j+1) h
    exact .inr ⟨d, Option.bind_eq_some_iff.2 ⟨pair, hp, hd⟩, hs⟩

/-- The hypotheses of `P1158.Gap8`. -/
structure Scene (c : FiniteChartCode) (P : ℝ) (l : S12.Address) (m : MosaicMarks) (x x' : PalmSample)
    (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) : Prop where
  out : Outside x x' D D' ρ
  tape : Tape x x' ρ
  disk : HoleDisk l x D
  fan : FanLift l x x' D D' ρ
  real : c.Realized x P m
  real' : c.Realized x' P m
  hole : P594.IsHole c P l (x,m)
  hole' : P594.IsHole c P l (x',m)

section scene
variable {c : FiniteChartCode} {P : ℝ} {l : S12.Address} {m : MosaicMarks} (S : Scene c P l m x x' D D' ρ)
include S

theorem Scene.pairs : (∃ p, embeddedCut (markedLoop x) = some p) ∧ ∃ p, embeddedCut (markedLoop x') = some p := by
  obtain ⟨-, d, hd, -⟩ := S.hole
  obtain ⟨-, d', hd', -⟩ := S.hole'
  obtain ⟨p, hp, -⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨p', hp', -⟩ := Option.bind_eq_some_iff.1 hd'
  exact ⟨⟨p, hp⟩, p', hp'⟩

/-- The requests start outside of D. -/
theorem Scene.callers {q : MosaicRequest} (hq : q ∈ mosaicRequests c.key.requests) :
    Option.Rel (Near D D' ρ) (mosaicCaller x q.address) (mosaicCaller x' q.address) := by
  obtain ⟨-, d, hd, h1, -⟩ := S.hole
  obtain ⟨-, d', hd', h1', -⟩ := S.hole'
  refine near_callers S.out S.fan (fun e he => ?_) fun e he => ?_
  · have hr : rg d.disk = rg D := S.disk.range hd
    rw [← hr]; exact h1 q hq e he
  · have hr : rg d'.disk = rg D' := S.fan.hole.range hd'
    rw [← hr]; exact h1' q hq e he

theorem Scene.root : Option.Rel (CallerLift D D' ρ) (mosaicCaller x []) (mosaicCaller x' []) :=
  (S.fan.callers [] fun h => (List.prefix_nil.1 h).symm).1

theorem Scene.palm : palmBlue x' = palmBlue x := by
  obtain ⟨⟨p, hp⟩, p', hp'⟩ := S.pairs
  have key : ∀ {y : PalmSample} {p}, embeddedCut (markedLoop y) = some p → p.1.filling.1 = palmBlue y := by
    intro y p hp
    unfold embeddedCut at hp
    simp only [bind, Option.bind_eq_some_iff] at hp
    obtain ⟨q, -, hp⟩ := hp
    split_ifs at hp
    cases hp; rfl
  have e1 : mosaicCaller x [] = some (freshCaller x.2.1 p.1 true) := Option.bind_eq_some_iff.2 ⟨p, hp, rfl⟩
  have e2 : mosaicCaller x' [] = some (freshCaller x'.2.1 p'.1 true) := Option.bind_eq_some_iff.2 ⟨p', hp', rfl⟩
  have h := S.root
  rw [e1, e2] at h
  cases h with
  | some h => exact (key hp').symm.trans (h.disk.per.trans (key hp))

theorem Scene.ring_head : shape (centralPanel x') = shape (centralPanel x) ∧ P2243.panelHead x' = P2243.panelHead x := by
  obtain ⟨⟨p, hp⟩, p', hp'⟩ := S.pairs
  refine central_shape S.out hp hp' ?_
  obtain ⟨d, hd, -⟩ := id S.disk
  have hr : rg d.disk = rg D := S.disk.range hd
  refine hr.symm.subset.trans ?_
  clear hr
  obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain rfl := Option.some.inj (hp.symm.trans hq)
  rcases l with _ | ⟨_ | i, l⟩
  · cases hd; exact subset_union_left
  · exact (P913.descend_subset (x := x.2.1) l hd).trans subset_union_right
  · exact (P913.descend_subset (x := x.2.1) (i :: l) hd).trans subset_union_left

theorem Scene.ring : shape (centralPanel x') = shape (centralPanel x) := S.ring_head.1

theorem Scene.pieces (hφ : ∀ i i', Lab ρ i i' → i' = φ i) : List.Forall₂ (Full D D' ρ φ)
    (finiteMosaicPieces x P c.key.requests m) (finiteMosaicPieces x' P c.key.requests m) := by
  unfold finiteMosaicPieces
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 ?_
  rintro ⟨q, i⟩ hq
  have ha := S.callers (List.fst_mem_of_mem_zipIdx hq)
  refine ⟨piece_lift hφ S.tape S.palm ha P _ m i, fun hc => panel_shape ?_ ha S.ring P _ m i⟩
  rwa [P873.read_request] at hc

/-- The births of the pools correspond. -/
theorem Scene.births {q : MosaicRequest} (hq : q ∈ mosaicRequests c.key.requests) :
    Option.Rel (CallerLift D D' ρ) (mosaicCaller x (poolBirth x q.address)) (mosaicCaller x' (poolBirth x q.address)) := by
  have h0 := S.callers hq
  unfold poolBirth
  cases hc : mosaicCaller x q.address with
  | none =>
    exact P659.option_rel_enrich h0 fun _ _ _ _ h => h.pair.lift
  | some e =>
    dsimp only
    generalize hj : Option.getD (List.find? _ _) _ = j
    obtain ⟨-, d, hd, h1, -⟩ := S.hole
    rcases prefix_sub hc j with h | ⟨g, hg, h⟩
    · rw [h]; exact S.root
    · have hn : ¬ rg g.disk ⊆ rg D := by
        intro hs
        have hr : rg d.disk = rg D := S.disk.range hd
        exact h1 q hq e hc ((h.trans hs).trans hr.symm.subset)
      obtain ⟨g', hg', hl, -⟩ := S.fan.mosaic _ g hg hn
      rw [hg, hg']; exact .some hl

theorem Scene.mark {a : BirthMark} (ha : a ∈ c.key.marks) : birthMarkValue x' a = birthMarkValue x a := by
  obtain ⟨φ, hφ⟩ := S.out.names
  have hk : c.key = chartKey x c.key.requests := (congrArg FiniteChartCode.key S.real.2).symm
  have hm : c.key.marks = chartMarkKeys x c.key.requests := congrArg SlotChartKey.marks hk
  rw [hm] at ha
  obtain ⟨q, hq, hb⟩ : ∃ q ∈ mosaicRequests c.key.requests, a.1 = poolBirth x q.address := by
    unfold chartMarkKeys at ha
    rw [List.mem_dedup, List.mem_flatMap] at ha
    obtain ⟨q, hq, ha⟩ := ha
    refine ⟨q, hq, ?_⟩
    have hk : a ∈ callerMarkKeys x q.address := by
      split at ha
      · simp at ha
      · simp at ha
      · exact ha
    unfold callerMarkKeys at hk
    rcases List.mem_cons.1 hk with rfl | hk
    · rfl
    · obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hk)
      rfl
  have h := S.births hq
  rw [← hb] at h
  obtain ⟨b, n⟩ := a
  unfold birthMarkValue
  dsimp only at h ⊢
  rcases rel_cases h with ⟨h1, h2⟩ | ⟨g, g', h1, h2, h⟩ <;> rw [h1, h2]
  cases n with
  | zero => exact congrArg _ h.source
  | succ j =>
    dsimp only
    rw [h.targetAt S.tape hφ, lab_map hφ h.rim]
    cases g.targetAt x.2.1 j with
    | none => rfl
    | some t => simp [P659.idxOf_map_perm]

theorem Scene.first {k : S12.CoordinateKey} (hk : ∀ b j, k ≠ .freshMark b j) :
    mosaicFirstValue x' P c.key.requests m k = mosaicFirstValue x P c.key.requests m k := by
  obtain ⟨φ, hφ⟩ := S.out.names
  have hp := S.pieces hφ
  cases k with
  | outer j =>
    have := rel_map_eq (chunk_lift hp j) (fun p => (p.outerCount : ℤ)) (fun p => (p.outerCount : ℤ)) fun _ _ h => by rw [outer_eq h.1]
    simp only [mosaicFirstValue, this]
  | bridge j =>
    have h1 : ((((finiteMosaicPieces x' P c.key.requests m)[j]?).bind (·.events.head?)).map (·.step) : Option F14.Step) =
        (((finiteMosaicPieces x P c.key.requests m)[j]?).bind (·.events.head?)).map (·.step) := by
      rcases rel_cases (P659.forall₂_get hp j) with ⟨h1, h2⟩ | ⟨p, p', h1, h2, h⟩ <;> rw [h1, h2]
      · rfl
      · exact head_eq h
    simp only [mosaicFirstValue, h1]
  | freshMark b j => exact absurd rfl (hk b j)
  | sweepLeft j =>
    have := rel_map_eq (sweep_lift hp j) (·.sideChange.1) (·.sideChange.1) fun _ _ h => by rw [change_eq h]
    simp only [mosaicFirstValue, this]
  | sweepRight j =>
    have := rel_map_eq (sweep_lift hp j) (·.sideChange.2) (·.sideChange.2) fun _ _ h => by rw [change_eq h]
    simp only [mosaicFirstValue, this]

theorem Scene.coordinates : chartCoordinates c.key x' P m = chartCoordinates c.key x P m := by
  obtain ⟨φ, hφ⟩ := S.out.names
  have hp := S.pieces hφ
  have h1 : ∀ i, mosaicOuter x' P c.key.requests m i = mosaicOuter x P c.key.requests m i := fun i => by
    unfold mosaicOuter
    rw [rel_map_eq (chunk_lift hp i) (fun p => (p.outerCount : ℤ)) (fun p => (p.outerCount : ℤ)) fun _ _ h => by rw [outer_eq h.1]]
  have h2 : ∀ i, mosaicInner x' P c.key.requests m i = mosaicInner x P c.key.requests m i := fun i => by
    unfold mosaicInner
    rw [rel_map_eq (chunk_lift hp i) (fun p => (p.innerCount : ℤ)) (fun p => (p.innerCount : ℤ)) fun _ _ h => by rw [inner_eq h.1 h.2]]
  have h3 : (mosaicCoordinates x' P c.key.requests m).e = (mosaicCoordinates x P c.key.requests m).e :=
    funext fun i => by simp only [mosaicCoordinates, h1, h2]
  have h4 : (mosaicCoordinates x' P c.key.requests m).elapsed = (mosaicCoordinates x P c.key.requests m).elapsed :=
    funext fun i => by
      simp only [mosaicCoordinates]
      rw [rel_map_eq (sweep_lift hp i) (fun p => p.last - p.first) (fun p => p.last - p.first) fun _ _ h => by
        rw [h.1.last, h.1.first]]
  have h5 : (chartCoordinates c.key x' P m).Y = (chartCoordinates c.key x P m).Y := funext fun i => by
    have hi : c.key.schema.first[i] ∈ c.key.schema.first := List.getElem_mem _
    simp only [chartCoordinates]
    generalize c.key.schema.first[i] = k at hi
    cases k with
    | freshMark b j =>
      simp only [SlotChartKey.schema, List.mem_append, List.mem_filter, Bool.false_eq_true, and_false, false_or,
        List.mem_map] at hi
      obtain ⟨a, ha, h⟩ := hi
      cases h
      simp only [Encodable.encodek, Option.getD_some]
      exact S.mark ha
    | _ => exact S.first (by intro b j h; cases h)
  unfold chartCoordinates at h5 ⊢
  simp only at h5
  rw [h5, h3, h4]

/-- The steps of a sweep, without its disks. -/
theorem Scene.steps (i : ℕ) : (actualSweep x' P c.key.requests m i).map Prod.fst =
    (actualSweep x P c.key.requests m i).map Prod.fst := by
  obtain ⟨φ, hφ⟩ := S.out.names
  unfold actualSweep
  rcases rel_cases (sweep_lift (S.pieces hφ) i) with ⟨h1, h2⟩ | ⟨p, p', h1, h2, h⟩ <;> rw [h1, h2]
  · rfl
  · simp only [Option.map_some, Option.getD_some, List.map_map]
    exact (P659.forall₂_map_eq h.1.events _ _ fun _ _ h => congrArg S08.forgetStep h.step).symm

theorem Scene.scales : finiteScales c x' P m = finiteScales c x P m := by
  unfold finiteScales
  simp only [S.coordinates, S.steps]

end scene

end CriticalFK.P1619
