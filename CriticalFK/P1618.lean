import CriticalFK.P1618Code

/-! P1618: `P1158.Gap7`. The chart code and the holes stay when the disk at l is replaced. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1618
open I01 P594 S03 S08 P656 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {φ : Equiv.Perm ℕ}

/-- A set of darts of x and a set of darts of x' correspond. -/
structure SetLift (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (S : Set (Sd x)) (S' : Set (Sd x')) : Prop where
  mem : ∀ a a', ρ a a' → (a ∈ S ↔ a' ∈ S')
  sub : rg D ⊆ S → rg D' ⊆ S'

theorem DiskLift.touch {E : ED x} {E' : ED x'} (h : DiskLift D D' ρ E E') {a} (h1 : a ∈ rg D) (h2 : a ∈ rg E) :
    rg D ⊆ rg E ∧ rg D' ⊆ rg E' := by
  rcases h.cases with ⟨h3, -⟩ | ⟨h3, h4, -⟩
  · exact absurd h1 (disjoint_left.1 h3 h2)
  · exact ⟨h3, h4⟩

theorem nonempty (h : Outside x x' D D' ρ) : ∃ a, a ∈ rg D := by
  obtain ⟨b, -⟩ := P490.bd_exists D.filling.2 h.pos 0
  exact ⟨_, b, rfl⟩

/-- The darts of a piece correspond. -/
theorem owned_lift (h : Outside x x' D D' ρ) {p : MosaicPiece x} {p' : MosaicPiece x'}
    (hp : PieceLift D D' ρ φ p p') : SetLift D D' ρ p.ownedDarts p'.ownedDarts := by
  obtain ⟨u, hu⟩ := nonempty h
  obtain ⟨h1, -, -, -, h5, h6, h7, -, -⟩ := hp
  have ev1 : ∀ e ∈ p.events, ∃ e' ∈ p'.events, EventLift D D' ρ e e' := fun e he => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
    have := P659.forall₂_get h7 i
    rw [hi] at this
    cases hi' : p'.events[i]? with
    | none => rw [hi'] at this; cases this
    | some e' => rw [hi'] at this; cases this with | some hh => exact ⟨e', List.mem_of_getElem? hi', hh⟩
  have ev2 : ∀ e' ∈ p'.events, ∃ e ∈ p.events, EventLift D D' ρ e e' := fun e' he => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
    have := P659.forall₂_get h7 i
    rw [hi] at this
    cases hi' : p.events[i]? with
    | none => rw [hi'] at this; cases this
    | some e => rw [hi'] at this; cases this with | some hh => exact ⟨e, List.mem_of_getElem? hi', hh⟩
  unfold MosaicPiece.ownedDarts
  rw [h1]
  cases hq : p.request with
  | fresh | face | chunk | central => exact ⟨fun _ _ _ => Iff.rfl, fun hs => absurd (hs hu) (notMem_empty _)⟩
  | terminal b t =>
    dsimp only
    cases ha : p.after <;> cases ha' : p'.after <;> rw [ha, ha'] at h6 <;> cases h6
    · exact ⟨fun _ _ _ => Iff.rfl, fun hs => absurd (hs hu) (notMem_empty _)⟩
    rename_i hw
    exact ⟨hw.disk.mem, fun hs => (DiskLift.touch hw.disk hu (hs hu)).2⟩
  | sweep b t s =>
    dsimp only
    refine ⟨fun a a' haa => ⟨?_, ?_⟩, fun hs => ?_⟩
    · rintro ⟨e, he, hm⟩
      obtain ⟨e', he', hl⟩ := ev1 e he
      exact ⟨e', he', (hl.child.mem _ _ haa).1 hm⟩
    · rintro ⟨e', he', hm⟩
      obtain ⟨e, he, hl⟩ := ev2 e' he'
      exact ⟨e, he, (hl.child.mem _ _ haa).2 hm⟩
    · obtain ⟨e, he, hm⟩ := hs hu
      obtain ⟨e', he', hl⟩ := ev1 e he
      exact fun d hd => ⟨e', he', (DiskLift.touch hl.child hu hm).2 hd⟩
  | bridge b ε =>
    dsimp only
    refine ⟨fun a a' haa => and_congr ?_ ⟨fun hh e' he' => ?_, fun hh e he => ?_⟩, fun hs d hd => ⟨?_, fun e' he' => ?_⟩⟩
    · cases hb : p.before <;> cases hb' : p'.before <;> rw [hb, hb'] at h5 <;> cases h5
      · simp
      rename_i hz
      simpa using hz.disk.mem _ _ haa
    · obtain ⟨e, he, hl⟩ := ev2 e' he'
      exact ⟨fun hm => (hh e he).1 ((hl.child.mem _ _ haa).2 hm), fun hm => (hh e he).2 ((hl.after.mem _ _ haa).2 hm)⟩
    · obtain ⟨e', he', hl⟩ := ev1 e he
      exact ⟨fun hm => (hh e' he').1 ((hl.child.mem _ _ haa).1 hm), fun hm => (hh e' he').2 ((hl.after.mem _ _ haa).1 hm)⟩
    · obtain ⟨⟨z, hz, hm⟩, -⟩ := hs hu
      cases hb' : p'.before with
      | none => rw [hz, hb'] at h5; cases h5
      | some z' =>
        rw [hz, hb'] at h5
        cases h5 with
        | some h5 => exact ⟨z', rfl, (DiskLift.touch h5.disk hu hm).2 hd⟩
    · obtain ⟨e, he, hl⟩ := ev2 e' he'
      have h0 := (hs hu).2 e he
      have off : ∀ {E : ED x} {E' : ED x'}, DiskLift D D' ρ E E' → u ∉ rg E → d ∉ rg E' := by
        intro E E' hE hn hm
        rcases hE.cases with ⟨-, h3, -⟩ | ⟨h3, -⟩
        · exact disjoint_left.1 h3 hm hd
        · exact hn (h3 hu)
      exact ⟨off hl.child h0.1, off hl.after h0.2⟩

/-- A disk in a set of darts. -/
theorem inside (h : Outside x x' D D' ρ) {E : ED x} {E' : ED x'} (hE : DiskLift D D' ρ E E') {S S'}
    (hS : SetLift D D' ρ S S') (hs : rg E ⊆ S) : rg E' ⊆ S' := by
  intro d hd
  by_cases hi : d ∈ Inner D'
  · have hd' : d ∈ rg D' := by obtain ⟨b, hb, -⟩ := hi; exact ⟨b, hb⟩
    rcases hE.cases with ⟨-, h3, -⟩ | ⟨h3, -⟩
    · exact (disjoint_left.1 h3 hd hd').elim
    · exact hS.sub (h3.trans hs) hd'
  · obtain ⟨a, ha⟩ := (h.right d).2 hi
    exact (hS.mem a d ha).1 (hs ((hE.mem a d ha).2 hd))

/-- A caller which does not lie in a disk. -/
theorem outside (h : Outside x x' D D' ρ) {E F : ED x} {E' F' : ED x'} (hE : DiskLift D D' ρ E E')
    (hF : DiskLift D D' ρ F F') (hs : ¬ rg E ⊆ rg F) : ¬ rg E' ⊆ rg F' := by
  intro hh
  obtain ⟨a, ha, hn⟩ := not_subset.1 hs
  by_cases hi : a ∈ Inner D
  · have hd : a ∈ rg D := by obtain ⟨b, hb, -⟩ := hi; exact ⟨b, hb⟩
    have h1 := (DiskLift.touch hE hd ha).2.trans hh
    rcases hF.cases with ⟨-, h3, -⟩ | ⟨h3, -⟩
    · obtain ⟨v, hv⟩ := nonempty h.symm
      exact disjoint_left.1 h3 (h1 hv) hv
    · exact hn (h3 hd)
  · obtain ⟨a', ha'⟩ := (h.left a).2 hi
    exact hn ((hF.mem a a' ha').2 (hh ((hE.mem a a' ha').1 ha)))

/-- A valid piece has a caller. -/
theorem before_caller {P : ℝ} {all : MosaicRequests} {m : MosaicMarks} {i : ℕ} {q : MosaicRequest}
    (h : (readMosaicPiece x P all m i q).before.isSome) : ∃ e, mosaicCaller x q.address = some e := by
  cases hc : mosaicCaller x q.address with
  | some e => exact ⟨e, rfl⟩
  | none =>
    exfalso
    have hs : ∀ j, mosaicState x q.address j = none := fun j => by simp [mosaicState, hc]
    cases q with
    | fresh | sweep | terminal | central =>
      simp only [readMosaicPiece] at h
      rw [hs] at h; cases h
    | bridge | face | chunk =>
      simp only [readMosaicPiece] at h
      split at h
      · cases h
      · dsimp only at h
        rw [hs] at h; cases h

section
variable {c : FiniteChartCode} {bound : ℕ} {P : ℝ} {l : S12.Address} {m : MosaicMarks}

theorem holes (h : Outside x x' D D' ρ) (hR : ∀ q ∈ mosaicRequests c.key.requests, ∃ e e', Ready D D' ρ q.address e e')
    (hp : ∀ i : ℕ, Option.Rel (PieceLift D D' ρ φ) (finiteMosaicPieces x P c.key.requests m)[i]?
      (finiteMosaicPieces x' P c.key.requests m)[i]?) {a : S12.Address} {d d'} (hd : finiteCaller x a = some d)
    (hd' : finiteCaller x' a = some d') (hE : DiskLift D D' ρ d.disk d'.disk) (hcut : Cut x a ↔ Cut x' a)
    (hh : P1158.IsHole c P a (x,m)) : P1158.IsHole c P a (x',m) := by
  obtain ⟨h1, d0, h2, h3, i, p, h4, h5, h6⟩ := hh
  obtain rfl := Option.some.inj (hd.symm.trans h2)
  refine ⟨hcut.1 h1, d', hd', fun q hq e' he' => ?_, ?_⟩
  · obtain ⟨e, e₁, R⟩ := hR q hq
    obtain rfl := Option.some.inj (R.there.symm.trans he')
    exact outside h R.pair.lift.disk hE (h3 q hq e R.here)
  · have hpi := hp i
    rw [h4] at hpi
    cases h7 : (finiteMosaicPieces x' P c.key.requests m)[i]? with
    | none => rw [h7] at hpi; cases hpi
    | some p' =>
      rw [h7] at hpi
      cases hpi with
      | some hpi => exact ⟨i, p', h7, h5, inside h hE (owned_lift h hpi) h6⟩

end

theorem Gap7_of : CriticalFK.P1158.Gap7 := by
  intro c bound P l m x x' D D' ρ hP h ht hl hf hm _
  obtain ⟨⟨-, hadm, hcode⟩, hhole⟩ := hm
  have hcut : Cut x l := hhole.1
  obtain ⟨φ, hφ⟩ := h.names
  obtain ⟨d, hd, hdc⟩ := id hl
  have hrg : rg d.disk = rg D := P1615.core_rg hdc
  -- the callers of the requests
  have hE : ∀ q ∈ mosaicRequests c.key.requests, ∃ e e', Ready D D' ρ q.address e e' ∧ ¬ rg e.disk ⊆ rg D := by
    intro q hq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq
    have hv := hadm.2.1 (readMosaicPiece x P (mosaicRequests c.key.requests) m i q) (by
      have h0 : (finiteMosaicPieces x P c.key.requests m)[i]? =
          some (readMosaicPiece x P (mosaicRequests c.key.requests) m i q) := by simp [finiteMosaicPieces, hi]
      exact List.mem_of_getElem? h0)
    obtain ⟨e, he⟩ := before_caller hv.2.1
    obtain ⟨-, d0, h2, h3, -⟩ := hhole
    obtain rfl := Option.some.inj (hd.symm.trans h2)
    have hn := h3 q hq e he
    change ¬ rg e.disk ⊆ rg d.disk at hn
    rw [hrg] at hn
    obtain ⟨e', R⟩ := ready h ht hl hcut he hn
    exact ⟨e, e', R, hn⟩
  -- the pieces
  have hp : ∀ i : ℕ, Option.Rel (PieceLift D D' ρ φ) (finiteMosaicPieces x P c.key.requests m)[i]?
      (finiteMosaicPieces x' P c.key.requests m)[i]? := by
    intro i
    unfold finiteMosaicPieces
    simp only [List.getElem?_map, List.getElem?_zipIdx]
    cases hq : (mosaicRequests c.key.requests)[i]? with
    | none => exact .none
    | some q =>
      obtain ⟨e, e', R, -⟩ := hE q (List.mem_of_getElem? hq)
      exact .some (piece_lift h ht hφ hl (blue_eq h ht hl hcut) P _ m _ rfl R)
  -- the code
  have hk : chartKey x' c.key.requests = chartKey x c.key.requests := by
    unfold chartKey chartMarkKeys
    congr 2
    refine List.flatMap_congr fun q hq => ?_
    obtain ⟨e, e', R, hn⟩ := hE q hq
    have := congrArg₂ (fun b (t : Option ℕ) => (b,0) :: (t.map fun j => (b,j+1)).toList)
      (birth_eq h ht hφ hl hcut R hn) (target_index ht hφ R)
    have : callerMarkKeys x' q.address = callerMarkKeys x q.address := this
    split
    · rfl
    · rfl
    · exact this
  have hi : ∀ q, chartInterface x' P c.key.requests m q = lift φ (chartInterface x P c.key.requests m q) := by
    intro q
    have hq := hp q.1
    unfold chartInterface
    cases h1 : (finiteMosaicPieces x P c.key.requests m)[q.1]? <;>
      cases h2 : (finiteMosaicPieces x' P c.key.requests m)[q.1]? <;> rw [h1, h2] at hq <;> cases hq
    · rfl
    rename_i hq
    dsimp only
    rw [hq.outputs hφ, hq.inputs hφ, ← apply_ite (List.map (lift φ)), List.getElem?_map]
    cases (if q.2.1 = true then _ else _ : List (List (ℕ × ℕ)))[q.2.2]? <;> rfl
  have hR := fun q hq => (hE q hq).imp fun e he => he.imp fun e' he => he.1
  refine ⟨(code_eq c.groups hk hi).trans hcode, ?_, fun a ha hh => ?_⟩
  · obtain ⟨hr, hc⟩ := hf.callers l fun _ => rfl
    rw [hd] at hr
    cases hd' : finiteCaller x' l with
    | none => rw [hd'] at hr; cases hr
    | some d' =>
      rw [hd'] at hr
      cases hr with
      | some hr => exact holes h hR hp hd hd' hr.disk hc hhole
  · obtain ⟨hr, hc⟩ := hf.callers a fun h => absurd h ha
    obtain ⟨-, u, hu, -⟩ := id hh
    change finiteCaller x a = some u at hu
    rw [hu] at hr
    cases hu' : finiteCaller x' a with
    | none => rw [hu'] at hr; cases hr
    | some u' =>
      rw [hu'] at hr
      cases hr with
      | some hr => exact holes h hR hp hu hu' hr.disk hc hh

end CriticalFK.P1618

#print axioms CriticalFK.P1618.Gap7_of
