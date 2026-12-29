import CriticalFK.P2069Defs
import CriticalFK.P551Stabilizes

/-! P2069: from the relations between the two sequences of stages to `P1995.Settled`. The chart of y is stable by `P964.Gap3_of` and `P965.Gap4_of`; ports, rows and numbers of branches are then compared at
one late stage. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2069
open I01 P1995

/-! ## Lists of the same form -/

section Form
variable {h h' : ℕ}

theorem kinds_of (hf : SameForm (mosaicRequests h) (mosaicRequests h')) (i : ℕ) : (mosaicRequests h')[i]?.map MosaicRequest.isChunk = (mosaicRequests h)[i]?.map MosaicRequest.isChunk ∧
    (mosaicRequests h')[i]?.map MosaicRequest.isSweep = (mosaicRequests h)[i]?.map MosaicRequest.isSweep ∧ retainedTerminal h' i = retainedTerminal h i := by
  unfold retainedTerminal
  cases e : (mosaicRequests h)[i]? with
  | none =>
    have : (mosaicRequests h')[i]? = none := by rw [List.getElem?_eq_none_iff] at e ⊢; rw [hf.length]; exact e
    simp [this]
  | some r =>
    have hl : i < (mosaicRequests h').length := by rw [hf.length]; exact (List.getElem?_eq_some_iff.1 e).1
    have e' := List.getElem?_eq_getElem hl
    have hs := (hf.form i _ _ e e').1
    generalize (mosaicRequests h')[i] = r' at e' hs
    rw [e']
    cases r <;> cases r' <;> simp_all [SameRequest, MosaicRequest.isChunk, MosaicRequest.isSweep]

theorem rank_of {q q' : MosaicRequests} (f : MosaicRequest → Bool) (hk : ∀ i : ℕ, (q'[i]? : Option MosaicRequest).map f = (q[i]? : Option MosaicRequest).map f) (i : ℕ) : ((q'.take i).filter f).length = ((q.take i).filter f).length := by
  have hm : q'.map f = q.map f := List.ext_getElem? fun i => by rw [List.getElem?_map, List.getElem?_map]; exact hk i
  have key : ∀ l : MosaicRequests, (l.filter f).length = ((l.map f).filter id).length := fun l => by simp [List.filter_map]
  rw [key, key, List.map_take, List.map_take, hm]

theorem piece_rows (hf : SameForm (mosaicRequests h) (mosaicRequests h')) (i : ℕ) : pieceRows h' i = pieceRows h i := by
  obtain ⟨h1,h2,h3⟩ := kinds_of hf i
  have r1 := rank_of MosaicRequest.isChunk (fun i => (kinds_of hf i).1) i
  have r2 := rank_of MosaicRequest.isSweep (fun i => (kinds_of hf i).2.1) i
  unfold pieceRows chunkRank sweepRank
  rw [r1,r2,h3]
  cases e : (mosaicRequests h)[i]? <;> cases e' : (mosaicRequests h')[i]? <;> simp_all

theorem chart_ports (hf : SameForm (mosaicRequests h) (mosaicRequests h')) (b : Bool) : chartPorts h' b = chartPorts h b := by
  unfold chartPorts; rw [hf.length]
end Form

/-! ## Comparison of two late charts -/

/-- The transports between the ports in L have the same orientation and as many branches. -/
def Same (L : List BoundaryPort) (S S' : Stage) : Prop := ∀ i k i' k', (i,true,k) ∈ L → (i',false,k') ∈ L → (S'.carry i k i' k').1 = (S.carry i k i' k').1 ∧ (S'.carry i k i' k').2.length = (S.carry i k i' k').2.length

theorem same_rows {S S' : Stage} (hf : SameForm (mosaicRequests S.h) (mosaicRequests S'.h)) {g : List ℕ} {L : List BoundaryPort} (hc : Same L S S')
    (hL : ∀ s, s ∈ g.flatMap (piecePorts · true) ∨ s ∈ g.flatMap (piecePorts · false) → s ∈ L) :
    (g.flatMap (pieceRows S'.h) ++ transportRows S'.x S'.P S'.h S'.m g).dedup = (g.flatMap (pieceRows S.h) ++ transportRows S.x S.P S.h S.m g).dedup := by
  have h1 : pieceRows S'.h = pieceRows S.h := funext (piece_rows hf)
  have h2 : transportRows S'.x S'.P S'.h S'.m g = transportRows S.x S.P S.h S.m g := by
    rw [P965.rows_read, P965.rows_read]
    refine congrArg List.flatten (List.map_congr_left fun s hs => congrArg List.flatten (List.map_congr_left fun t ht => ?_))
    have ms := hL s (.inl hs)
    have mt := hL t (.inr ht)
    obtain ⟨i,k,rfl⟩ := P965.output_port hs
    obtain ⟨i',k',rfl⟩ := P965.input_port ht
    obtain ⟨e1,e2⟩ := hc i k i' k' ms mt
    unfold Stage.carry at e1 e2
    unfold P965.rowsOf
    rw [e1,e2]
  rw [h1,h2]

theorem same_branches {S S' : Stage} (hf : SameForm (mosaicRequests S.h) (mosaicRequests S'.h)) {L : List BoundaryPort} (hc : Same L S S')
    (hL : ∀ s, s ∈ chartPorts S.h true ∨ s ∈ chartPorts S.h false → s ∈ L) (g : List (List ℕ)) :
    (finiteChartCode S'.x S'.P S'.h S'.m g).transports.map List.length = (finiteChartCode S.x S.P S.h S.m g).transports.map List.length := by
  simp only [finiteChartCode, List.map_flatMap, List.map_map]
  rw [chart_ports hf true, chart_ports hf false, List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun s hs => List.map_congr_left fun t ht => ?_)
  have ms := hL s (.inl hs)
  have mt := hL t (.inr ht)
  obtain ⟨i,k,rfl⟩ := P965.output_port (g := List.range (mosaicRequests S.h).length) hs
  obtain ⟨i',k',rfl⟩ := P965.input_port (g := List.range (mosaicRequests S.h).length) ht
  exact (hc i k i' k' ms mt).2

/-! ## The chart of y -/

section Settle
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}

/-- What is used of a typical point of y. -/
def Typical (y : RawSurfaceData Ω') (p : Ω' × MosaicMarks) : Prop := ∀ h, (eventuallyAdmissible y.primary p.1 h p.2 → ∃ k, ∀ᶠ j in atTop, chartMarkKeys (y.primary.finite j p.1) h = k) ∧
  ∀ groups, (eventuallyAdmissible y.primary p.1 h p.2 ∧ ∃ t, ∀ᶠ j in atTop, P551.boundaryType (finiteChartCode (y.primary.finite j p.1) (y.primary.scale j) h p.2 groups) = t) ∨
    ∀ᶠ j in atTop, ¬ finiteMosaicAdmissible (y.primary.finite j p.1) (y.primary.scale j) h p.2

theorem typical_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) {κ : SurfaceKind} (hy : IsSurface κ y) : ∀ᵐ p ∂y.primary.law.prod mosaicMarkLaw, Typical y p := by
  obtain ⟨h1,h2⟩ := P1821.parts hy
  refine ae_all_iff.2 fun h => ?_
  filter_upwards [P964.Gap3_of hT hF Ω' _ h1 h2 h, ae_all_iff.2 fun g : List (List ℕ) => P965.Gap4_of hT hF Ω' _ h1 h2 h g] with p a b
  exact ⟨a,b⟩

/-- An admissible chart at a typical point has a stable code, for any grouping of its pieces. -/
theorem code_of {p : Ω' × MosaicMarks} (hp : Typical y p) {h : ℕ} (ha : eventuallyAdmissible y.primary p.1 h p.2) (groups : List (List ℕ)) :
    ∃ c : FiniteChartCode, c.key.requests = h ∧ c.groups = groups ∧ (∃ bound, p ∈ stableChartEvent y.primary c bound) ∧
      ∀ᶠ j in atTop, finiteChartCode (y.primary.finite j p.1) (y.primary.scale j) h p.2 groups = c := by
  obtain ⟨k,hk⟩ := (hp h).1 ha
  rcases (hp h).2 groups with ⟨-,t,ht⟩ | hn
  swap
  · obtain ⟨j,h1,h2⟩ := (Eventually.and ha hn).exists
    exact absurd h1 h2
  obtain ⟨j₀,hj₀⟩ := (hk.and ht).exists
  have hc : ∀ᶠ j in atTop, finiteChartCode (y.primary.finite j p.1) (y.primary.scale j) h p.2 groups = finiteChartCode (y.primary.finite j₀ p.1) (y.primary.scale j₀) h p.2 groups := by
    filter_upwards [hk,ht] with j h1 h2
    exact P551.code_eq_of_parts (h1.trans hj₀.1.symm) (h2.trans hj₀.2.symm)
  refine ⟨_,rfl,rfl,⟨p.2.2.sum,?_⟩,hc⟩
  filter_upwards [ha,hc] with j h1 h2
  exact ⟨⟨h1.1,fun i hi => List.single_le_sum (fun _ _ => Nat.zero_le _) i hi⟩,h1,h2⟩

/-- **The code of y**, from the relations between the stages. -/
theorem settled_of {c : FiniteChartCode} {p : Ω × MosaicMarks} {p' : Ω' × MosaicMarks} {h' bound : ℕ} (hc : p ∈ stableChartEvent x.primary c bound) (hp : Typical y p')
    (hf : SameForm (mosaicRequests c.key.requests) (mosaicRequests h')) (h1 : Walk (stages x c.key.requests p) (stages y h' p')) (h2 : Adm (stages x c.key.requests p) (stages y h' p'))
    (h3 : Ports (stages x c.key.requests p) (stages y h' p')) (h4 : Carry MosaicRequest.isSweep (stages x c.key.requests p) (stages y h' p'))
    (h5 : Carry MosaicRequest.isChunk (stages x c.key.requests p) (stages y h' p')) : ∃ c', Settled x y c h' c' p p' := by
  obtain ⟨c',r1,r2,r3,r4⟩ := code_of hp (h := h') h2 c.groups
  have hs : ∀ i k i' k', ∀ᶠ j in atTop, ((stages y h' p' j).carry i k i' k').1 = ((stages x c.key.requests p j).carry i k i' k').1 ∧
      ((stages y h' p' j).carry i k i' k').2.length = ((stages x c.key.requests p j).carry i k i' k').2.length := by
    intro i k i' k'
    filter_upwards [h4 i k i' k',h5 i k i' k'] with j a b
    cases e : (mosaicRequests c.key.requests)[i]? with
    | none =>
      have e' : (mosaicRequests h')[i]? = none := by rw [List.getElem?_eq_none_iff] at e ⊢; rw [hf.length]; exact e
      have q : (stages x c.key.requests p j).carry i k i' k' = (false,[]) := P965.quiet_read (P965.quiet_port fun r hr => by
        rw [show (mosaicRequests c.key.requests)[i]? = some r from hr] at e; cases e)
      have q' : (stages y h' p' j).carry i k i' k' = (false,[]) := P965.quiet_read (P965.quiet_port fun r hr => by
        rw [show (mosaicRequests h')[i]? = some r from hr] at e'; cases e')
      rw [q,q']; exact ⟨rfl,rfl⟩
    | some r =>
      by_cases k1 : r.isSweep = true
      · exact a r e k1
      by_cases k2 : r.isChunk = true
      · exact b r e k2
      obtain ⟨u1,u2,-⟩ := kinds_of hf i
      rw [e] at u1 u2
      have q : (stages x c.key.requests p j).carry i k i' k' = (false,[]) := P965.quiet_read (P965.quiet_port fun r' hr => by
        rw [show (mosaicRequests c.key.requests)[i]? = some r' from hr] at e
        cases e; exact ⟨by simpa using k1,by simpa using k2⟩)
      have q' : (stages y h' p' j).carry i k i' k' = (false,[]) := P965.quiet_read (P965.quiet_port fun r' hr => by
        rw [show (mosaicRequests h')[i]? = some r' from hr] at u1 u2
        simp only [Option.map_some, Option.some.injEq] at u1 u2
        exact ⟨by rw [u2]; simpa using k1,by rw [u1]; simpa using k2⟩)
      rw [q,q']; exact ⟨rfl,rfl⟩
  obtain ⟨L,hL⟩ : ∃ L : List BoundaryPort, L = chartPorts c.key.requests true ++ chartPorts c.key.requests false ++
      c.groups.flatMap fun g => g.flatMap (piecePorts · true) ++ g.flatMap (piecePorts · false) := ⟨_,rfl⟩
  have hS : ∀ᶠ j in atTop, Same L (stages x c.key.requests p j) (stages y h' p' j) := by
    have fin : ({s | s ∈ L} : Set BoundaryPort).Finite := L.finite_toSet
    have := (Filter.eventually_all_finite fin).2 fun s _ => (Filter.eventually_all_finite fin).2 fun t _ => hs s.1 s.2.2 t.1 t.2.2
    filter_upwards [this] with j hj i k i' k' m1 m2
    exact hj _ m1 _ m2
  refine ⟨c',r1,r2,?_,?_,?_,r3,?_⟩
  · obtain ⟨j,a,b,d⟩ := (hc.and (r4.and h3)).exists
    exact ((congrArg FiniteChartCode.ports b).symm.trans d).trans (congrArg FiniteChartCode.ports a.2.2)
  · obtain ⟨j,a,b,d⟩ := (hc.and (r4.and hS)).exists
    refine (congrArg FiniteChartCode.rows b).symm.trans (Eq.trans ?_ (congrArg FiniteChartCode.rows a.2.2))
    refine List.map_congr_left fun g hg => same_rows (S := stages x c.key.requests p j) (S' := stages y h' p' j) hf d fun s hs => ?_
    rw [hL]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g,hg,List.mem_append.2 hs⟩)
  · obtain ⟨j,a,b,d⟩ := (hc.and (r4.and hS)).exists
    refine (congrArg (fun q : FiniteChartCode => q.transports.map List.length) b).symm.trans (Eq.trans ?_ (congrArg (fun q : FiniteChartCode => q.transports.map List.length) a.2.2))
    refine same_branches (S := stages x c.key.requests p j) (S' := stages y h' p' j) hf d (fun s hs => ?_) c.groups
    rw [hL]
    exact List.mem_append_left _ (List.mem_append.2 hs)
  · subst r1
    exact h1.mono fun j w => ⟨w.order,w.ring,w.side,w.born,w.fresh⟩

end Settle
end CriticalFK.P2069
