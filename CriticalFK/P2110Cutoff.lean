import CriticalFK.P2110Small
import CriticalFK.P2110Count
import CriticalFK.P2110Stage

/-! P2110, part 6: a jump request whose disks converge to the cell of a caller has a positive cutoff. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open S08 I01 P1153 P1374
open P2036 (nd)
open P1995 (jumpOf jumpAt)
open P1587 (rawCore)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

theorem core_nonempty (S : P1860.Fit x ω) (a : S12.Address) : (P598.core .marks (surfaceInput x ω) a).Nonempty := by
  rw [P1587.core_eq]
  refine Nonempty.image _ ((Nonempty.mono (P1587.Fine.limit_subset S.sam.fine S.cells a)) ?_)
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ (fun k => ?_) (fun k => isClosed_closure.isCompact) fun k => isClosed_closure
  · intro k k'
    refine ⟨max k k',closure_mono ?_,closure_mono ?_⟩
    · exact iUnion₂_subset fun j hj => subset_biUnion_of_mem (u := fun j => finitePrimaryCell x.primary ω j a) (show j ≥ k from le_of_max_le_left hj)
    · exact iUnion₂_subset fun j hj => subset_biUnion_of_mem (u := fun j => finitePrimaryCell x.primary ω j a) (show j ≥ k' from le_of_max_le_right hj)
  · obtain ⟨j,⟨c,hc,-⟩,hj⟩ := ((S.sam.fine.full a).and (eventually_ge_atTop k)).exists
    obtain ⟨q,hq⟩ := P1374.cell_nonempty c.disk
    have hm : x.primary.placement ω j q ∈ finitePrimaryCell x.primary ω j a := by unfold finitePrimaryCell; rw [hc]; exact mem_image_of_mem _ hq
    exact Nonempty.closure ⟨_,mem_iUnion₂.2 ⟨j,hj,hm⟩⟩

/-- What is left of a caller at time 0 is more than a point. -/
theorem rest_big (S : P1860.Fit x ω) (hU : P1996.Unique (surfaceInput x ω)) (d : S12.Address) (h : ∀ z ∈ P598.rest .marks (surfaceInput x ω) d 0, ∀ z' ∈ P598.rest .marks (surfaceInput x ω) d 0, z = z') : False := by
  have F := P2066.facts_of S
  obtain ⟨n,l,τ,hb⟩ : ∃ n l τ, P598.BornAt (surfaceInput x ω) d n l τ := by
    obtain ⟨τ,h1,h2⟩ := F.tree.kid d 0
    obtain ⟨l,h3⟩ := F.born_of h1 h2
    exact ⟨0,l,τ,h3⟩
  obtain ⟨p,c,h1,-,-,h2,h3,-⟩ := id hb
  obtain ⟨s,s0,s1⟩ := exists_between h2
  obtain ⟨y,hy⟩ := core_nonempty S (P598.kid d n)
  have hs : y ∈ P598.rest .marks (surfaceInput x ω) d s := subset_closure (mem_iUnion₂.2 ⟨n,⟨l,τ,hb,s1⟩,hy⟩)
  have hsub : P598.rest .marks (surfaceInput x ω) d s ⊆ P598.rest .marks (surfaceInput x ω) d 0 := closure_mono (iUnion₂_subset fun n ⟨k,τ,a1,a2⟩ => subset_biUnion_of_mem (u := fun i => P598.core .marks (surfaceInput x ω) (P598.kid d i)) (show n ∈ {i | ∃ k τ, P598.BornAt (surfaceInput x ω) d i k τ ∧ 0 < τ} from ⟨k,τ,a1,zero_le.trans_lt a2⟩))
  have e : P598.rest .marks (surfaceInput x ω) d s = P598.rest .marks (surfaceInput x ω) d 0 := hsub.antisymm fun z hz => h z hz y (hsub hs) ▸ hs
  have := (hU.rest (d,s,0) (d,0,0) ⟨p,h1,(ENNReal.coe_lt_coe.2 s1).trans h3⟩ ⟨p,h1,(ENNReal.coe_lt_coe.2 h2).trans h3⟩ e).2
  exact s0.ne' this

/-- Steps with a given limit time. -/
theorem stop_exists (S : P1860.Fit x ω) (b : S12.Address) (σ : ℝ≥0) : ∃ h : ℕ → ℕ, P1823.Stop x.primary ω b (nd (surfaceInput x ω) b) 0 h σ := by
  have g := S.sam.fine.base
  have F := P2066.facts_of S
  have hv := F.tree.node b
  by_cases h0 : G (path (nd (surfaceInput x ω) b)) σ = 0
  · refine ⟨fun j => ⌊T x.primary j * σ⌋₊,?_,fun h => absurd h0 h⟩
    exact ((tendsto_nat_floor_mul_div_atTop (R := ℝ) σ.2).comp (P1153.T_atTop g.scale)).congr fun j => by simp [mul_comm]
  · obtain ⟨I,n,hI,-⟩ := jump_kid g hv (P2066.top_life (F.tree.top b) (F.tree.last b σ h0)) h0
    exact ⟨I,at_tendsto g hv hI,fun _ => ⟨I,hI,.of_forall fun j => rfl⟩⟩

/-- The limits of windows, at one sample (`P1996.Gap1`). -/
def Limits (x : RawSurfaceData Ω) (ω : Ω) : Prop := ∀ (A : P1823.Parts x.primary ω) (a : S12.Address) (s t : ℝ≥0),
    (P1823.FollowsWindow x.primary ω A a s t → spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = P1996.span (surfaceInput x ω) a s t) ∧
    (P1823.FollowsRest x.primary ω A a s → spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = P598.rest .marks (surfaceInput x ω) a s)

/-- **The cutoff is positive.** -/
theorem cutoff_pos (S : P1860.Fit x ω) (hL : Limits x ω) (hU : P1996.Unique (surfaceInput x ω)) {A b : S12.Address} (hB : Busy (P1160.val (x.primary.limit ω) b)) (hf : P873.Follows x.primary ω A b)
    {h i : ℕ} {m : MosaicMarks} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hA : r.address = A) {f : Bool} {ε : ℚ} (hj : jumpOf r = some (f,ε)) {d : S12.Address}
    (hd : jumpAt x h (ω,m) i = P598.rest .marks (surfaceInput x ω) d 0) : 0 < ε := by
  by_contra hε
  have g := S.sam.fine.base
  have F := P2066.facts_of S
  have hv := F.tree.node b
  refine rest_big S hU d fun z hz z' hz' => window_point S b fun σ₀ h0 => ?_
  have hlife : (0:ℝ) < (life (nd (surfaceInput x ω) b)).toReal := by
    have := (P1160.node_good S.sam.fine.good hv).life_pos
    exact ENNReal.toReal_pos this.ne' (F.tree.top b)
  set σ := min σ₀ (life (nd (surfaceInput x ω) b)).toNNReal
  have hσ : 0 < σ := lt_min h0 (by exact_mod_cast hlife)
  obtain ⟨k,hk⟩ := stop_exists S b σ
  have hw := (hL (fun j => exploredCell (x.primary.finite j ω) b 0 (k j)) b 0 σ).1 ⟨_,fun _ => 0,k,0,σ,hv,rfl,rfl,hσ,by exact_mod_cast min_le_right _ _,⟨by simp,fun h => absurd (G_zero _) h⟩,hk,.of_forall fun j => rfl⟩
  have hsub : jumpAt x h (ω,m) i ⊆ P1996.span (surfaceInput x ω) b 0 σ := by
    rw [← hw]
    refine P1587.upper_mono ?_
    filter_upwards [early_step S hB (not_lt.1 hε) f (m.2[i]?.getD 0) hσ hk.1,hf] with j q1 q2
    refine image_mono fun p hp => ?_
    let T : P2069.Stage := ⟨x.primary.finite j ω,x.primary.scale j,h,m⟩
    change p ∈ (((T.piece i).bind (·.events.head?)).map (·.child.cell)).getD ∅ at hp
    cases he : mosaicJump (x.primary.finite j ω) r.address (x.primary.scale j) ε f (m.2[i]?.getD 0) with
    | none => rw [jump_none (S := T) hr hj he] at hp; exact hp.elim
    | some q =>
      obtain ⟨n,e⟩ := q
      rw [(jump_steps (S := T) hr hj he).2.2] at hp
      rw [hA] at he
      unfold mosaicJump at he
      obtain ⟨k',h1,h2⟩ := Option.bind_eq_some_iff.1 he
      obtain ⟨e',h3,h4⟩ := Option.bind_eq_some_iff.1 h2
      cases h4
      rw [jumps_same q2] at h1
      rw [trace_same q2] at h3
      exact ⟨n,e,Nat.zero_le _,q1 n h1,h3,.inl hp⟩
  rw [hd] at hsub
  exact ⟨σ,min_le_left _ _,hsub hz,hsub hz'⟩

end CriticalFK.P2110
