import CriticalFK.P2199Sample
import CriticalFK.P2178Twin
import CriticalFK.P1997Final
import CriticalFK.P2079
import CriticalFK.P2025Defs
import CriticalFK.P2025Limit

/-! P2199: what an entry of a block is, in the words of the input (`Seat`): the caller a from the time s on, up to its end; its first node, its children, their cells, and the list of slots of its rim (from the root of the disk for a whole caller, from the active slot for a stopped one). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2199
open I01 P2178 P1996 P1997
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid core BornAt below' treeBelow)
open P1823 (Stop)
open P2036 (nd)
open P2025 (entryFace)
open P1624 (trees nodePerimeter)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The nodes and the cells below n in the entry are those at and below the caller d. -/
def KidIs (v : SurfaceInput) (T : S12.PrimaryInput) (cells : S12.Address → Set ST1.Sphere) (n : ℕ) (d : S12.Address) : Prop :=
  ∀ e, nodeBare (T (n :: e)) = (nodeAt v (below' d e)).map bare ∧ cells (n :: e) = core .marks v (below' d e)

/-- The entry with the tree T, the cells `cells` and the rims F is the caller a from the time s on; `late` says that it is the entry of a terminal. -/
structure Seat (x : RawSurfaceData Ω) (ω : Ω) (late : Prop) (T : S12.PrimaryInput) (cells : S12.Address → Set ST1.Sphere) (F : ℕ → List (ℕ × ℕ)) (a : S12.Address) (s : ℝ≥0) (p w : S12.PrimaryNode) : Prop where
  node : nodeAt (surfaceInput x ω) a = some p
  alive : (s : ℝ≥0∞) < lifeOf p
  root : T [] = .inr w
  side : ∀ k (u : ℝ≥0), sideOf w k u = sideOf p k (s + u)
  life : ∀ u : ℝ≥0, (u : ℝ≥0∞) < lifeOf w ↔ ((s + u : ℝ≥0) : ℝ≥0∞) < lifeOf p
  kids : ∀ n, ∃ i k τ, BornAt (surfaceInput x ω) a i k τ ∧ s < τ ∧ KidIs (surfaceInput x ω) T cells n (kid a i)
  all : ∀ i k τ, BornAt (surfaceInput x ω) a i k τ → s < τ → ∃ n, KidIs (surfaceInput x ω) T cells n (kid a i)
  face : (s = 0 ∧ sourceOf w = sourceOf p ∧ (late → sourceOf w ≠ 0) ∧ ∀ᶠ j in atTop, ∃ d, finiteCaller (x.primary.finite j ω) a = some d ∧ F j = d.disk.boundary.zipIdx) ∨
    (late ∧ sourceOf w = 0 ∧ ∃ f : ℕ → ℕ, Stop x.primary ω a p 1 f s ∧ ∀ᶠ j in atTop, ∃ z, requestState (x.primary.finite j ω) a (f j) = some z ∧ F j = (P656.frameRim z.frame).zipIdx)

def cellsOf (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (ι : ℕ) (q : S12.Address) : Set ST1.Sphere := limitOf MosaicPiece.part x c b z (.inl (ι,q))

/-- Every entry of the block is absent or a caller from some time on; and its rim has the length which its first node says. -/
def Seated (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (T : TreeArray) : Prop :=
  ∀ ι, Tendsto (fun j => ((entryFace x ⟨c,b⟩ z ι j).length : ℝ) / x.primary.scale j) atTop (𝓝 (nodePerimeter (T ι []))) ∧
    ((T ι [] = .inl () ∧ ∀ᶠ j in atTop, entryFace x ⟨c,b⟩ z ι j = []) ∨
      ∃ a s p w, Seat x z.1 (ι < (compiledLayout c b).terminals.length) (T ι) (cellsOf x c b z ι) (entryFace x ⟨c,b⟩ z ι) a s p w)

variable {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks} {C : ChartCut c} {N : ℕ}

theorem unshift {P : ℕ → Prop} (N : ℕ) (h : ∀ᶠ j in atTop, P (j + N)) : ∀ᶠ j in atTop, P j := by
  rw [← map_add_atTop_eq_nat N]; exact h

theorem length_limit (hs : Tendsto x.primary.scale atTop atTop) (hC : Tendsto (fun j => finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2) atTop (𝓝 C)) (ι : ℕ) :
    Tendsto (fun j => ((entryFace x ⟨c,b⟩ z ι j).length : ℝ) / x.primary.scale j) atTop (𝓝 (nodePerimeter (C.2.2 (some b) ι []))) := by
  have h1 := (P2025.nodePerimeter_continuous.tendsto _).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hC.snd_nhds.snd_nhds (some b)) ι) [])
  have h2 : Tendsto (fun j => 2 / x.primary.scale j) atTop (𝓝 0) := hs.const_div_atTop 2
  refine tendsto_of_tendsto_of_dist h1 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h2)
  filter_upwards [hs.eventually_gt_atTop 1] with j hj
  rw [Real.dist_eq]
  simp only [Function.comp, finiteChartCut, cutEntry, entryFace]
  cases hB : blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 ι with
  | none =>
    simp only [Option.map_none, Option.getD_none, List.length_nil, Nat.cast_zero, zero_div, sub_zero]
    rw [show S12.emptyPrimary [] = .inl () from rfl, P2025.absent_perimeter, abs_zero]
    positivity
  | some D =>
    simp only [Option.map_some, Option.getD_some, List.length_zipIdx, P656.boundary_length]
    exact P2025.node_perimeter D _ hj _

theorem rekey_bare (n : ℕ) (q : Unit ⊕ S12.PrimaryNode) : nodeBare (P1163.rekey n q) = nodeBare q := by cases q <;> rfl

theorem sub_bare (d : S12.Address) (v : SurfaceInput) (e : S12.Address) : nodeBare (P1163.subtree d v.1 e) = (nodeAt v (below' d e)).map bare := by
  rw [subtree_below, node_bare]

theorem kid_below (a : S12.Address) (i : ℕ) (e : S12.Address) : below' (kid a i) e = below' a (i :: e) := by
  rw [P2066.kid_child, P1587.below_child]

/-- **An entry which is a whole caller.** -/
theorem whole_seat (S : P1860.Fit x z.1) (B : Sane (surfaceInput x z.1)) {ι : ℕ} {d : S12.Address} {m : EntryMode}
    (h1 : ∀ᶠ j in atTop, blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 ι = finiteCaller (x.primary.finite j z.1) d) (h2 : C.2.2 (some b) ι = P1163.subtree d (surfaceInput x z.1).1)
    {late : Prop} (hl : late → sourceOf (nd (surfaceInput x z.1) d) ≠ 0) :
    ∃ a s p w, Seat x z.1 late (normalTree m (C.2.2 (some b) ι)) (cellsOf x c b z ι) (entryFace x ⟨c,b⟩ z ι) a s p w := by
  set v := surfaceInput x z.1
  have hp := B.facts.node_at d
  have hT : ∀ e, nodeBare (normalTree m (C.2.2 (some b) ι) e) = (nodeAt v (below' d e)).map bare := fun e => by rw [normal_bare, h2, sub_bare]
  have hc : ∀ e, cellsOf x c b z ι e = core .marks v (below' d e) := fun e => by
    refine P2079.entry_limit S (q := []) (d := d) ?_ e
    exact h1.mono fun j hj => by rw [hj]; exact P2079.option_self _
  have h0 := hT []
  rw [P2178.below_nil, hp, Option.map_some] at h0
  obtain ⟨w, hw⟩ : ∃ w, normalTree m (C.2.2 (some b) ι) [] = .inr w := by
    cases h : normalTree m (C.2.2 (some b) ι) [] with
    | inl u => rw [h] at h0; cases h0
    | inr w => exact ⟨w, rfl⟩
  have hb : bare w = bare (nd v d) := by rw [hw] at h0; exact Option.some.inj h0
  have life : 0 < lifeOf (nd v d) := (P1160.node_good S.sam.fine.good (B.facts.tree.node d)).life_pos
  refine ⟨d, 0, nd v d, w, hp, by simpa using life, hw, fun k u => by rw [bare_side hb, zero_add], fun u => by rw [bare_life hb, zero_add], fun n => ?_, fun i k τ _ _ => ⟨i, fun e => ?_⟩, .inl ⟨rfl, bare_source hb, fun h => by rw [bare_source hb]; exact hl h, ?_⟩⟩
  · obtain ⟨k, τ, h⟩ := B.born d n
    obtain ⟨_, _, _, _, _, h4, _⟩ := id h
    exact ⟨n, k, τ, h, h4, fun e => by rw [kid_below]; exact ⟨hT _, hc _⟩⟩
  · rw [kid_below]; exact ⟨hT _, hc _⟩
  · filter_upwards [h1, P1374.call_ev S.sam.fine.base (B.facts.tree.node d)] with j k1 ⟨D, k2⟩
    exact ⟨D, k2, by unfold entryFace; dsimp only; rw [k1, k2]; rfl⟩

/-- **Entries of sweeps.** -/
theorem swept_seat (S : P1860.Fit x z.1) (R : P1997.Ready x c z C N) {ι : ℕ} (hi : (compiledLayout c b).terminals.length ≤ ι) (m : EntryMode) :
    (normalTree m (C.2.2 (some b) ι) [] = .inl () ∧ ∀ᶠ j in atTop, entryFace x ⟨c,b⟩ z ι j = []) ∨
      ∃ a s p w, Seat x z.1 (ι < (compiledLayout c b).terminals.length) (normalTree m (C.2.2 (some b) ι)) (cellsOf x c b z ι) (entryFace x ⟨c,b⟩ z ι) a s p w := by
  by_cases hne : (compiledLayout c b).sweeps = []
  · have h0 : ∀ j, cutEntry c (x.primary.finite (j + N) z.1) (x.primary.scale (j + N)) z.2 (some b) ι = none := fun j => by rw [(P1693.block_entry (R.run.real j) b hi).1, hne]; simp
    obtain ⟨-, h2⟩ := P1693.entry_none R.run (b := some b) (i := ι) (.of_forall h0) (.of_forall fun j => (P1693.block_entry (R.run.real j) b hi).2)
    refine .inl ⟨by rw [h2]; rfl, unshift N (.of_forall fun j => ?_)⟩
    have := h0 j
    unfold entryFace; dsimp only
    rw [show blockEntry c b (x.primary.finite (j + N) z.1) (x.primary.scale (j + N)) z.2 ι = none from this]; rfl
  · obtain ⟨κ, d, hκ, hd⟩ := P1693.ranks_long R.run (P1772.run_ranks R.run b) hne (ι - (compiledLayout c b).terminals.length)
    have st : P1772.Stands (surfaceInput x z.1).1 C b ι d := ⟨hi, κ, hκ, hd⟩
    exact .inr (whole_seat S R.sane (unshift N (st.at_ R.run)) (st.tree R.run) fun h => absurd h (not_lt.2 hi))

/-- `P2079.terminal_data` for `Placed`. -/
theorem located {l : ℕ → Spot} (H : Placed x c b z l) : Located x c b z l := by
  refine ⟨fun k hk => ?_, fun k hk => H.at_sweep hk, fun k hk => ⟨(H.at_terminal hk).1.1, (H.at_terminal hk).1.2, (H.at_terminal hk).2⟩⟩
  rcases hk with hk | hk <;> obtain ⟨i, r, e1, e2, e3⟩ := request_of hk <;> cases r <;> simp only [requestKind] at e3 <;> first | omega | skip
  · obtain ⟨-, ⟨h, -⟩, -⟩ := H.sweep k i _ _ _ e1 e2
    exact h.mono fun j hj => ⟨_, piece_at e1 e2 _ _ _, hj⟩
  · obtain ⟨-, ⟨h, -⟩, -⟩ := H.terminal k i _ _ e1 e2
    exact h.mono fun j hj => ⟨_, piece_at e1 e2 _ _ _, hj⟩

/-- **Entries of terminals.** -/
theorem terminal_seat (Q : P2079.Ready x c z) (R : P1997.Ready x c z C N) {l : ℕ → Spot} (H : Placed x c b z l) {ι : ℕ} (hi : ι < (compiledLayout c b).terminals.length) (m : EntryMode) :
    ∃ a s p w, Seat x z.1 (ι < (compiledLayout c b).terminals.length) (normalTree m (C.2.2 (some b) ι)) (cellsOf x c b z ι) (entryFace x ⟨c,b⟩ z ι) a s p w := by
  have S := Q.fit
  have B := R.sane
  set v := surfaceInput x z.1 with hv
  have hr : (compiledLayout c b).terminals[ι]? = some (compiledLayout c b).terminals[ι] := List.getElem?_eq_getElem hi
  set r := (compiledLayout c b).terminals[ι]
  have hk : terminalAt c b ι = some ((c.groups.getD b.val []).idxOf r) := by unfold terminalAt; rw [hr]; rfl
  obtain ⟨r', n, t, k1, k2, k3⟩ := P2079.terminal_place (by obtain ⟨j, hj⟩ := Q.real.exists; exact ⟨_, _, _, hj⟩) hk
  cases Option.some.inj (hr.symm.trans k1)
  set k := (c.groups.getD b.val []).idxOf r
  obtain ⟨-, ⟨h3, h3'⟩, h4, -⟩ := H.terminal k r n t k2 k3
  obtain ⟨f, f1, f2⟩ := P2079.terminal_data Q (located H) k2 k3
  set a := (l k).1
  have K : P1694.Ctx c (fun j => x.primary.scale (j + N)) (fun j => x.primary.finite (j + N) z.1) (fun _ => z.2) v.1 C r n t a (nd v a) :=
    ⟨R.run, B.proper, k3, B.facts.tree.node _, (tendsto_add_atTop_nat N).eventually h3⟩
  have hb : P560.TermIndex c (some b) ι := hi
  have he := fun x P m => P1696.term_block b hr k3 x P m
  by_cases hf : t = .start ∧ P560.sourceOf (v.1 a) ≠ 0
  · obtain ⟨-, q2⟩ := P1694.fresh_entry K he (fun x P m => P1694.sign_block b hr k3 x P m) hf.1 hf.2
    refine whole_seat S B (unshift N ?_) q2 fun _ => by rw [source_eq a B.facts]; exact hf.2
    filter_upwards [K.spot, P1694.fresh_iff K] with j w1 w2
    obtain ⟨ca, y, hc, ⟨h5, h6, h7⟩ | ⟨h5, -⟩⟩ := P1694.entry_split K he j
    · exact h7.trans (w1.symm.trans hc).symm
    · exact absurd ⟨by rw [hf.1]; rfl, (w2 ca hc).2 hf.2⟩ h5
  · obtain ⟨θ, G⟩ := P1694.site_of K hb he hf
    have hθ : θ = (l k).2.1 := NNReal.eq (tendsto_nhds_unique G.time ((h3'.comp (tendsto_add_atTop_nat N)).mono_left P1696.V_le))
    obtain ⟨w, hw, -⟩ := G.root
    obtain ⟨-, -, -, h5, h5'⟩ := G.head hw
    have hbare : nodeBare (normalTree m (C.2.2 (some b) ι) []) = some (bare w) := by rw [normal_bare, hw]; rfl
    obtain ⟨w', hw', hww⟩ : ∃ w', normalTree m (C.2.2 (some b) ι) [] = .inr w' ∧ bare w' = bare w := by
      cases h : normalTree m (C.2.2 (some b) ι) [] with
      | inl u => rw [h] at hbare; cases hbare
      | inr w' => rw [h] at hbare; exact ⟨w', rfl, Option.some.inj hbare⟩
    have hinf := P1694.after_infinite G
    set A := P1694.After c (fun j => x.primary.scale (j + N)) (fun j => x.primary.finite (j + N) z.1) (fun _ => z.2) n t a
    have late : ∀ i q τ, BornAt v a i q τ → (A i ↔ θ < τ) := fun i q τ h => by
      obtain ⟨g1, g2⟩ := B.facts.jump_of h
      exact after_iff_late B G g1 g2
    have rk : ∀ q, KidIs v (normalTree m (C.2.2 (some b) ι)) (cellsOf x c b z ι) q (kid a (Nat.nth A q)) := fun q e => by
      constructor
      · have g1 : P1163.subtree [q] (C.2.2 (some b) ι) = P1163.subtree (P873.child a (Nat.nth A q)) v.1 := P1694.kids G q
        rw [normal_bare, P2066.kid_child, ← sub_bare, ← g1]
        unfold P1163.subtree
        rw [rekey_bare, show P1163.below [q] e = q :: e by simp [P1163.below]]
      · have g2 : HasRank v (kidsAfter v (l k)) (kid a (Nat.nth A q)) q := by
          have h := B.rank_nth (a := a) hinf q
          convert h using 1
          ext d
          constructor
          · rintro ⟨i, g, τ, rfl, u1, u2⟩
            exact ⟨i, (late _ _ _ u1).2 (hθ ▸ u2), rfl⟩
          · rintro ⟨i, u1, rfl⟩
            obtain ⟨g, τ, u2⟩ := B.born a i
            exact ⟨i, g, τ, rfl, u2, hθ ▸ (late _ _ _ u2).1 u1⟩
        refine ((P2079.entries_terminal Q (located H) hk).2.2 q e).trans (Subset.antisymm ?_ (subset_biUnion_of_mem (u := fun d => core .marks v (below' d e)) g2))
        refine iUnion₂_subset fun d hd => ?_
        obtain ⟨p₁, p₂, u1, u2, u3⟩ := P1997.rank_unique g2 hd
        have : kid a (Nat.nth A q) = d := by
          rw [P2066.kid_child] at u1 ⊢
          exact P2079.child_alone S ((P2079.per_node S u1).symm.trans (u3.trans (P2079.per_node S u2)))
        rw [this]
    refine ⟨a, θ, nd v a, w', B.facts.node_at a, early B G, hw', fun q u => ?_, fun u => ?_, fun q => ?_, fun i q τ h1 h2 => ?_, .inr ⟨hi, (bare_source hww).trans h5, f, hθ ▸ f1, ?_⟩⟩
    · rw [bare_side hww]
      exact congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X q) (P1694.route G hw u)
    · have e := life_iff B a (θ + u)
      change _ ↔ ((θ + u : ℝ≥0) : ℝ≥0∞) < P1153.life (nd v a)
      rw [bare_life hww, e, show lifeOf w = _ from h5', ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg u.coe_nonneg, NNReal.coe_add]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    · obtain ⟨g, τ, h⟩ := B.born a (Nat.nth A q)
      exact ⟨_, g, τ, h, (late _ _ _ h).1 (Nat.nth_mem_of_infinite hinf q), rk q⟩
    · have := (late _ _ _ h1).2 h2
      obtain ⟨q, hq⟩ : ∃ q, Nat.nth A q = i := by
        have := Nat.range_nth_of_infinite hinf
        exact (this ▸ (‹A i› : i ∈ {i | A i}) : i ∈ range (Nat.nth A))
      exact ⟨q, hq ▸ rk q⟩
    · filter_upwards [f2, unshift N (P := fun j => ∃ ca y, mosaicCaller (x.primary.finite j z.1) n = some ca ∧ P872.before (P872.start (x.primary.finite j z.1).2.1 ca) (callerTrace (x.primary.finite j z.1).2.1 ca)
          (requestStep (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 n t) = some y ∧
          blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 ι = some (P1291.stopped (x := (x.primary.finite j z.1).2.1) ca y)) (by
        filter_upwards [P1694.fresh_iff K] with j hj
        obtain ⟨ca, y, hc, ⟨h6, h7, -⟩ | ⟨-, h6⟩⟩ := P1694.entry_split K he j
        · refine absurd ⟨?_, (hj ca hc).1 h7⟩ hf
          by_contra hs
          have h8 := (P1159.valid_at K.run.real K.req j).2.2.2.2 hs
          exact absurd h6 h8.ne'
        · exact ⟨ca, y, h6⟩)] with j ⟨g1, g2, C', g3, g4⟩ ⟨ca, y, g5, g6, g7⟩
      cases g3.symm.trans (g2.symm.trans g5)
      rw [g1] at g6
      refine ⟨y, ?_, ?_⟩
      · rw [← P873.state_same g2, P874.requestState_eq g5, P874.requestTrace_eq g5]; exact g6
      · unfold entryFace; dsimp only; rw [g7]
        have hc := P1649.caller_valid _ g5
        obtain ⟨u, hu⟩ : ∃ u, C'.target (x.primary.finite j z.1).2.1 = some u := by
          cases h : C'.target (x.primary.finite j z.1).2.1 with
          | some u => exact ⟨u, rfl⟩
          | none => simp [callerTrace, h] at g4
        obtain ⟨hv, -⟩ := (P1579.state_data hc g6).2 u hu
        obtain ⟨E, r', hE, hr'⟩ := P1291.pointed_root hv
        show y.pointedDisk.boundary.zipIdx = _
        rw [hE, hr'.rim hv]

/-- **`Seated` at almost every chart.** -/
theorem seated_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : P1624.OnSurfaces fun x L c b s => Seated x c b s (trees L c b s) := by
  intro κ Ω _ x T F L hb c hc _
  filter_upwards [P2079.ready_ae h1 h3 hC h9 hb.1 c, P1997.ready_ae h1 h3 hb hc, P1997.placed_ae h1 h3 hb.1 c, P1772.cut_limit h1 h3 hb hc] with z Q ⟨N, R⟩ H lim b ι
  obtain ⟨l, H⟩ := H b
  refine ⟨?_, ?_⟩
  · have := length_limit (b := b) (z := z) Q.fit.sam.fine.base.scale lim ι
    rwa [← P1771.normal_perimeter ((L.cut c z).2.1 (some b) ι)] at this
  · rcases lt_or_ge ι (compiledLayout c b).terminals.length with h | h
    · exact .inr (terminal_seat Q R H h _)
    · exact swept_seat Q.fit R h _

end CriticalFK.P2199
