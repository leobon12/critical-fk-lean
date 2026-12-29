import CriticalFK.P1964Tree
import CriticalFK.P1942Defs
import CriticalFK.P1758Read
import CriticalFK.P209Nice
import CriticalFK.P475Couple
import CriticalFK.P38SimpleLoop
import CriticalFK.P38NestedContainment

/-! P1964: **the walls inside a side and the nested loops of the field, for one sample** (`decoration`). `Sees J`: what a good sample J' knows
of its walls. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1964
open S10 S11 P223 P227 P1942
open P38 (nodeState ActiveNode)
open S08 (InteriorDecoration closureExtension)
open S43 (IsNestedReadout)

abbrev Wl (J : AuxiliaryField) : WallSystem := walls false J

/-- The field of J' on a side of W. -/
def sideField (J : AuxiliaryField) (W : S10.Wall) (s : Side) : Fld (sideWindow W s) := restrictField (sideWindow W s) (liftAtWall J W)

/-- The walls inside a side are the vertices of the tree of the field on this side. -/
structure TreeIn (J : AuxiliaryField) (W : S10.Wall) (s : Side) : Prop where
  down : ∀ a, a ≠ [] → ActiveNode (sideWindow W s) (W.datum s) (sideField J W s) a → ∃ V u, Occurs (Wl J) V ∧
    points (nodeState (sideWindow W s) (W.datum s) (sideField J W s) a).1 = pt ⁻¹' V.side u
  up : ∀ V, Occurs (Wl J) V → V.loop.trace ⊆ W.side s → ∃ a u, a ≠ [] ∧ ActiveNode (sideWindow W s) (W.datum s) (sideField J W s) a ∧
    points (nodeState (sideWindow W s) (W.datum s) (sideField J W s) a).1 = pt ⁻¹' V.side u

/-- A good sample. -/
structure Sees (J : AuxiliaryField) : Prop where
  nice : P209.Nice J
  enum : Enumerates (Wl J) (loopsOf J)
  tree : ∀ W, Occurs (Wl J) W → ∀ s, TreeIn J W s

/-! ### One vertex -/

theorem side_frontier {W : S10.Wall} (hW : W.Valid) (s : Side) : frontier (W.side s) = W.loop.trace ∧ closure (W.side s) = W.side s ∪ W.loop.trace := by
  have T := P209.sides hW s
  have h1 : closure (W.side s) ⊆ W.side s ∪ W.loop.trace := fun x hx => by
    by_contra h
    have : x ∈ W.side s.opp := by
      rcases T.union.ge (show x ∈ W.loop.traceᶜ from fun k => h (.inr k)) with k | k
      exacts [absurd (.inl k) h, k]
    obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hx _ T.openB this
    exact disjoint_left.1 T.disj y2 y1
  have h2 : closure (W.side s) = W.side s ∪ W.loop.trace := h1.antisymm (union_subset subset_closure T.clA)
  refine ⟨?_, h2⟩
  have hd : ∀ x ∈ W.side s, x ∉ W.loop.trace := fun x hx => T.union.le (.inl hx)
  rw [T.openA.frontier_eq, h2]
  ext x
  exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, fun k => hd x k h⟩⟩

/-- **The wall of a vertex.** -/
theorem vertex {q : QuantumChart} (hq : InjOn q.embed cB) {N : Window} (hN : closure (points N) ⊆ IGBlueprint.D)
    (hp : ∀ z ∈ IGBlueprint.D, q.embed z = pole → z ∈ points N ∨ z ∉ closure (points N)) {V : S10.Wall} (hV : V.Valid) (h0 : pole ∉ V.loop.trace)
    {u : Side} (h : pt ⁻¹' V.side u = q.coord '' (points N ∩ points (offPole q))) : V.loop.trace = q.embed '' frontier (points N) := by
  have T := P209.sides hV u
  have hND : points N ⊆ IGBlueprint.D := subset_closure.trans hN
  have hDc : IGBlueprint.D ⊆ cB := subset_closure
  have hval : ∀ z, q.embed z ≠ pole → pt (q.coord z) = q.embed z := fun z hz => Lib.N17_2Chart.pt_value hz
  have hoff : ∀ x, x ≠ pole → (x ∈ V.side u ↔ x ∈ q.embed '' points N) := by
    intro x hx
    obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
    have e : (y : Sph) ∈ V.side u ↔ y ∈ q.coord '' (points N ∩ points (offPole q)) := by rw [← h]; rfl
    rw [e]
    constructor
    · rintro ⟨z, ⟨z1, z2⟩, rfl⟩
      exact ⟨z, z1, (hval z (P1864.mem_offPole.1 z2).2).symm⟩
    · rintro ⟨z, z1, z2⟩
      have hz : q.embed z ≠ pole := by rw [z2]; exact hx
      exact ⟨z, ⟨z1, P1864.mem_offPole.2 ⟨hND z1, hz⟩⟩, OnePoint.coe_injective ((hval z hz).trans z2)⟩
  have hcl : closure (q.embed '' points N) = q.embed '' closure (points N) := by
    have hc : IsCompact (closure (points N)) := Metric.isCompact_of_isClosed_isBounded isClosed_closure (Metric.isBounded_ball.subset hN)
    exact subset_antisymm (closure_minimal (image_mono subset_closure) (hc.image q.continuous_embed).isClosed)
      (image_closure_subset_closure_image q.continuous_embed)
  have hpole : pole ∈ V.side u ↔ pole ∈ q.embed '' points N := by
    constructor
    · intro hm
      have h1 : pole ∈ closure (V.side u ∩ {pole}ᶜ) := by
        refine mem_closure_iff.2 fun O hO hpO => ?_
        have hO' := (hO.inter T.openA).preimage pt_emb.continuous
        have hne : (pt ⁻¹' (O ∩ V.side u)).Nonempty := by
          have hd : DenseRange pt := OnePoint.denseRange_coe
          obtain ⟨y, hy⟩ := hd.exists_mem_open (hO.inter T.openA) ⟨pole, hpO, hm⟩
          exact ⟨y, hy⟩
        obtain ⟨y, y1, y2⟩ := hne
        exact ⟨pt y, y1, y2, OnePoint.coe_ne_infty y⟩
      have h2 : pole ∈ q.embed '' closure (points N) := by
        rw [← hcl]
        exact closure_mono (fun x hx => (hoff x hx.2).1 hx.1) h1
      obtain ⟨z, z1, z2⟩ := h2
      rcases hp z (hN z1) z2 with h3 | h3
      exacts [⟨z, h3, z2⟩, absurd z1 h3]
    · rintro ⟨z, z1, z2⟩
      have h1 : z ∈ closure (points N ∩ {z}ᶜ) := by
        have := (dense_compl_singleton z).open_subset_closure_inter N.isOpen
        exact this z1
      have h2 : pole ∈ closure (V.side u) := by
        rw [← z2]
        refine closure_mono ?_ (image_closure_subset_closure_image q.continuous_embed ⟨z, h1, rfl⟩)
        rintro _ ⟨y, ⟨y1, y2⟩, rfl⟩
        refine (hoff _ fun e => y2 ?_).2 ⟨y, y1, rfl⟩
        exact hq (hDc (hND y1)) (hDc (hND z1)) (e.trans z2.symm)
      rw [(side_frontier hV u).2] at h2
      exact h2.resolve_right h0
  have hall : V.side u = q.embed '' points N := by
    ext x
    by_cases hx : x = pole
    · rw [hx]; exact hpole
    · exact hoff x hx
  rw [← (side_frontier hV u).1, T.openA.frontier_eq, hall, hcl, (show IsOpen (points N) from N.isOpen).frontier_eq]
  refine (InjOn.image_sdiff_subset ?_ subset_closure).symm
  exact hq.mono (hN.trans hDc)

/-! ### The loops -/

variable {J : AuxiliaryField}

/-- Two occurrences of one loop are equal. -/
theorem occ_eq (h : Sees J) {i j : ST3.Occurrence (loopsOf J)} (e : ST3.occurrenceLoop i = ST3.occurrenceLoop j) : i = j := by
  obtain ⟨⟨a, m⟩, hm⟩ := i
  obtain ⟨⟨b, n⟩, hn⟩ := j
  have e' : a = b := Subtype.ext e
  subst e'
  have h1 : ((loopsOf J).multiplicity a : ℕ∞) ≤ 1 := by
    rw [h.enum a]
    refine encard_le_one_iff.2 ?_
    rintro x y ⟨W, w1, w2⟩ ⟨W', w1', w2'⟩
    exact (h.nice.valid false).2.1 x y W W' w1 w1' (w2.trans w2'.symm)
  have h2 : (loopsOf J).multiplicity a ≤ 1 := by exact_mod_cast h1
  have hm' : m < (loopsOf J).multiplicity a := hm
  have hn' : n < (loopsOf J).multiplicity a := hn
  have : m = n := by omega
  subst this; rfl

/-- **The decoration, for one sample.** e is the chart of the side s of W; v the field of the disk, k the same with its constant. -/
theorem decoration (h : Sees J) {W : S10.Wall} (hW : Occurs (Wl J) W) {s : Side} {q : QuantumChart} (hq : InjOn q.embed cB)
    (hs : q.embed '' IGBlueprint.D = W.side s) {k v : Fld dWin} (hc : Corr q (sideWindow W s) (W.datum s) k (sideField J W s))
    (hi : P38.ChildClosureInside dWin (W.datum s) k) (hk : k = P38.fieldHeightEquiv dWin (W.datum s) v) (hv : P475.Shift (W.datum s) v)
    {Δ : ST3.LoopCollection} (hr : IsNestedReadout dWin 0 v Δ) (hd : Δ.IsSimpleDisjoint) :
    InteriorDecoration (loopsOf J) Δ (W.side s) q.chart := by
  have hval := (h.nice.valid false).1
  have hin : ∀ a, a ≠ [] → ActiveNode dWin (W.datum s) k a → closure (points (nodeState dWin (W.datum s) k a).1) ⊆ IGBlueprint.D := by
    intro a ha hac
    obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil ha
    have h1 := hi t i hac
    intro z hz
    have h2 : pt z ∈ closure (onSphere (P38.nodeState dWin (W.datum s) k (i :: t)).1) :=
      image_closure_subset_closure_image pt_emb.continuous ⟨z, hz, rfl⟩
    have h3 := P201.mem_onSphere.1 (h1 h2)
    have h4 := P38.node_domain_subset_root dWin (W.datum s) k t h3
    rwa [P212.pD] at h4
  have hq1 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, closureExtension q.chart z = q.embed z := fun z hz => by
    unfold closureExtension
    rw [dite_eq_left hz]
    show q.chart _ = q.chart (closedRetraction z)
    exact congrArg q.chart (closedRetraction_of_mem ⟨z, hz⟩).symm
  simp only [P475.Shift, P38.s43_nodeState, P38.s43_activeNode] at hv
  obtain ⟨E, hE⟩ := hr
  simp only [P38.s43_nodeState] at hE
  -- the loop of a vertex
  have loopE : ∀ a, a ≠ [] → ActiveNode dWin (W.datum s) k a → ∃ j : ST3.Occurrence Δ, closureExtension q.chart '' {z : ℂ | OnePoint.some z ∈
      (ST3.occurrenceLoop j).trace} = q.embed '' frontier (points (nodeState dWin (W.datum s) k a).1) ∧ (E.symm j).1 = a := by
    intro a ha hac
    subst hk
    have h1 := (hv a).1.1 hac
    have h1' := (P38.s43_activeNode _ _ _ _).2 h1
    refine ⟨E ⟨a, ha, h1'⟩, ?_, by simp⟩
    have h2 := (hE ⟨a, ha, h1'⟩).2
    have hb : Bornology.IsBounded (points (nodeState dWin 0 v a).1) := P609.bdd.2.subset (P38.node_domain_subset_root _ _ _ _)
    rw [P38.frontier_onSphere_of_bounded hb] at h2
    have e : {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop (E ⟨a, ha, h1'⟩)).trace} = frontier (points (nodeState dWin 0 v a).1) := by
      ext z
      rw [mem_ofPred_eq, h2]
      exact OnePoint.coe_injective.mem_set_image
    rw [e, (hv a).2 h1]
    refine image_congr fun z hz => hq1 z ?_
    rw [← (hv a).2 h1] at hz
    exact subset_closure.trans (by rw [← cB_eq]) (hin a ha hac (frontier_subset_closure hz))
  -- every loop of Δ is the loop of a vertex
  have allE : ∀ j : ST3.Occurrence Δ, ∃ a, a ≠ [] ∧ ActiveNode dWin (W.datum s) k a ∧ closureExtension q.chart '' {z : ℂ | OnePoint.some z ∈
      (ST3.occurrenceLoop j).trace} = q.embed '' frontier (points (nodeState dWin (W.datum s) k a).1) := by
    intro j
    have ha : ActiveNode dWin (W.datum s) k (E.symm j).1 := by rw [hk]; exact (hv _).1.2 ((P38.s43_activeNode _ _ _ _).1 (E.symm j).2.2)
    obtain ⟨j', h1, h2⟩ := loopE _ (E.symm j).2.1 ha
    have : j' = j := E.symm.injective (Subtype.ext h2)
    subst this
    exact ⟨_, (E.symm j').2.1, ha, h1⟩
  have A : ∀ j : ST3.Occurrence Δ, ∃ i : {i : ST3.Occurrence (loopsOf J) | (ST3.occurrenceLoop i).trace ⊆ W.side s},
      (ST3.occurrenceLoop i.1).trace = closureExtension q.chart '' {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop j).trace} := by
    intro j
    obtain ⟨a, a1, a2, a3⟩ := allE j
    obtain ⟨t, t1, t2, t3⟩ := hc.down a a2
    have t0 : t ≠ [] := fun e => a1 (List.length_eq_zero_iff.1 (by rw [← t2, e]; rfl))
    obtain ⟨V, u, v1, v2⟩ := (h.tree W hW s).down t t0 t1
    have hVv := (hval V v1).1
    have key := vertex hq (hin a a1 a2) (hc.pole a a2) hVv (h.nice.noPole false V v1) (v2.symm.trans t3)
    obtain ⟨i, hi'⟩ := P1758.occurs_loop h.enum v1 hVv.1
    refine ⟨⟨i, ?_⟩, by rw [a3, ← key, hi']⟩
    rw [mem_ofPred_eq, hi', key, ← hs]
    exact image_mono (frontier_subset_closure.trans (hin a a1 a2))
  choose b hb using A
  have ne : ∀ j : ST3.Occurrence Δ, ∃ z ∈ Metric.closedBall (0 : ℂ) 1, OnePoint.some z ∈ (ST3.occurrenceLoop j).trace := by
    intro j
    obtain ⟨x, hx⟩ := P170.trace_nonempty (ST3.occurrenceLoop (b j).1)
    rw [hb j] at hx
    obtain ⟨z, hz, -⟩ := hx
    refine ⟨z, ?_, hz⟩
    have h1 := (hE (E.symm j)).2
    rw [E.apply_symm_apply] at h1
    have hbd : Bornology.IsBounded (points (nodeState dWin 0 v (E.symm j).1).1) := P609.bdd.2.subset (P38.node_domain_subset_root _ _ _ _)
    rw [P38.frontier_onSphere_of_bounded hbd] at h1
    have h2 : OnePoint.some z ∈ pt '' frontier (points (nodeState dWin 0 v (E.symm j).1).1) := h1 ▸ hz
    have h3 := OnePoint.coe_injective.mem_set_image.1 h2
    have h4 := closure_mono (P38.node_domain_subset_root dWin 0 v (E.symm j).1) (frontier_subset_closure h3)
    rw [P212.pD] at h4
    rw [← cB_eq]; exact h4
  refine ⟨Equiv.ofBijective b ⟨fun j j' e => ?_, fun i => ?_⟩, hb⟩
  · by_contra hne
    have h1 := (hb j).symm.trans ((congrArg (fun i => (ST3.occurrenceLoop i.1).trace) e).trans (hb j'))
    obtain ⟨z, z1, z2⟩ := ne j
    have h2 : closureExtension q.chart z ∈ closureExtension q.chart '' {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop j').trace} := h1 ▸ ⟨z, z2, rfl⟩
    obtain ⟨y, y1, y2⟩ := h2
    have y3 : y ∈ Metric.closedBall (0 : ℂ) 1 := by
      by_contra hy
      have e1 : closureExtension q.chart y = pole := dite_eq_right hy
      have h5 : pole ∈ (ST3.occurrenceLoop (b j').1).trace := by rw [hb j', ← e1]; exact ⟨y, y1, rfl⟩
      obtain ⟨V, v1, v2⟩ := P706.occurrence_wall h.enum (b j').1
      exact h.nice.noPole false V v1 (v2 ▸ h5)
    rw [hq1 z z1, hq1 y y3] at y2
    have h6 := hq (by rw [cB_eq]; exact y3) (by rw [cB_eq]; exact z1) y2
    subst h6
    exact disjoint_left.1 (hd.2 j j' hne) z2 y1
  · obtain ⟨V, v1, v2⟩ := P706.occurrence_wall h.enum i.1
    obtain ⟨t, u, t1, t2, t3⟩ := (h.tree W hW s).up V v1 (v2 ▸ i.2)
    obtain ⟨a, a1, a2, a3⟩ := hc.up t t2
    have a0 : a ≠ [] := fun e => t1 (List.length_eq_zero_iff.1 (by rw [← a2, e]; rfl))
    have hVv := (hval V v1).1
    have key := vertex hq (hin a a0 a1) (hc.pole a a1) hVv (h.nice.noPole false V v1) (t3.symm.trans a3)
    obtain ⟨j, j1, -⟩ := loopE a a0 a1
    refine ⟨j, Subtype.ext (occ_eq h ?_)⟩
    obtain ⟨V', v1', v2'⟩ := P706.occurrence_wall h.enum (b j).1
    refine P38.simple_loop_eq_of_trace (v2' ▸ (hval V' v1').1.1) (v2 ▸ hVv.1) ?_
    rw [hb j, j1, ← key, v2]

end CriticalFK.P1964
