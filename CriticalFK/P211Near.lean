import CriticalFK.P211Prop
import CriticalFK.P211Arc

/-! P211: near a point of the half-layer inside a node there are walls through it; a crosscut lies on one wall. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

/-- A wall around a half-cell of the node with two contacts with the outside. -/
def PW (N : HalfNode) (V : Wall) : Prop := ∃ q i, CellIndex N.domain (HL N) i ∧ V.side q = onSphere (ch N i).domain ∧
  ∃ u w, u ≠ w ∧ u ∈ V.loop.trace ∧ w ∈ V.loop.trace ∧ u ∉ onSphere N.domain ∧ w ∉ onSphere N.domain

theorem trace_of_side {V : Wall} (hV : V.Valid) {q : Side} {E : Window} (hb : Bornology.IsBounded (points E))
    (h : V.side q = onSphere E) : V.loop.trace = pt '' frontier (points E) := by
  obtain ⟨B, hB⟩ := P205.side_twoSides hV q
  rw [← hB.frontierA, h, frontier_onSphere hb]

theorem trace_of_side' {V : Wall} (hV : V.Valid) {q : Side} {E : Window}
    (h : V.side q = onSphere E) : V.loop.trace = frontier (onSphere E) := by
  obtain ⟨B, hB⟩ := P205.side_twoSides hV q
  rw [← hB.frontierA, h]

theorem mem_front {E : Window} {z : ℂ} (h : z ∈ closure (points E)) (hn : z ∉ points E) :
    z ∈ frontier (points E) := P212.mem_fr.2 ⟨h, hn⟩

section
variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {N : HalfNode} (h2 : Two N) (hl : Link N)
  (hb : Bornology.IsBounded (points N.domain)) {b : Bool}
  (hE : ∀ i, CellIndex N.domain (HL N) i → (ch N i).mean = N.mean + sg b → EW S (ch N i).domain)
include hS h2 hb

theorem pw_sub {V : Wall} (hV : Occurs S V) (h : PW N V) : V.loop.trace ⊆ pt '' (HL N).trace := by
  obtain ⟨q, i, hi, he, -⟩ := h
  have hbi : Bornology.IsBounded (points (ch N i).domain) := hb.subset (P202.cell_le' _ _ _)
  rw [trace_of_side (P202.valid_of hS hV) hbi he]
  exact image_mono (frontier_cell h2.A.frontier i)

include hl hE

/-- Near a point of the node, the half-layer is covered by finitely many walls. -/
theorem near_fin {z : ℂ} (hz : z ∈ points N.domain) : ∃ O : Set Sph, IsOpen O ∧ pt z ∈ O ∧ O ⊆ onSphere N.domain ∧
    ∃ A : Set ℕ, A.Finite ∧ ∀ y : ℂ, pt y ∈ O → y ∈ (HL N).trace →
      ∃ m ∈ A, ∃ V, S m = some V ∧ PW N V ∧ pt y ∈ V.loop.trace := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 (isOpen_onSphere N.domain) (pt z) ⟨z, hz, rfl⟩
  set r := r₀ / 3 with hr
  have hr0 : 0 < r := by positivity
  let A : Set ℕ := {m | ∃ V, S m = some V ∧ r ≤ V.loop.diameter}
  have hA : A.Finite := hS.2.2.1 r hr0
  refine ⟨ball (pt z) r, isOpen_ball, mem_ball_self hr0, (ball_subset_ball (by simp only [hr]; linarith)).trans hball,
    A, hA, fun y hy hyA => ?_⟩
  let F : Set Sph := ⋃ m ∈ A, {x | ∃ V, S m = some V ∧ PW N V ∧ x ∈ V.loop.trace}
  have hF : IsClosed F := by
    refine hA.isClosed_biUnion fun m ⟨V, hV, _⟩ => ?_
    by_cases hp : PW N V
    · have : {x | ∃ V, S m = some V ∧ PW N V ∧ x ∈ V.loop.trace} = V.loop.trace := by
        ext x
        refine ⟨fun ⟨V', h1, _, h3⟩ => ?_, fun h => ⟨V, hV, hp, h⟩⟩
        rw [hV] at h1; cases h1; exact h3
      rw [this]; exact P209.isClosed_trace _
    · have : {x | ∃ V, S m = some V ∧ PW N V ∧ x ∈ V.loop.trace} = ∅ := by
        refine eq_empty_of_forall_notMem fun x ⟨V', h1, h2, _⟩ => ?_
        rw [hV] at h1; cases h1; exact hp h2
      rw [this]; exact isClosed_empty
  have hmem : pt y ∈ F := by
    rw [← hF.closure_eq, _root_.mem_closure_iff]
    intro G hG hyG
    have hyN : y ∈ points N.domain := pt_mem.1 (hball (ball_subset_ball (by simp only [hr]; linarith) hy))
    obtain ⟨n, hn1, hn2⟩ := P201.exists_bl (((hG.inter isOpen_ball).preimage cont_pt).inter N.domain.isOpen)
      (z := y) ⟨⟨hyG, hy⟩, hyN⟩
    obtain ⟨i, k, l, hi, hm, ⟨m, hm1, hm2⟩, hd, hk, hl⟩ := hl b n (fun w hw => (hn2 hw).2) ⟨y, hyA, hn1⟩
    obtain ⟨V, hV, q, he⟩ := hE i hi hm
    have hVv := P202.valid_of hS hV
    have hsub := P214.cell_subset N.domain (HL N) i
    have hEN : points (ch N i).domain ⊆ points N.domain := hsub.trans sdiff_subset
    have htr := trace_of_side hVv (hb.subset hEN) he
    obtain ⟨x, hx1, hx2⟩ := meets_frontier (P201.bl_conn n) (ch N i).domain.isOpen ⟨_, hm2, hm1⟩
      ⟨y, hn1, fun h => (hsub h).2 hyA⟩
    have hx : pt x ∈ V.loop.trace := htr ▸ ⟨x, hx2, rfl⟩
    have hcon : ∀ k, ¬ closure (points ((ch N i).domain ⊓ P201.bl k)) ⊆ points N.domain →
        ∃ u : ℂ, u ∈ closure (P201.bl k : Set ℂ) ∧ pt u ∈ V.loop.trace ∧ pt u ∉ onSphere N.domain := fun k hk => by
      obtain ⟨u, hu, huN⟩ := not_subset.1 hk
      refine ⟨u, closure_mono inter_subset_right hu, htr ▸ ⟨u, mem_front (closure_mono inter_subset_left hu)
        fun h => huN (hEN h), rfl⟩, fun h => huN (pt_mem.1 h)⟩
    obtain ⟨u, hu1, hu2, hu3⟩ := hcon k hk
    obtain ⟨w, hw1, hw2, hw3⟩ := hcon l hl
    have hne : pt u ≠ pt w := fun h => disjoint_left.1 hd hu1 (inj_pt h ▸ hw1)
    obtain ⟨m, hm⟩ := hV
    refine ⟨pt x, (hn2 hx1).1.1, mem_iUnion₂.2 ⟨m, ⟨V, hm, ?_⟩, V, hm, ⟨q, i, hi, he, _, _, hne, hu2, hw2, hu3, hw3⟩, hx⟩⟩
    have h5 : dist (pt x) (pt u) ≤ V.loop.diameter :=
      dist_le_diam_of_mem (P209.isClosed_trace _).isCompact.isBounded hx hu2
    have h6 : dist (pt x) (pt z) < r := (hn2 hx1).1.2
    have h7 : r₀ ≤ dist (pt u) (pt z) := not_lt.1 fun h => hu3 (hball h)
    have h8 := dist_triangle_left (pt u) (pt z) (pt x)
    have h9 : r₀ = 3 * r := by simp only [hr]; ring
    linarith
  obtain ⟨m, hm, V, h⟩ := mem_iUnion₂.1 hmem
  exact ⟨m, hm, V, h⟩

/-- **A canonical crosscut lies on one wall.** -/
theorem crosscut_wall {a : Curve} (ha : CanonicalCrosscut N a) : ∃ V, Occurs S V ∧ a.trace ⊆ V.loop.trace := by
  obtain ⟨hcr, hsub⟩ := ha
  have hpt : ∀ x ∈ a.openTrace, ∃ z, z ∈ points N.domain ∧ z ∈ (HL N).trace ∧ pt z = x := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hcr.2.1 hx
    exact ⟨z, hz, pt_mem.1 (hsub (openTrace_subset a hx)), rfl⟩
  have hmid : a.run (1 / 2) ∈ a.openTrace := ⟨1 / 2, by norm_num, rfl⟩
  obtain ⟨z₀, hz₀, hz₀A, e₀⟩ := hpt _ hmid
  obtain ⟨O, -, hO, -, A, -, hcov⟩ := near_fin hS h2 hl hb hE hz₀
  obtain ⟨m₀, -, V₀, hV₀, -, hzV⟩ := hcov z₀ hO hz₀A
  have hV₀' : Occurs S V₀ := ⟨m₀, hV₀⟩
  refine ⟨V₀, hV₀', ?_⟩
  have hcl : IsClosed V₀.loop.trace := P209.isClosed_trace _
  have hpre : IsPreconnected a.openTrace :=
    isPreconnected_Ioo.image _ (Lib.N17_2Window.continuous_run a).continuousOn
  have hopen : a.openTrace ⊆ V₀.loop.trace := by
    set u : Set Sph := interior {y | y ∈ a.openTrace → y ∈ V₀.loop.trace}
    have hc : a.openTrace ⊆ u ∪ (V₀.loop.trace)ᶜ := fun y hy => by
      by_cases h : y ∈ V₀.loop.trace
      swap; · exact Or.inr h
      refine Or.inl (mem_interior_iff_mem_nhds.2 ?_)
      obtain ⟨z, hz, hzA, rfl⟩ := hpt y hy
      obtain ⟨O, hO1, hO2, -, A, hA, hcov⟩ := near_fin hS h2 hl hb hE hz
      let G : Set Sph := ⋃ m ∈ A, {x | ∃ V, S m = some V ∧ V.loop ≠ V₀.loop ∧ x ∈ V.loop.trace}
      have hG : IsClosed G := by
        refine hA.isClosed_biUnion fun m _ => ?_
        by_cases hp : ∃ V, S m = some V ∧ V.loop ≠ V₀.loop
        · obtain ⟨V, hV, hne⟩ := hp
          have : {x | ∃ V, S m = some V ∧ V.loop ≠ V₀.loop ∧ x ∈ V.loop.trace} = V.loop.trace := by
            ext x
            refine ⟨fun ⟨V', h1, _, h3⟩ => ?_, fun h => ⟨V, hV, hne, h⟩⟩
            rw [hV] at h1; cases h1; exact h3
          rw [this]; exact P209.isClosed_trace _
        · have : {x | ∃ V, S m = some V ∧ V.loop ≠ V₀.loop ∧ x ∈ V.loop.trace} = ∅ :=
            eq_empty_of_forall_notMem fun x ⟨V', h1, h2, _⟩ => hp ⟨V', h1, h2⟩
          rw [this]; exact isClosed_empty
      have hzG : pt z ∉ G := fun hx => by
        obtain ⟨m, -, V, hV, hne, hx⟩ := mem_iUnion₂.1 hx
        exact (P202.disj_of hS ⟨m, hV⟩ hV₀' hne).le_bot ⟨hx, h⟩
      filter_upwards [hO1.mem_nhds hO2, hG.isOpen_compl.mem_nhds hzG] with x hx1 hx2 hx
      obtain ⟨w, -, hwA, rfl⟩ := hpt x hx
      obtain ⟨m, hm, V, hV, -, hwV⟩ := hcov w hx1 hwA
      by_cases he : V.loop = V₀.loop
      · exact he ▸ hwV
      · have hG' : pt w ∈ G := mem_iUnion₂.2 ⟨m, hm, V, hV, he, hwV⟩
        exact absurd hG' hx2
    have hd : a.openTrace ∩ (u ∩ (V₀.loop.trace)ᶜ) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and, mem_compl_iff, not_not]
      exact fun hy hu => interior_subset hu hy
    rcases isPreconnected_iff_subset_of_disjoint.1 hpre u _ isOpen_interior hcl.isOpen_compl hc hd with h | h
    · exact fun y hy => interior_subset (h hy) hy
    · exact absurd (e₀ ▸ hzV) (h hmid)
  exact (P206.trace_subset_closure_openTrace a).trans (closure_minimal hopen hcl)

/-- **Every point of the half-layer in the node lies on a canonical crosscut.** -/
theorem exists_canonical {z : ℂ} (hz : z ∈ points N.domain) (hzA : z ∈ (HL N).trace) :
    ∃ a, CanonicalCrosscut N a ∧ pt z ∈ a.trace := by
  obtain ⟨O, -, hO, -, A, -, hcov⟩ := near_fin hS h2 hl hb hE hz
  obtain ⟨m, -, V, hV, hP, hzV⟩ := hcov z hO hzA
  have hV' : Occurs S V := ⟨m, hV⟩
  have hsub := pw_sub hS h2 hb hV' hP
  obtain ⟨q, i, hi, he, u, w, hne, hu, hw, huN, hwN⟩ := hP
  have hcl : V.loop.trace ⊆ closure (onSphere N.domain) := by
    rw [closure_onSphere hb]
    exact hsub.trans (image_mono h2.A.closure)
  obtain ⟨a, h1, h3, h4⟩ := arc_through (P202.valid_of hS hV') (isOpen_onSphere N.domain) hcl hzV
    (show pt z ∈ onSphere N.domain from ⟨z, hz, rfl⟩)
    hu hw huN hwN hne
  exact ⟨a, ⟨h1, h3.trans hsub⟩, h4⟩
end
end CriticalFK.P211
