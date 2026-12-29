import CriticalFK.P2177Same
import CriticalFK.P2177Slices
import CriticalFK.P2153Plan
import CriticalFK.P1692
import CriticalFK.P1867

/-! P2177: **`P2153.Gap2`** (sizes of one piece). `sized_of`: at two good samples whose inputs are linked, the limits of the rows of two partner pieces are named by their parts, and `P2177Same` says that they are equal. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2177
open I01 S08 P1548 P2153
open P1153 (path)
open P966 (cutPath lft)
open P1995 (TreeName Picks)
open P2036 (nd)
open P2148 (Link tt Fine)

theorem agree_of {X : Type} [TopologicalSpace X] [T2Space X] {f g : ℕ → X} {a b : X} (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto g atTop (𝓝 b)) (e : a = b) : Agree f g :=
  fun _ _ h h' => (tendsto_nhds_unique h ha).trans (e.trans (tendsto_nhds_unique hb h'))

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {W : Window} {V V' : S12.Address → K13.Visit}

theorem node_at {ω : Ω} {u : MosaicMarks} (S : Site y ω u) {v : SurfaceInput} (e : surfaceInput y ω = v) (a : S12.Address) : P598.nodeAt v a = some (nd v a) := by
  subst e; exact (P2066.facts_of S.fit).node_at a

theorem fine_at {ω : Ω} {u : MosaicMarks} (S : Site y ω u) {v : SurfaceInput} (e : surfaceInput y ω = v) : P2067.TreeFine v := by
  subst e; exact P2135.tree_fine S.fit

theorem chunk_span {ω : Ω} {u : MosaicMarks} {h i : ℕ} (hl : P1311.Legal y.primary ω u h) {r : MosaicRequest} {t t' : MosaicTime} (hr : (mosaicRequests h)[i]? = some r)
    (hk : (∃ A ε, r = .chunk A ε t t') ∨ r = .central t t') {e f : Cut} (he : ReadsCut u t e) (hf : ReadsCut u t' f) : 0 ≤ e.pos ∧ e.pos ≤ f.pos ∧ f.pos ≤ 1 := by
  obtain ⟨j₀, h0⟩ := (hl.at hr).exists
  rw [← cut_pos he, ← cut_pos hf]
  rcases hk with ⟨A, ε, rfl⟩ | rfl
  · obtain ⟨-, -, -, -, h2, h1⟩ := P2135.chunk_cuts h0
    exact ⟨(P1514.cuts_nonneg (.inl rfl) h0).1, h1.le, h2⟩
  · obtain ⟨-, -, -, -, h2, h1⟩ := P2135.central_cuts h0
    exact ⟨(P1514.cuts_nonneg (.inr ⟨t, t', rfl⟩) h0).1, h1.le, h2⟩

/-- **Partner pieces have equal sizes.** -/
theorem sized_of {b b' : Block Ω} (S : Site y b.ω b.u) (S' : Site y b'.ω b'.u) (hc : ∀ᶠ j in atTop, b.e.1.Realized (y.primary.finite j b.ω) (y.primary.scale j) b.u)
    (hc' : ∀ᶠ j in atTop, b'.e.1.Realized (y.primary.finite j b'.ω) (y.primary.scale j) b'.u) (e : surfaceInput y b.ω = b.r.1.1) (e' : surfaceInput y b'.ω = b'.r.1.1)
    (L : Link W (tt b.r) (tt b'.r) V V') {i i' : ℕ} {P P' : Part} (h1 : Reads b.r.1.1 (mosaicRequests b.h) b.u i P) (h2 : Reads b'.r.1.1 (mosaicRequests b'.h) b'.u i' P')
    (h3 : SamePart (points W) b.r b'.r P P') (hin : body b.r P ⊆ pt '' points W) : Sized y b b' i i' := by
  have F := fine_at S e
  have F' := fine_at S' e'
  have hl : P1311.Legal y.primary b.ω b.u b.h := hc.mono fun j hj => hj.1.2.1
  have hl' : P1311.Legal y.primary b'.ω b'.u b'.h := hc'.mono fun j hj => hj.1.2.1
  have T : P2067.Toured (surfaceInput y b.ω) b.r.2 V := e ▸ L.one.good.tour
  have T' : P2067.Toured (surfaceInput y b'.ω) b'.r.2 V' := e' ▸ L.two.good.tour
  cases P <;> cases P' <;> try exact h3.elim
  · -- passages
    obtain ⟨A, t, t₁, hr, hA, k1, k2⟩ := h1
    obtain ⟨A', t', t₁', hr', hA', k1', k2'⟩ := h2
    obtain ⟨-, -, s, z, s', a1, a2, hlt, a3, a4, hP⟩ := h3
    obtain ⟨s₁, z₁, c1, c2, -, -, d1, d2, d3, d4⟩ := sweep_out S hc (b := _) hr (e ▸ hA)
    obtain ⟨s₂, z₂, c3, c4, -, -, d5, d6, d7, d8⟩ := sweep_out S' hc' (b := _) hr' (e' ▸ hA')
    rw [e] at c1 c2 d2 d3 d4
    rw [e'] at c3 c4 d6 d7 d8
    obtain rfl := P2148.at_only F (stop_from F c1 k1) a1
    obtain rfl := P2148.at_only F (stop_to F c2 k2) a2
    obtain rfl := P2148.at_only F' (stop_from F' c3 k1') a3
    obtain rfl := P2148.at_only F' (stop_to F' c4 k2') a4
    have hspan := (P2148.sweep_bulk F a1 a2).symm.subset.trans hin
    have key := passage_path (node_at S e _) (node_at S' e' _) hP hlt hspan
    have end_eq := congrArg (fun w : S12.SidePath => w (z₁ - s₁)) key
    have side : ∀ k : Fin 2, lft (path (nd b.r.1.1 _)) z₁ k - path (nd b.r.1.1 _) s₁ k = lft (path (nd b'.r.1.1 _)) (s₂ + (z₁ - s₁)) k - path (nd b'.r.1.1 _) s₂ k := fun k => by
      have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p k) end_eq
      change P966.cutFun _ _ _ _ k = P966.cutFun _ _ _ _ k at h
      unfold P966.cutFun at h
      rwa [ite_eq_right (by rw [add_tsub_cancel_of_le hlt.le]; exact lt_irrefl _), ite_eq_right (lt_irrefl _)] at h
    refine ⟨fun h => ?_, fun _ => ⟨agree_of d3 d7 (side 0), agree_of d4 d8 (side 1), agree_of d1 d5 ?_, agree_of d2 d6 key⟩, fun h => ?_⟩
    · simp [Block.isChunk, show (mosaicRequests b.e.1.key.requests)[i]? = _ from hr, MosaicRequest.isChunk] at h
    · rw [NNReal.coe_add, NNReal.coe_sub hlt.le]; ring
    · simp [retainedTerminal, hr] at h
  · -- what is left
    obtain ⟨A, t, hr, hA, k1⟩ := h1
    obtain ⟨A', t', hr', hA', k1'⟩ := h2
    obtain ⟨-, s, s', a1, a3, hP⟩ := h3
    obtain ⟨s₁, c1, al, d1⟩ := terminal_out S hc (b := _) hr (e ▸ hA)
    obtain ⟨s₂, c3, -, d5⟩ := terminal_out S' hc' (b := _) hr' (e' ▸ hA')
    rw [e] at c1 d1 al
    rw [e'] at c3 d5
    obtain rfl := P2148.at_only F (stop_from F c1 k1) a1
    obtain rfl := P2148.at_only F' (stop_from F' c3 k1') a3
    have key := end_sides (node_at S e _) (node_at S' e' _) hP al
    refine ⟨fun h => ?_, fun h => ?_, fun _ => agree_of d1 d5 (congrArg₂ (· + ·) (key 0) (key 1))⟩
    · simp [Block.isChunk, show (mosaicRequests b.e.1.key.requests)[i]? = _ from hr, MosaicRequest.isChunk] at h
    · simp [Block.isSweep, show (mosaicRequests b.e.1.key.requests)[i]? = _ from hr, MosaicRequest.isSweep] at h
  · -- bridges have no size
    obtain ⟨A, ε, hr, -⟩ := h1
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp [Block.isChunk, show (mosaicRequests b.e.1.key.requests)[i]? = _ from hr, MosaicRequest.isChunk] at h
    · simp [Block.isSweep, show (mosaicRequests b.e.1.key.requests)[i]? = _ from hr, MosaicRequest.isSweep] at h
    · simp [retainedTerminal, hr] at h
  · -- slices
    obtain ⟨A, ε, t, t₁, hr, hA, hn, k1, k2⟩ := h1
    obtain ⟨A', ε', t', t₁', hr', hA', hn', k1', k2'⟩ := h2
    have o := chunk_span hl hr (.inl ⟨_, _, rfl⟩) k1 k2
    have o' := chunk_span hl' hr' (.inl ⟨_, _, rfl⟩) k1' k2'
    have d := chunk_out S hc hr (e ▸ hA) T (e ▸ hn)
    have d' := chunk_out S' hc' hr' (e' ▸ hA') T' (e' ▸ hn')
    rw [cut_pos k1, cut_pos k2] at d
    rw [cut_pos k1', cut_pos k2'] at d'
    have key := slice_same L h3 hin (by obtain ⟨_, ⟨_, c, -, q1, q2, -⟩, -⟩ := hn; exact ⟨c, q1, q2⟩) o.1 o.2.1 o.2.2 o'.1 o'.2.1 o'.2.2
    rw [← e, ← e'] at key
    refine ⟨fun _ => agree_of d d' key, fun h => ?_, fun h => ?_⟩
    · simp [Block.isSweep, show (mosaicRequests b.e.1.key.requests)[i]? = _ from hr, MosaicRequest.isSweep] at h
    · simp [retainedTerminal, hr] at h
  · -- the central ring
    obtain ⟨t, t₁, hr, k1, k2⟩ := h1
    obtain ⟨t', t₁', hr', k1', k2'⟩ := h2
    have o := chunk_span hl hr (.inr rfl) k1 k2
    have o' := chunk_span hl' hr' (.inr rfl) k1' k2'
    have d := central_out S hc hr
    have d' := central_out S' hc' hr'
    rw [cut_pos k1, cut_pos k2] at d
    rw [cut_pos k1', cut_pos k2'] at d'
    have key := central_same L h3 hin o.1 o.2.1 o.2.2 o'.1 o'.2.1 o'.2.2
    rw [← e, ← e'] at key
    refine ⟨fun _ => agree_of d d' key, fun h => ?_, fun h => ?_⟩
    · simp [Block.isSweep, show (mosaicRequests b.e.1.key.requests)[i]? = _ from hr, MosaicRequest.isSweep] at h
    · simp [retainedTerminal, hr] at h

/-- Almost every sample is good for almost all marks. -/
theorem site_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} (hy : IsSurface κ y) : ∀ᵐ ω ∂y.primary.law, ∀ᵐ u ∂mosaicMarkLaw, Site y ω u := by
  have sf := P599.marks_sfinite
  have hk := P1621.kind_of_surface hy
  have hp := P599.marked_of_surface κ y hy
  obtain ⟨hP, mt, -⟩ := P1468.marked_tree hp
  filter_upwards [P1860.fit_ae h1 h3 hy, Measure.ae_ae_of_ae_prod (P1160.quiet_ae mt ((P1692.base_ae hk h1 h3).mono fun ω h => h.2)), Measure.ae_ae_of_ae_prod (P1867.good_ae h1 h3 hp)] with ω S hq hg
  filter_upwards [hq, hg] with u a b
  exact ⟨S.1, S.2, b.2.1, a, b.2.2⟩

/-- **The task**: sizes of one piece. All hypotheses are named statements. -/
theorem Gap2_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2153.Gap2 := by
  intro Ω _ _ y hy q hq K U W hK hKW hWU
  refine ⟨{ω | ∀ᵐ u ∂mosaicMarkLaw, Site y ω u}, {r | ∃ V, Fine (tt r) V}, site_ae h1 h3 hy, P2148.fine_joint ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3 hy hq, ?_⟩
  rintro ω hω r ⟨V, hV⟩ ω' hω' r' ⟨V', hV'⟩ e e' hTw
  refine ⟨{u | ¬ Site y ω u}, {u | ¬ Site y ω' u}, ae_iff.1 hω, ae_iff.1 hω', fun u hu u' hu' => ?_⟩
  intro c c' J J' π π' H hin H' hπ p i i' P P' hP hP'
  obtain ⟨bound, hb⟩ := H.1.1.2.1
  obtain ⟨bound', hb'⟩ := H'.1.1.2.1
  have pick : ∀ {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} {a : α} {b : β}, List.Forall₂ R l m → l[p]? = some a → m[p]? = some b → R a b := fun h h1 h2 => by
    obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 h2
    exact (List.forall₂_iff_get.1 h).2 p l1 l2
  have g : Site y ω u := not_not.1 hu
  have g' : Site y ω' u' := not_not.1 hu'
  exact sized_of (b := ⟨ω,r,u,c,J,π⟩) (b' := ⟨ω',r',u',c',J',π'⟩) g g' (hb.mono fun j hj => hj.2) (hb'.mono fun j hj => hj.2) e e' (P2148.link_of hWU hV hV' hTw) (pick H.2.2.1 hP.1 hP.2) (pick H'.2.2.1 hP'.1 hP'.2)
    (pick hπ hP.2 hP'.2) (hin P (List.mem_of_getElem? hP.2))

end CriticalFK.P2177
#print axioms CriticalFK.P2177.Gap2_of
#check (CriticalFK.P2177.Gap2_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P2153.Gap2)
