import CriticalFK.P611Paste
import CriticalFK.P611Hole
import CriticalFK.P611Nodes

/-! P611, part 8: **all cuts of a round** (`E2_tree`), by induction from the last line to the trunk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (closedH inSurface Weldable2)
open CriticalFK.P439 (hole hole_sub pt_closed pt_value mem_hole)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P611
open ST3 (LoopCollection Occurrence occurrenceLoop)
open S49 (flat Reader Reads nodeLists SameOff offPath OnPath pathBead SplitLoops inNode StartHole Clear)

/-- The hole `K` with its root `ξ` in the chart of `w`, seen in the chart of the node `v` as `L` with the root `η`; `Γ` are the loops there. -/
structure Track (w v : S44.Node) (Γ : LoopCollection) (K L : Set ℂ) (ξ η : ℂ) : Prop where
  chart : ∃ E : SphereMap, ContinuousOn E (closure half) ∧ MapsTo E (closure half) (closure half) ∧ w.chart = v.chart ∘ E ∧
    hole L = E '' hole K ∧ L = flat (E '' hole K) ∧ pt η = E (pt ξ)
  closed : IsClosed L
  mem : η ∈ closedH
  tidy : Tidy Γ L

/-- The clauses of `GoodPath` for one node. -/
def GoodNode (R : Reader) (𝒞 : Set (Set ℂ)) (s : Side) (n : ℕ) (v : S44.Node) : Prop :=
  S41.IsCut 2 (S41.Cut.raw (v.duo.1, S44.nodeLine s n v.duo.2)) (nodeLists s n v) ∧
    Weldable2 (S41.Cut.weld (v.duo.1, S44.nodeLine s n v.duo.2) (nodeLists s n v)) ∧ (S44.nodeLine s n v.duo.2).finiteTrace ∈ 𝒞 ∧
    (R.node s n v.duo).IsSimpleDisjoint ∧ SplitLoops (R.node s n v.duo) (nodeLists s n v) (R.piece s n v)

/-- From a piece to its node, for one surface. -/
theorem Track.step {R : Reader} {𝒞 : Set (Set ℂ)} {s : Side} {n : ℕ} {v u w : S44.Node} (hv : GoodNode R 𝒞 s n v) {t : Side} {k : ℕ} (hu : IsNext s n v t k u)
    {K L : Set ℂ} {ξ η : ℂ} (h : Track w u (R.piece s n v t k) K L ξ η) :
    Track w v (R.node s n v.duo) K (inSurface ((nodeLists s n v t).piece k) L) ξ (localCoord ((nodeLists s n v t).piece k).F η) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  have hp := piece_of (x := S41.Cut.weld (v.duo.1, S44.nodeLine s n v.duo.2) (nodeLists s n v)) h1 hu.1
  obtain ⟨_, _, c⟩ := S12E2.piece_chart hp
  obtain ⟨E, e1, e2, e3, e4, e5, e6⟩ := h.chart
  have hm : MapsTo ((nodeLists s n v t).piece k).F (closure half) (closure half) := fun z hz =>
    closure_mono (fun z hz => (S12E2.piece_sub hp hz).1) (S12E2.chart_closure c ▸ mem_image_of_mem _ hz)
  have hη := pt_value (piece_fin h2 hp (pt_closed.2 h.mem) (OnePoint.coe_ne_infty η))
  refine ⟨⟨((nodeLists s n v t).piece k).F ∘ E, c.1.2.comp e1 e2, hm.comp e2, ?_, ?_, ?_, ?_⟩, isClosed_closure.preimage OnePoint.continuous_coe, ?_,
    Tidy.step h2 h1 h5 h4 hu.1 h.tidy⟩
  · rw [e3, hu.2.2]; rfl
  · rw [hole_surface h2 hp, e4, image_comp]
  · rw [surface_eq hp, e4, image_comp]
  · exact hη.trans (congrArg _ e6)
  · have h6 := hm (pt_closed.2 h.mem)
    rw [← hη] at h6; exact pt_closed.1 h6

/-- The two surfaces of the nodes `v`, `v'` agree outside the images of the holes. -/
def Join (w w' v v' : S44.Node) (Γ Γ' : LoopCollection) (K K' : Set ℂ) (ξ ξ' : ℂ) : Prop := ∃ L L' η η' ψ,
  DMatch (v.duo.1, Γ) (v'.duo.1, Γ') L L' η η' ψ ∧ Track w v Γ K L ξ η ∧ Track w' v' Γ' K' L' ξ' η'

/-- **One step**: from the piece on the way to the node. -/
theorem Join.step {R : Reader} (hR : Reads R) {𝒞 : Set (Set ℂ)} (h𝒞 : S41.RemClass 𝒞) {x y : S44.Duo} {s : Side} {σ : List ℕ}
    (ho : ∀ i, SameOff (offPath s σ x i) (offPath s σ y i)) {n : ℕ} (hn : n ≤ σ.length) {v v' : S44.Node}
    (hv : pathBead s σ x n = some v) (hv' : pathBead s σ y n = some v') (gv : GoodNode R 𝒞 s n v) (gv' : GoodNode R 𝒞 s n v')
    {t : Side} {k : ℕ} (hon : ∀ t' j, OnPath s σ n t' j → ((nodeLists s n v t').out j).isSome → (t', j) = (t, k)) {u u' w w' : S44.Node}
    (hu : IsNext s n v t k u) (hu' : IsNext s n v' t k u') {K K' : Set ℂ} {ξ ξ' : ℂ}
    (h : Join w w' u u' (R.piece s n v t k) (R.piece s n v' t k) K K' ξ ξ') :
    Join w w' v v' (R.node s n v.duo) (R.node s n v'.duo) K K' ξ ξ' := by
  obtain ⟨L, L', η, η', ψ, M, T, T'⟩ := h
  have S := T.step gv hu
  have S' := T'.step gv' hu'
  rw [hu.2.1, hu'.2.1] at M
  obtain ⟨g1, g2, g3, g4, g5⟩ := gv
  obtain ⟨g1', g2', g3', g4', g5'⟩ := gv'
  obtain ⟨φ, hφ⟩ := E2_paste_repaired (v.duo.1, R.node s n v.duo) (v'.duo.1, R.node s n v'.duo) _ _ _ _ _ _ g1 g1' g2 g2' (h𝒞 _ g3 _ g3') g5 g5' t k hu.1
    (fun t' j => by
      obtain ⟨h1, h2, h3⟩ := off_lists hR ho hn hv hv' t' j
      exact ⟨h1, h2, fun hne hs => h3 (fun hp => hne (hon t' j hp hs)) hs⟩)
    L L' η η' ψ T.mem T'.mem M (S.tidy.clear S.closed) (S'.tidy.clear S'.closed)
  exact ⟨_, _, _, _, φ, hφ, S, S'⟩

/-- The hole at the start in one chart. -/
theorem track_start {w : S44.Node} {Γ : LoopCollection} {K : Set ℂ} {ξ : ℂ} (hK : IsClosed K) (hKc : K ⊆ closedH) (hξ : ξ ∈ closedH) (hT : Tidy Γ K) :
    Track w w Γ K K ξ ξ where
  chart := ⟨id, continuousOn_id, mapsTo_id _, rfl, (image_id _).symm, by
    rw [image_id]; ext z; exact ⟨fun h => (mem_hole hK).2 ⟨h, hKc h⟩, fun h => ((mem_hole hK).1 h).1⟩, rfl⟩
  closed := hK
  mem := hξ
  tidy := hT

theorem tidy_start {R : Reader} {s : Side} {n : ℕ} {u : S44.Duo} (hh : ∀ i : Occurrence (R.cell s n u), (occurrenceLoop i).IsSimple ∧ (occurrenceLoop i).trace ⊆ closure half)
    {K : Set ℂ} (h : (Even n ∧ K = closedH) ∨ (IsCompact K ∧ K ⊆ H)) (C : Clear (R.cell s n u) K) : Tidy (R.cell s n u) K := by
  rcases h with ⟨he, rfl⟩ | ⟨h1, h2⟩
  · refine tidy_whole (fun i => (hh i).2) ?_
    have e : R.cell s n u = S49.withEdge (R.disk (Reader.level s n u)) := ite_eq_left he
    rw [e]
    obtain ⟨b, -, -, hb⟩ := withEdge_spec (R.disk (Reader.level s n u))
    exact ⟨_, hb⟩
  · exact tidy_inside (fun i => (hh i).2) (fun i => (hh i).1) h1 h2 C

/-- In the first half-plane the hole is the set of the statement. -/
theorem track_end {w : S44.Node} {l : ℝ} {x : S44.Duo} {Γ : LoopCollection} {K L : Set ℂ} {ξ η : ℂ} (h : Track w ⟨l, x, id⟩ Γ K L ξ η) :
    L = inNode w K ∧ η = localCoord w.chart ξ := by
  obtain ⟨E, e1, -, e3, -, e5, e6⟩ := h.chart
  have e3 : w.chart = E := e3
  constructor
  · have hc : ContinuousOn E (hole K) := e1.mono (hole_sub K)
    rw [e5, inNode, e3]
    congr 1
    refine Subset.antisymm hc.image_closure (closure_minimal (image_mono subset_closure) ?_)
    exact ((isClosed_closure (s := pt '' (K ∩ closedH))).isCompact.image_of_continuousOn hc).isClosed
  · show η = value (w.chart (pt ξ))
    rw [e3, ← e6]; rfl

/-- **E2_tree** with the repaired definitions. No hypotheses. -/
theorem E2_tree_repaired : E2_tree := by
  intro R hR 𝒞 h𝒞 x y s σ hσ gx gy ho w w' hw hw' K K' ξ ξ' φ hst M
  have hN : σ.length ≠ 0 := fun h => hσ (List.length_eq_zero_iff.1 h)
  have good : ∀ {x : S44.Duo}, GoodPath R 𝒞 s σ x → ∀ n ≤ σ.length, ∃ v, pathBead s σ x n = some v ∧ GoodNode R 𝒞 s n v ∧
      (n = σ.length → ∀ k, ((nodeLists s n v s).out k).isSome → k = 0) := fun g n hn => by
    obtain ⟨v, h1, h2, h3, h4, h5, h6, h7⟩ := g n hn
    exact ⟨v, h1, ⟨h2, h3, h4, h5, h6⟩, h7⟩
  -- the last line
  have last : ∀ v v', pathBead s σ x σ.length = some v → pathBead s σ y σ.length = some v' →
      Join w w' v v' (R.node s σ.length v.duo) (R.node s σ.length v'.duo) K K' ξ ξ' := by
    intro v v' hv hv'
    obtain ⟨_, e, gv, h0⟩ := good gx _ le_rfl
    obtain rfl := Option.some.inj (hv.symm.trans e)
    obtain ⟨_, e', gv', h0'⟩ := good gy _ le_rfl
    obtain rfl := Option.some.inj (hv'.symm.trans e')
    have nx := last_cell hσ hv (h0 rfl) hw
    have nx' := last_cell hσ hv' (h0' rfl) hw'
    refine Join.step hR h𝒞 ho le_rfl hv hv' gv gv' (t := s) (k := 0) (fun t' j hp hs => ?_) nx nx' ?_
    · have ht : t' = s := by unfold OnPath at hp; rwa [ite_eq_right (lt_irrefl _)] at hp
      subst ht
      rw [h0 rfl j hs]
    · have cl : ∀ {v w : S44.Node}, GoodNode R 𝒞 s σ.length v → IsNext s σ.length v s 0 w → ∀ i : Occurrence (R.cell s σ.length w.duo),
          (occurrenceLoop i).IsSimple ∧ (occurrenceLoop i).trace ⊆ closure half := fun g nx => by
        rw [← cell_next hN nx]
        obtain ⟨b, hb⟩ := g.2.2.2.2.1 s 0 nx.1
        exact fun i => ⟨(hb i).1, (hb i).2.1⟩
      rw [cell_next hN nx, cell_next hN nx']
      have hξ' : ξ' ∈ closedH := by
        rcases M.root.2 with ⟨-, h⟩ | ⟨-, rfl⟩ | ⟨t, _, r', -, -, -, rfl, -⟩
        · exact le_of_lt (show 0 < ξ'.im from h)
        · show (0 : ℝ) ≤ (0 : ℂ).im; simp
        · exact P439.sgn_im t r'
      have hξ : ξ ∈ closedH := by
        rcases M.root.2 with ⟨h, -⟩ | ⟨rfl, -⟩ | ⟨t, r, _, -, -, rfl, -⟩
        · exact le_of_lt (show 0 < ξ.im from h)
        · show (0 : ℝ) ≤ (0 : ℂ).im; simp
        · exact P439.sgn_im t r
      have hs : ((Even σ.length ∧ K = closedH) ∨ (IsCompact K ∧ K ⊆ H)) ∧ ((Even σ.length ∧ K' = closedH) ∨ (IsCompact K' ∧ K' ⊆ H)) := by
        rcases hst with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, h4, -⟩
        · exact ⟨Or.inl ⟨h1, h2⟩, Or.inl ⟨h1, h3⟩⟩
        · exact ⟨Or.inr ⟨h1, h2⟩, Or.inr ⟨h3, h4⟩⟩
      have sub : ∀ {K : Set ℂ}, (Even σ.length ∧ K = closedH) ∨ (IsCompact K ∧ K ⊆ H) → K ⊆ closedH := fun h => by
        rcases h with ⟨-, rfl⟩ | ⟨-, h⟩
        · exact Subset.rfl
        · exact fun z hz => le_of_lt (show 0 < z.im from h hz)
      exact ⟨K, K', ξ, ξ', φ, M, track_start M.surf.closed.1 (sub hs.1) hξ (tidy_start (cl gv nx) hs.1 M.clear.1),
        track_start M.surf.closed.2 (sub hs.2) hξ' (tidy_start (cl gv' nx') hs.2 M.clear.2)⟩
  -- down to the trunk
  have all : ∀ m n, n + m = σ.length → ∀ v v', pathBead s σ x n = some v → pathBead s σ y n = some v' →
      Join w w' v v' (R.node s n v.duo) (R.node s n v'.duo) K K' ξ ξ' := by
    intro m
    induction m with
    | zero => intro n hn; obtain rfl : n = σ.length := hn; exact last
    | succ m ih =>
      intro n hn v v' hv hv'
      have hlt : n < σ.length := by omega
      obtain ⟨_, e, gv, -⟩ := good gx n hlt.le
      obtain rfl := Option.some.inj (hv.symm.trans e)
      obtain ⟨_, e', gv', -⟩ := good gy n hlt.le
      obtain rfl := Option.some.inj (hv'.symm.trans e')
      obtain ⟨u, hu, -⟩ := good gx (n + 1) hlt
      obtain ⟨u', hu', -⟩ := good gy (n + 1) hlt
      have nx := next_bead hlt hv hu
      have nx' := next_bead hlt hv' hu'
      refine Join.step hR h𝒞 ho hlt.le hv hv' gv gv' (t := if n = 0 then s else s.opp) (fun t' j hp _ => Prod.ext (on_next hlt hp).1 (on_next hlt hp).2) nx nx' ?_
      rw [node_next nx, node_next nx']
      exact ih (n + 1) (by omega) u u' hu hu'
  have p0 : ∀ x, pathBead s σ x 0 = some ⟨0, x, id⟩ := fun x => by simp [pathBead, S44.bead]
  obtain ⟨L, L', η, η', ψ, h1, T, T'⟩ := all σ.length 0 (by simp) _ _ (p0 x) (p0 y)
  obtain ⟨rfl, rfl⟩ := track_end T
  obtain ⟨rfl, rfl⟩ := track_end T'
  exact ⟨ψ, h1⟩

end CriticalFK.P611
