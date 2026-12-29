import CriticalFK.P2271Apart
import CriticalFK.P2271Slices
import CriticalFK.P2205Plan
import CriticalFK.P2203

/-! P2271: **`P2205.Gap4`**, a created interface is a simple curve. For one good sample and one interface: a slice follows one side of one ring with one shift (`P2271Slices`), so its places are different points of a simple loop (`one_ring`);
the new side of a passage: `Pass.simple`. In both cases different numbers have different places, and `rims_of` gives the statement about windows. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2271
open I01 S08 P1548 P2153
open P965 (innerBefore)
open P865 (isRing)
open P2036 (nd)
open P598 (kid)
open P1481 (FaceLike)
open P2203 (blk Ctx Dead Made Cap)
open P2178 (trace SlotAt)
open P2252 (Near)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks} {c : FiniteChartCode} {r : Full} {β : Fin c.blocks} {D : K13.Data} {V : S12.Address → K13.Visit}

/-- A label of a rim has an edge. -/
theorem edge_of {j : ℕ} {a : S12.Address} {ℓ : ℕ} (h : P2203.On (y.primary.finite j ω) a ℓ) : (trace y ω j ℓ).Nonempty := by
  obtain ⟨_, z, -, h⟩ := h
  obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 h
  exact Set.Nonempty.image _ ⟨_, mem_iUnion₂.2 ⟨_, hd, P506.sideOrigin_mem_trace _ _⟩⟩

/-- Different numbers of the interface F have different places. -/
def Simple (y : RawSurfaceData Ω) (ω : Ω) (F : ℕ → List (ℕ × ℕ)) (L : ℝ) : Prop :=
  ∃ f : ℝ → ST1.Sphere, (∀ c, 0 < c → c < L → Near y ω (fun j n ℓ => (ℓ,n) ∈ F j) c (f c)) ∧ ∀ c c', 0 < c → c < c' → c' < L → f c ≠ f c'

theorem scene (C : Ctx y ω u c) (G : P2082.Good (surfaceInput y ω,D) V) (hD : Sharp D) : Scene y ω D V :=
  ⟨C.site.fit, C.site.seen, C.calm.fine, C.calm.ready, P2218.smooth_of C.site.fit C.typ, G, hD⟩

/-- **Slices.** -/
theorem ring_simple (C : Ctx y ω u c) (G : P2082.Good (surfaceInput y ω,D) V) {i k : ℕ} {r₀ : MosaicRequest} (hr : (mosaicRequests c.key.requests)[i]? = some r₀) (hc : r₀.isChunk = true) (hk : k < 2) {L : ℝ}
    (hL : (blk ω r u c β [] []).Reach y (i,true,k) L) : Simple y ω ((blk ω r u c β [] []).face y (i,true,k)) L := by
  have hl := C.legal
  have go : Whole y (blk ω r u c β [] []) (i,true,k) → Simple y ω ((blk ω r u c β [] []).face y (i,true,k)) L := fun h => by
    obtain ⟨g, d, rev, κ, hF⟩ := h L hL
    exact one_ring (b := blk ω r u c β [] []) C.site.fit C.site.seen G hF
  refine go ?_
  have ring : ∀ {A : S12.Address} {ε : ℚ}, FaceLike r₀ A ε → Whole y (blk ω r u c β [] []) (i,true,k) := fun {A ε} hF => by
    have hring : isRing r₀ = true := by rcases hF with rfl | ⟨t, t', rfl⟩ <;> rfl
    have hjmp : P1995.jumpOf r₀ = some (true, ε) := by rcases hF with rfl | ⟨t, t', rfl⟩ <;> rfl
    obtain rfl : r₀.address = A := by rcases hF with rfl | ⟨t, t', rfl⟩ <;> rfl
    obtain ⟨a, ha⟩ := C.name hr
    obtain ⟨n, k', τ, r', f', ε', g1, -, g3, -, hn, -⟩ := P2135.jump_request C.site.fit hl hr ha hjmp
    cases hr.symm.trans g1
    cases hjmp.symm.trans g3
    obtain ⟨j₀, h0⟩ := (hl.at hr).exists
    obtain ⟨h1, h2⟩ := P1514.cuts_nonneg (.inl hring) h0
    have h3 : (P1514.cuts u r₀).2 ≤ 1 := by
      rcases hF with e | ⟨t, t', e⟩
      · rw [e]; exact le_rfl
      · rw [e] at h0 ⊢; exact (P2135.chunk_cuts h0).2.2.2.2.1
    obtain ⟨-, R0, R1⟩ := chunk_whole (b := blk ω r u c β [] []) C.site hl hr hF ha hn h1 h2 h3
    interval_cases k
    exacts [R0, R1]
  cases r₀ with
  | face A ε => exact ring (.inl rfl)
  | chunk A ε t t' => exact ring (.inr ⟨t, t', rfl⟩)
  | central t t' =>
    obtain ⟨j₀, h0⟩ := (hl.at hr).exists
    obtain ⟨-, -, -, -, h3, h2⟩ := P2135.central_cuts h0
    obtain ⟨R0, R1⟩ := central_whole (b := blk ω r u c β [] []) C.site hr (P1514.cuts_nonneg (.inr ⟨t, t', rfl⟩) h0).1 h2 h3
    interval_cases k
    exacts [R0, R1]
  | _ => exact absurd hc (by simp [MosaicRequest.isChunk])

/-- **Passages.** -/
theorem sweep_simple (C : Ctx y ω u c) (G : P2082.Good (surfaceInput y ω,D) V) (hD : Sharp D) (e : surfaceInput y ω = r.1.1) {i k : ℕ} {A : S12.Address} {t t' : MosaicTime}
    (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep A t t')) (hk : k < 2) {L : ℝ}
    (hL : (blk ω r u c β [] []).Reach y (i,true,k) L) (hT : ∀ᶠ j in atTop, ∀ a ∈ (blk ω r u c β [] []).face y (i,true,k) j, (trace y ω j a.1).Nonempty) : Simple y ω ((blk ω r u c β [] []).face y (i,true,k)) L := by
  obtain ⟨a, e₁, f₁, hf, hR, pr, f3⟩ := P2203.sweep_part C e hr
  obtain ⟨L₀, g1, g2⟩ := f3 true ⟨k, hk⟩
  obtain rfl := tendsto_nhds_unique g1 hL
  have W := P2221.sweeps_of (b := blk ω r u c β [i] [.sweep a e₁ f₁]) C.site C.real e hR
  obtain ⟨s, t₁, v, h1, h2, h3, hst, ht⟩ := pr
  obtain ⟨_, h, _, hh, f3⟩ := W 0 i a e₁ f₁ ⟨rfl, rfl⟩ s t₁ v h2 h3 h1 hst ht
  obtain ⟨E, -, L', ⟨hE, -, hG⟩, -, -, hS⟩ := f3 ⟨k, hk⟩
  rw [show (blk ω r u c β [i] [.sweep a e₁ f₁]).r.1.1 = surfaceInput y ω from e.symm] at h1
  cases P2219.node C.calm.ready h1
  obtain rfl := tendsto_nhds_unique hS.1 g1
  exact Pass.simple (b := blk ω r u c β [i] [.sweep a e₁ f₁]) (scene C G hD) ⟨ht, hst, hh, hE, hG, hS, g2, hT⟩

/-- **One good sample.** -/
theorem rims_at (β : Fin c.blocks) (C : Ctx y ω u c) (G : P2082.Good (surfaceInput y ω,D) V) (hD : Sharp D) (e : surfaceInput y ω = r.1.1) {i k : ℕ} (hi : P2025.HasKind c P2025.IsSweep i ∨ P2025.HasKind c P2025.IsRing i) (hk : k < 2)
    {φ ψ φ' ψ' : ℝ} (h1 : φ ≤ ψ) (h2 : ψ < φ') (h3 : φ' ≤ ψ') (g : P2205.Inner y c (ω,u) (i,true,k) φ ψ) (g' : P2205.Inner y c (ω,u) (i,true,k) φ' ψ') :
    (P2025.rim y c (ω,u) (i,true,k) φ ψ).Nonempty ∧ Disjoint (P2025.rim y c (ω,u) (i,true,k) φ ψ) (P2025.rim y c (ω,u) (i,true,k) φ' ψ') := by
  rcases P2203.created_all (r := r) (β := β) C e i hk with N | ⟨⟨a, A⟩, -⟩
  · obtain ⟨α₀, β₀, a1, a2, a3, a4⟩ := g
    exact absurd a4 (N α₀ β₀ a1 (by linarith))
  obtain ⟨L, hL, cap⟩ := A.reach
  have hT : ∀ᶠ j in atTop, ∀ a ∈ (blk ω r u c β [] []).face y (i,true,k) j, (trace y ω j a.1).Nonempty := A.on.mono fun j hj q hq => edge_of (hj q hq)
  obtain ⟨f, f1, f2⟩ : Simple y ω ((blk ω r u c β [] []).face y (i,true,k)) L := by
    rcases hi with ⟨r₀, hr, h⟩ | ⟨r₀, hr, h⟩
    · unfold P2025.IsSweep at h
      cases r₀ with
      | sweep A t t' => exact sweep_simple C G hD e hr hk hL hT
      | _ => exact absurd h (by simp [MosaicRequest.isSweep])
    · exact ring_simple C G hr h hk hL
  exact rims_of C.scale cap hT f1 f2 h1 h2 h3 g g'

/-- **`P2205.Gap4`.** All hypotheses are named statements: the 13 of `P2203.Gap5_of`, and `S44.Q17_law` (proved without hypothesis in `H27Closed`). -/
theorem Gap4_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) (law : CriticalFK.S44.Q17_law) : CriticalFK.P2205.Gap4 := by
  intro κ Ω _ x T F L hb c hc _
  have hp := P599.marked_of_surface κ x hb.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  have up : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂x.primary.law, q ω) → ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, q z.1 := fun h => Measure.quasiMeasurePreserving_fst.ae h
  have real : ∀ᵐ z ∂allChartMeasure x.primary c, ∀ᶠ j in atTop, c.Realized (x.primary.finite j z.1) (x.primary.scale j) z.2 := by
    refine (ae_allCharts x.primary c _).2 fun bound => ?_
    have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
      (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
    filter_upwards [ae_restrict_mem hS] with z hz
    exact Eventually.mono hz fun j hj => hj.2
  filter_upwards [real, ae_restrict_of_ae (P2200.site_prod h1 h3 hb.1), ae_restrict_of_ae (up (P2217.fine_ae h1 h3 hb.1)), ae_restrict_of_ae (up (P2219.ready_ae h1 h3 hb.1)),
    ae_restrict_of_ae (up (good_ae ⟨h53, h53', h57, mixed, dense, clock⟩ law hT hC h9 h6 hs h1 h3 hb.1 (P589.surface_explored hb.1)))] with ⟨ω, u⟩ hreal S a2 a3 ⟨D, V, G, hD⟩ b
  have C : Ctx x ω u c := by
    refine ⟨S, ⟨S.fit, fun a => ?_, a3⟩, a2, hreal⟩
    have h := (a2 a).1
    have hv : (x.primary.limit ω).tree a = _ := a3.facts.tree.node a
    unfold P1160.val at h; rw [hv] at h; exact h
  intro i k hi hk α β α' β' k1 k2 k3 g g'
  have w : S10.WallSample := Classical.choice inferInstance
  exact rims_at (r := ((surfaceInput x ω, w), D)) b C G hD rfl hi hk k1 k2 k3 g g'

end CriticalFK.P2271
