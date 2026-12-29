import CriticalFK.P2203Near
import CriticalFK.P2203Make
import CriticalFK.P2200
import CriticalFK.P2251
import CriticalFK.P2252
import CriticalFK.P2025Plan

/-! P2203: **`P2025.Gap5`**, same places and one common label give the same labels. At one good sample (`labels_at`): the common label shows that both interfaces work inside of the same ring (`same_roof`), so they run along rings which are open to the same caller; rings are disjoint simple loops (`P2252.loops_at`), so near every place of the
arc there is a common label at the expected position (`near_labels`); close common labels have only common labels between them (`P2253.tight_of`), hence one shift on every inner window (`window_of`) and one for all (`pick_shift`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2203
open I01 P1548 P2153 P2179 P1622 P1624
open P2025 (Overlap Arc ValAt)

/-- A row between two interfaces shows a common label. -/
theorem row_common {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) {p q : BoundaryPort} {rev : Bool} {k : ℕ} (hr : SlotRowQuery.transport p q rev k ∈ c.rows[b]) :
    ∃ a ∈ chartInterface x P c.key.requests m p, ∃ e ∈ chartInterface x P c.key.requests m q, e.1 = a.1 := by
  rw [P2025.rows_eq hx b, List.mem_dedup, List.mem_append] at hr
  rcases hr with hr | hr
  · exfalso
    obtain ⟨j, -, hr⟩ := List.mem_flatMap.1 hr
    unfold pieceRows at hr
    split at hr
    · simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | hr <;> split_ifs at hr <;> simp at hr
    · simp at hr
  · obtain ⟨s, -, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨t, -, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨k', hk, hr⟩ := List.mem_flatMap.1 hr
    simp only [List.mem_cons, SlotRowQuery.transport.injEq, List.not_mem_nil, or_false, reduceCtorEq] at hr
    obtain ⟨rfl, rfl, -, -⟩ := hr
    have h0 : 0 < (transportValues (chartInterface x P c.key.requests m p) (chartInterface x P c.key.requests m q) (transportReversed (chartInterface x P c.key.requests m p) (chartInterface x P c.key.requests m q))).length :=
      (Nat.zero_le _).trans_lt (List.mem_range.1 hk)
    obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos h0
    unfold transportValues at hz
    rw [List.mem_dedup] at hz
    obtain ⟨a, ha, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨e, he, -⟩ := List.mem_map.1 hz
    rw [List.mem_filter] at he
    exact ⟨a, ha, e, he.1, of_decide_eq_true he.2⟩

theorem low_lower (rev : Bool) (v φ ψ : ℝ) : low rev v φ ψ = P2025.lower rev v φ ψ ∧ high rev v φ ψ = P2025.lower rev v ψ φ := by
  cases rev <;> simp [low, high, P2025.lower, add_comm]

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks} {c : FiniteChartCode} {r : Full}

/-- **One good sample.** -/
theorem labels_at (β : Fin c.blocks) (C : Ctx y ω u c) (e : surfaceInput y ω = r.1.1) (lab : Labels y ω) (loops : Loops y ω) {i l k k' : ℕ} (hk : k < 2) (hk' : k' < 2) {rev : Bool}
    (common : ∀ᶠ j in atTop, ∃ a ∈ P2025.face y c (ω,u) (i,true,k) j, ∃ e ∈ P2025.face y c (ω,u) (l,false,k') j, e.1 = a.1) {v α o : ℝ} (O : Overlap y c (ω,u) (i,true,k) (l,false,k') rev v α o) :
    ∃ w, ValAt y w v ∧ Arc y c (ω,u) (i,true,k) (l,false,k') rev w α o := by
  have hP := C.scale
  have pos : ∀ᶠ j in atTop, 0 < y.primary.scale j := hP.eventually_gt_atTop 0
  obtain ⟨h0, h1, h2, cp, cq, hr⟩ := O
  have h1' : P2025.lower rev v α o < P2025.lower rev v o α := by cases rev <;> simp [P2025.lower] <;> linarith
  set b : Block Ω := blk ω r u c β [] [] with hb
  rcases created_all (r := r) (β := β) C e i hk with D | ⟨⟨a, A⟩, g, hg⟩
  · exact absurd cp (D α o h0 h1)
  rcases eaten_all (r := r) (β := β) C e l hk' with D | ⟨⟨a', A'⟩, one, g', hg'⟩
  · exact absurd cq (D _ _ h2 h1')
  have T : Tight y b (i,true,k) (l,false,k') := P2253.tight_of (b := b) C.site.fit C.typ g g' hg hg'
  -- both work inside of one ring
  have side : roof (surfaceInput y ω) a = roof (surfaceInput y ω) a' := by
    obtain ⟨j, ⟨f, f1, f', f2, f3⟩, j1, j2, j3⟩ := (common.and (A.on.and (A'.on.and (same_roof C.site.fit C.typ a a')))).exists
    exact j3 f.1 (j1 f f1) (f3 ▸ j2 f' f2)
  have R : Runs y b (i,true,k) (roof (surfaceInput y ω) a) := A.runs
  have R' : Runs y b (l,false,k') (roof (surfaceInput y ω) a) := side ▸ A'.runs
  obtain ⟨L, r1, cL⟩ := A.reach
  obtain ⟨M, r2, cM⟩ := A'.reach
  have hL : o ≤ L := cL α o h0 h1 cp
  have hM : P2025.lower rev v o α ≤ M := cM _ _ h2 h1' cq
  obtain ⟨e1, e2⟩ := low_lower rev v α o
  have cl : Close2 y b (i,true,k) (l,false,k') rev v α o := by
    intro φ ψ a1 a2 a3 ε hε z hz
    obtain ⟨e3, e4⟩ := low_lower rev v φ ψ
    rw [P2178.rim_part] at hz ⊢
    have h3 : z ∈ P2025.rim y c (ω,u) (i,true,k) φ ψ :=
      (P2199.trace_iff (lo := φ - 1) (hi := ψ + 1) pos (by linarith) (by linarith)).2 fun φ' ψ' _ b2 b3 _ => P2199.show_mono pos b2.le b3.le hz
    rw [hr φ ψ a1 a2.le a3] at h3
    rw [e3, e4]
    exact (P2199.trace_iff (lo := P2025.lower rev v φ ψ - 2 * ε) (hi := P2025.lower rev v ψ φ + 2 * ε) pos (by linarith) (by linarith)).1 h3 _ _ (by linarith) (by linarith) (by linarith) (by linarith)
  have D := fun x₀ x₁ ε g1 g2 g3 hε => near_labels (x₀ := x₀) (x₁ := x₁) (ε := ε) hP lab loops R R' r1 r2 h0 hL (e1 ▸ h2) (e2 ▸ hM) cl g1 g2 g3 hε
  obtain ⟨w, w1, w2⟩ := pick_shift hP (fun φ ψ ε a1 a2 a3 hε => window_of hP T r1 r2 h0 hL (e1 ▸ h2) (e2 ▸ hM) D a1 a2 a3 hε) h1
  refine ⟨w, w1, h0, h1, fun φ ψ a1 a2 a3 => ?_⟩
  filter_upwards [cp φ ψ a1 a2 a3, w2 φ ψ a1 a2 a3, one] with j j1 j2 j3
  have sg : P2025.sgn rev = P2179.sgn rev := rfl
  rw [sg]
  refine ⟨fun n n1 n2 => ⟨j1 n n1 n2, fun f f1 f2 => ?_⟩, fun f f1 n n1 n2 hf => ?_⟩
  · subst f2
    exact j2 f f1 n1 n2
  · obtain ⟨f', g1, rfl⟩ := j1 n n1 n2
    obtain ⟨f'', k1, k2, k3⟩ := j2 f' g1 n1 n2
    have : f''.2 = f.2 := by omega
    obtain rfl := List.inj_on_of_nodup_map j3 k1 f1 this
    exact ⟨f', g1, rfl, k2⟩

/-- **`P2025.Gap5`.** All hypotheses are named statements. -/
theorem Gap5_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2025.Gap5 := by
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
    ae_restrict_of_ae (up (P2082.good_ae ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3 hb.1 (P589.surface_explored hb.1)))] with ⟨ω, u⟩ hreal S a2 a3 ⟨D, V, G⟩ b
  have C : Ctx x ω u c := by
    refine ⟨S, ⟨S.fit, fun a => ?_, a3⟩, a2, hreal⟩
    have h := (a2 a).1
    have hv : (x.primary.limit ω).tree a = _ := a3.facts.tree.node a
    unfold P1160.val at h; rw [hv] at h; exact h
  intro p q rev ⟨k, hk⟩ v α o O
  obtain ⟨j₀, hj₀⟩ := hreal.exists
  obtain ⟨i, -, n, hn, l, -, n', hn', rev', k', h, -⟩ := P2025.row_form hj₀ hk (.inl ⟨p, q, rev, k, rfl⟩)
  simp only [SlotRowQuery.transport.injEq, reduceCtorEq, or_false] at h
  obtain ⟨rfl, rfl, -, -⟩ := h
  have w : S10.WallSample := Classical.choice inferInstance
  exact labels_at (r := ((surfaceInput x ω, w), D)) b C rfl (P2251.labels_of S.fit) (P2252.loops_at S.fit S.seen G) hn hn' (hreal.mono fun j hj => row_common hj hk) O

end CriticalFK.P2203
#check (CriticalFK.P2203.Gap5_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 →
  CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P2025.Gap5)
#print axioms CriticalFK.P2203.Gap5_of
