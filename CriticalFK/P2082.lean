import CriticalFK.P2082Match
import CriticalFK.P1992
import CriticalFK.P2137Users
import CriticalFK.P1996Plan
import CriticalFK.P472Source

/-! P2082: **`P1996.Gap5`** (whole rings of twins). One surface: `P2137.part_ae` says which arcs the parts are; `good_ae`: almost every sample has an exploration with all properties used. Two surfaces:
`ring_paths`. A whole ring of x has the positions 0 and 1; so has its twin, as an arc which contains a loop is the whole rim. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2082
open I01 P701 P1622 P1998
open K13 (Data Visit IsExploration)
open P1996 (limitOf RingParts WholeRing seenBy)
open P2067 (ringPath)
open P1867 (cutAt)
open P2137 (spotOf part_ae)

section One
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- **Almost every sample has a good exploration.** -/
theorem good_ae (H : P1860.CutInputs) (hT : S02.T1_1) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (h1 : S48.TreeExists) (h3 : S48.FanTheorem)
    {κ : SurfaceKind} (hx : IsSurface κ x) (he : K13.HasExploration (inputLaw x)) : ∀ᵐ ω ∂x.primary.law, ∃ D V, Good (surfaceInput x ω,D) V := by
  obtain ⟨q, hq⟩ := he
  have := hq.markov
  have hS := P589.SurfaceInputMeasurable_of κ Ω x hx
  have := K13.surface_finite hx
  have hl := P460.Q13_loops_of P201.U6_1a_new
  have hm := P460.Q13_meet_of P201.U6_1a_new
  have hsrc : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), ∀ n g, K13.Met r.2.1 n → (K13.branchOf r.2.1 n g).exploration.geometry.trunk 0 = K13.source r.2.1 n := ae_all_iff.2 fun n => ae_all_iff.2 fun g => by
    obtain ⟨Y, -, hY⟩ := P1863.exists_version hq n g (p := fun c => (S07.cutReadout 2 c).exploration.geometry.trunk 0 = c.1.1.2) fun ρ _ hρ =>
      P475.ae_mixed hρ fun σ hσ => P472.Q16_source_of (P474.critMap_exists_of H.h53') P460.Q13_trunk_of hl hm H.dense H.clock σ hσ
    exact hY.mono fun r h m => (h m).2
  have h := (P1992.sound_ae hT hC h9 h6 hs h1 h3 H.h53' hl hm H.dense H.clock hx hq).and (hsrc.and (hq.shown.and (P1860.nice_ae H hq)))
  have h' := Measure.ae_ae_of_ae_compProd (μ := inputLaw x) h
  have h2 := ae_of_ae_map hS.2 h'
  filter_upwards [h2, P2036.facts_sample h1 h3 hx] with ω a b
  obtain ⟨D, ⟨a1, a2⟩, a3, a4, a5⟩ := a.exists
  obtain ⟨V, hV⟩ := P2067.toured a4 a5
  exact ⟨D, V, b, hV, a1, a3, a2⟩

/-- A caller with its own list is positive. -/
theorem own_positive {ω : Ω} {D : Data} {V : S12.Address → Visit} (h : Good (surfaceInput x ω,D) V) {d : S12.Address} (hd : P2137.Own (x.primary.limit ω).tree d) : (V d).positive = true := by
  rcases hd with rfl | rfl | hd
  · exact h.tour.tour.blue.positive
  · exact h.tour.tour.red.positive
  · unfold P1823.SignAt at hd
    rw [show (x.primary.limit ω).tree d = _ from h.facts.node d] at hd
    exact (h.ready.signs d).1.symm.trans hd

/-- The part between 0 and 1 of a ring piece is the whole piece (the text of `MosaicPiece.part` for a face is the one of `P1856.part`). -/
theorem limit_one {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks} (k : ℕ) : limitOf P1856.part x c b z (.inr (k,0,1)) = wholePiece x c b z k :=
  P1996.limit_whole k

end One

theorem whole_spot {c : FiniteChartCode} {b : Fin c.blocks} {k : ℕ} {r : MosaicRequest} (h : P1823.pieceRequest c b k = some r) (hw : WholeRing c b k) (u : MosaicMarks) : spotOf u r = (0,1) := by
  unfold P1996.WholeRing at hw
  rw [h] at hw
  cases r with
  | face => rfl
  | chunk a ε s s' => cases s <;> cases s' <;> first | rfl | exact hw.elim
  | central s s' => cases s <;> cases s' <;> first | rfl | exact hw.elim
  | _ => exact hw.elim

theorem kind_ring {r r' : MosaicRequest} (h : requestKind r = requestKind r') : P1823.isRing r = P1823.isRing r' ∧ (P1823.isRing r = true → r.isJump = r'.isJump) := by
  cases r <;> cases r' <;> first | exact ⟨rfl, fun _ => rfl⟩ | (simp [requestKind] at h)

/-- **`P1996.Gap5`.** -/
theorem gap5_of (H : P1860.CutInputs) (hT : S02.T1_1) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (h1 : S48.TreeExists) (h3 : S48.FanTheorem) :
    P1996.Gap5 := by
  have hi : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ρ ha hρ U W hZ hW K hK hKW m Λ hΛ hl
  filter_upwards [hl, hΛ.fst_ae (P1996.sample_pt hi hx.1 (good_ae H hT hC h9 h6 hs h1 h3 hx.1 ex)), hΛ.snd_ae (P1996.sample_pt hi hy.1 (good_ae H hT hC h9 h6 hs h1 h3 hy.1 ey)),
    hΛ.fst_ae (P1996.charts_pt hi hx fun c => part_ae h1 h3 hx.1 c), hΛ.snd_ae (P1996.charts_pt hi hy fun c => part_ae h1 h3 hy.1 c)]
    with q a1 ⟨D, V, G⟩ ⟨D', V', G'⟩ a4 a5 e e' hc k ⟨r, r1, r2⟩ hw u w
  have hkind := P1996.kind_same hc.2.2.1 k
  obtain ⟨r', r1', r2'⟩ : ∃ r', P1823.pieceRequest e'.1 e'.2 k = some r' ∧ requestKind r' = requestKind r := by
    refine P1996.mem_kind (hkind.symm.trans ?_)
    unfold P1996.kindAt; rw [r1]; rfl
  obtain ⟨k1, k2⟩ := kind_ring r2'
  obtain ⟨-, -, -, d, d1, d2, d3⟩ := a4 e.1 (mem_iUnion.2 hc.1.1.2.1) e.2 k r r1 r2
  obtain ⟨p1, p2, p3, d', d1', d2', d3'⟩ := a5 e'.1 (mem_iUnion.2 hc.2.1.1.2.1) e'.2 k r' r1' (k1.trans r2)
  have hp := own_positive G d2
  have hp' := own_positive G' d2'
  have hd : d = [] ↔ d' = [] := by rw [d1, d1', k2 (k1.trans r2)]
  replace d3 := d3 D V G.tour
  replace d3' := d3' D' V' G'.tour
  rw [whole_spot r1 hw] at d3
  set A := (spotOf (ptChart q.2).2 r').1
  set B := (spotOf (ptChart q.2).2 r').2
  have c0 : ∀ A B : ℝ, cutAt A B 0 = A := fun A B => by simp [cutAt]
  have c1 : ∀ A B : ℝ, cutAt A B (min 1 1) = B := fun A B => by simp [cutAt]
  set f := P1991.move z a ha
  have hf : affineSphere z a = f := (P1991.move_coe ha).symm
  -- the whole pieces
  have w1 : wholePiece x e.1 e.2 (ptChart q.1) k = loop (surfaceInput x (ptChart q.1).1,D) (V d) := by
    rw [← limit_one, d3 0 1, c0, c1, ite_eq_left ⟨one_pos, one_pos⟩, min_self]
    exact ring_all G hp
  have w2 : wholePiece y e'.1 e'.2 (ptChart q.2) k = ringPath (surfaceInput y (ptChart q.2).1) D' V' d' '' Icc A B := by
    rw [← limit_one, d3' 0 1, c0, c1, ite_eq_left ⟨p2, p2.trans_le p3⟩, min_eq_left p3]
  have w3 := hc.2.2.2 k
  rw [w1, w2, hf] at w3
  have sub : ringPath (surfaceInput y (ptChart q.2).1) D' V' d' '' Icc A B ⊆ loop (surfaceInput y (ptChart q.2).1,D') (V' d') := by
    rintro _ ⟨c, -, rfl⟩; exact ring_mem G' hp' c
  have hL : loop (surfaceInput y (ptChart q.2).1,D') (V' d') = f ⁻¹' loop (surfaceInput x (ptChart q.1).1,D) (V d) := by
    obtain ⟨X, s, -, g2, -, g4, -⟩ := wall G hp
    obtain ⟨X', s', -, g2', -, g4', -⟩ := wall G' hp'
    rw [w3] at sub
    rw [g4, g4', ← Homeomorph.image_symm, ← P38.loop_map_trace] at sub ⊢
    exact (P209.trace_eq_of_subset (P38.loop_map_simple _ g2.1) g2'.1 g2'.2 sub).symm
  -- so the twin is a whole ring
  obtain ⟨hA, hB⟩ : A = 0 ∧ B = 1 := (ring_once G' hp').arc p1 p2 p3 le_rfl one_pos le_rfl (w3.trans (hL.symm.trans (ring_all G' hp').symm))
  have hin : loop (surfaceInput y (ptChart q.2).1,D') (V' d') ⊆ pt '' points W := by
    rw [hL, ← w3, ← w2]; exact (P1996.inside_of hc.2.1.2.2).1 k
  have hWU : points W ⊆ points U := subset_closure.trans hW.2
  have hF := P1992.real_moved hZ a1.fields
  have path := ring_paths ht ha G G' a1.routes.1 a1.routes.2.1 a1.routes.2.2 (U := U) (τ := -Real.log t) (by
    rw [show D.1.1.2.1 = _ from G.tour.shown.real, show D'.1.1.2.1 = _ from G'.tour.shown.real]
    exact hF) hWU hp hp' hd hL hin
  rw [hA, hB] at d3'
  show limitOf P1856.part y e'.1 e'.2 (ptChart q.2) (.inr (k,u,w)) = affineSphere z a ⁻¹' limitOf P1856.part x e.1 e.2 (ptChart q.1) (.inr (k,u,w))
  rw [d3 u w, d3' u w, hf]
  split_ifs
  · rw [← Homeomorph.image_symm, image_image]
    exact image_congr fun c _ => f.eq_symm_apply.2 (path c)
  · exact preimage_empty.symm

/-- **The task**: whole rings of twins have the same parts. All hypotheses are named statements. -/
theorem Gap5_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P1996.Gap5 :=
  gap5_of ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3

end CriticalFK.P2082
#print axioms CriticalFK.P2082.Gap5_of
#check (CriticalFK.P2082.Gap5_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P1996.Gap5)
