import CriticalFK.S41StatementsFirst
import MoT.S13C0
import MoT.S13C1
import MoT.SRO4
import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.N5_3FinMatch
import IGBlueprint.Lib.N14_1PocketShift
import IGBlueprint.Lib.N79_2Collar

/-! P289, part 2: `S41.Q5_line`. The line is the path of the chordal word `(ρL;ρR)`; the fields in the pockets given the path
are node 4.5 (`N4_5ConditionalAll.C2`, for all `k ≤ 4`); a piece is a pocket with the same chart, and at `κ = 4` there is no
correction by the argument of the chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P289
open CriticalFK.S41

/-! ## Conditional laws -/

section
variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- A conditional law of a pair is a conditional law for every sample of the pair. -/
theorem conditional_of_law {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {μ : Measure (X × Y)} {R : X → Measure Y → Prop}
    (hF : Measurable F) (hG : Measurable G) (h : P.map (fun ω => (F ω, G ω)) = μ) (hμ : Conditional μ Prod.fst Prod.snd R) :
    Conditional P F G R := by
  have hm : Measurable fun ω => (F ω, G ω) := hF.prodMk hG
  have e : μ.map Prod.fst = P.map F := by rw [← h, Measure.map_map measurable_fst hm]; rfl
  obtain ⟨K, ⟨-, -, hK, hp, hr⟩, hR⟩ := hμ
  rw [e] at hK hp hR
  refine ⟨K, ⟨hF.aemeasurable, hG.aemeasurable, hK, hp, fun A B hA hB => ?_⟩, hR⟩
  have hKB : AEMeasurable (fun x => K x B) (P.map F) := (Measure.measurable_coe hB).comp_aemeasurable hK
  have h1 := hr A B hA hB
  have h2 : MeasurableSet {q : X × Y | q.1 ∈ A ∧ q.2 ∈ B} := (measurable_fst hA).inter (measurable_snd hB)
  have h3 : ∫⁻ q in Prod.fst ⁻¹' A, K q.1 B ∂μ = ∫⁻ x in A, K x B ∂P.map F := by
    rw [← e, Measure.restrict_map measurable_fst hA, lintegral_map' _ measurable_fst.aemeasurable]
    rw [← Measure.restrict_map measurable_fst hA, e]; exact hKB.restrict
  have h4 : ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂P = ∫⁻ x in A, K x B ∂P.map F := by
    rw [Measure.restrict_map hF hA, lintegral_map' _ hF.aemeasurable]
    rw [← Measure.restrict_map hF hA]; exact hKB.restrict
  rw [h3, ← h4] at h1
  rw [← h1, ← h, Measure.map_apply hm h2]
  rfl

theorem conditional_mono {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {R R' : X → Measure Y → Prop} (h : Conditional P F G R)
    (hR : ∀ᵐ x ∂P.map F, ∀ ν : Measure Y, IsProbabilityMeasure ν → R x ν → R' x ν) : Conditional P F G R' := by
  obtain ⟨K, hK, hKR⟩ := h
  refine ⟨K, hK, ?_⟩
  filter_upwards [hK.2.2.2.1, hKR, hR] with x h1 h2 h3 using h3 _ h1 h2

end

/-! ## The word of the line -/

theorem pos4 : (0 : ℝ) < 4 := by norm_num

theorem chi4 : chi 4 = 0 := by
  have h : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  show 2 / Real.sqrt 4 - Real.sqrt 4 / 2 = 0
  rw [h]; norm_num

theorem heights_valid (u v : ℝ) : (heights u v).valid := by
  intro y hy
  have h0 : y ≠ 0 := by simpa [heights] using hy
  rcases lt_or_gt_of_ne h0 with h | h
  · filter_upwards [eventually_lt_nhds h] with z hz
    simp [heights, h, hz]
  · filter_upwards [eventually_gt_nhds h] with z hz
    simp [heights, not_lt.2 h.le, not_lt.2 hz.le]

/-- The word of the line of `lineData`. -/
abbrev lw (ρL ρR : ℝ) : Word := (lineData ρL ρR).word 4 0 0

theorem lw_ordered (ρL ρR : ℝ) : (lw ρL ρR).ordered := N5_2.word_ordered _ 4 0 0

theorem lw_heights (ρL ρR : ℝ) {y : ℝ} (hy : y ≠ 0) : (lw ρL ρR).heights 4 y = (lineData ρL ρR).value y := by
  have h := N5_2Fin.heights_value pos4 (b := lineData ρL ρR) (heights_valid _ _) 0 0 hy (by simpa [lineData, heights] using hy)
  rw [h, add_zero, zero_mul, add_zero]

theorem lw_cum (ρL ρR : ℝ) (s : Side) (r : ℝ) (hr : 0 ≤ r) : (Word.adjacent ρL ρR).cum s r = (lw ρL ρR).cum s r := by
  refine N8_4Fin.cum_of_heights pos4 (N3_2.ordered_adj ρL ρR) (lw_ordered ρL ρR) (finite_singleton 0) (fun y hy => ?_) s r hr
  rw [lw_heights ρL ρR hy, SRO4.heights_adj]
  simp only [lineData, heights]
  split_ifs <;> ring

theorem lw_legal {ρL ρR : ℝ} (hL : -2 < ρL) (hR : -2 < ρR) : (lw ρL ρR).legal :=
  ⟨lw_ordered ρL ρR, fun s r hr => by rw [← lw_cum ρL ρR s r hr]; exact (N7_1.legal_adj hL hR).2 s r hr⟩

theorem lw_chordal (ρL ρR : ℝ) : chordal 4 (lw ρL ρR) = adjLaw 4 ρL ρR :=
  (N14_1.chordal_eq_of_cum pos4 (N3_2.ordered_adj ρL ρR) (lw_ordered ρL ρR) (lw_cum ρL ρR)).symm

/-- No translation and no angle: the field itself. -/
theorem shift_zero (h : HField) : N79Transfer.shift 4 0 0 h = h := by
  have e : N79Transfer.shift 4 0 0 h = pullAdd hWin id (fun _ => 0) h := by
    refine N4_6FieldRead.pullAdd_congr_on _ (fun z _ => by simp) (fun z _ => by simp)
  rw [e, N21_2.pullAdd_id_restrict le_rfl, N25_2.restrictField_eq le_rfl, N79_2.restrictDist_self]

/-- The line and its field have the law of the chordal pair. -/
theorem line_pair {ρL ρR : ℝ} (hL : -2 < ρL) (hR : -2 < ρR) :
    Measurable ((lineData ρL ρR).line 4 0 0) ∧
      (lineData ρL ρR).law.map (fun h => ((lineData ρL ρR).line 4 0 0 h, h)) = paired 4 (lw ρL ρR) := by
  have ho := lw_ordered ρL ρR
  obtain ⟨hs, hline⟩ := N79Transfer.field_law pos4 (b := lineData ρL ρR) (heights_valid _ _) 0 0
    (N5_2.ready_of_legal (lw_legal hL hR))
  obtain ⟨hGm, hG⟩ := N15_6.fieldGraph_graphPath pos4 ho
  have e : (lineData ρL ρR).line 4 0 0 = graphPath 4 (lw ρL ρR) := by
    funext h
    rw [hline h, shift_zero]
    simpa using N7_1L.map_translate_zero (graphPath 4 (lw ρL ρR) h)
  have hlaw : (lineData ρL ρR).law = (lw ρL ρR).field 4 := by
    rw [← hs.2, show N79Transfer.shift 4 0 0 = id from funext shift_zero, Measure.map_id]
  refine ⟨e ▸ hGm, ?_⟩
  rw [e, hlaw, ← N37_3.paired_snd pos4 ho, Measure.map_map (g := fun h => (graphPath 4 (lw ρL ρR) h, h)) (hGm.prodMk measurable_id) measurable_snd]
  conv_rhs => rw [← Measure.map_id (μ := paired 4 (lw ρL ρR))]
  refine Measure.map_congr ?_
  filter_upwards [hG] with p hp
  exact Prod.ext hp rfl

/-! ## A piece is a pocket with the same chart -/

variable {c : Curve} {s : Side} {p : Piece}

/-- The piece in a pocket, with the chart of the pocket. -/
theorem piece_of_pocket (hc : N5_3Fin.Good c) {q : Pocket} (hq : q.ofChord c) :
    ∃ p, IsPiece half (walls (sideOf q.side) fun _ : Fin 1 => c) p ∧ p.U = onSphere q.dom ∧ p.F = q.chart := by
  have hF := hq.2.2.2.2.1
  have key : ∀ t : Side, ∃ (a b : ℝ) (u : ℝ → ℝ),
      ChordChart q.chart (onSphere q.dom) ((walls (sideOf q.side) (fun _ : Fin 1 => c) t).run a)
        ((walls (sideOf q.side) (fun _ : Fin 1 => c) t).run b) ∧
      RunsAlong q.chart t (walls (sideOf q.side) (fun _ : Fin 1 => c) t) a b u := by
    intro t
    by_cases ht : t = q.side.opp
    · rw [ht, S12E1.wall_in]
      obtain ⟨u, hu⟩ := S28C1.runs_along hF hc.1 hq.1 hq.2.1 hq.2.2.1 rfl
        (hq.2.2.2.2.2.2.2.1.trans (N15_1.openTrace_part' hc.1 hq.1 hq.2.1 hq.2.2.1))
      exact ⟨_, _, u, hF.1, hu⟩
    · have ht' : t = q.side := by cases t <;> cases h : q.side <;> simp_all [Side.opp]
      subst ht'
      obtain ⟨v, v', h0, h1, h2, e, e', hb⟩ := S28C3.base_ray hc hq
      obtain ⟨u, hu⟩ := S28C1.runs_along hF (S13C0.ray_simple q.side) h0 h1 h2 e hb
      rw [S12E1.wall_out]
      exact ⟨v, v', u, by rw [e, e']; exact hF.1, hu⟩
  choose a b u h using key
  exact ⟨⟨onSphere q.dom, q.chart, a, b, u⟩, ⟨by rw [S12E1.half_walls]; exact S12E1.pocket_comp hq, h⟩, rfl, rfl⟩

theorem pocket_of_piece (hc : N5_3Fin.Good c) (hp : IsPiece half (walls (sideOf s) fun _ : Fin 1 => c) p) :
    ∃ q : Pocket, q.ofChord c ∧ q.side = s ∧ onSphere q.dom = p.U ∧ EqOn (localCoord p.F) (localCoord q.chart) H := by
  obtain ⟨q₀, hq₀, rfl, hU, -⟩ := S13C1.piece_pocket_times hc hp
  obtain ⟨p₀, hp₀, hU₀, hF₀⟩ := piece_of_pocket hc hq₀
  obtain ⟨α, hα, h1, -⟩ := S13C0.determined (S13C0.goodWalls_chord (c := fun _ => c) hc.1 (S13C1.outwards hc) _) hp hp₀
    (hU.symm.trans hU₀.symm) S13C1.pole_notMem_half
  obtain ⟨q, hq, hs, hd, he⟩ := N5_3Fin.exists_dil hq₀ hα
  refine ⟨q, hq, hs, by rw [hd, hU], fun z hz => ?_⟩
  show value (p.F (pt z)) = value (q.chart (pt z))
  rw [h1 z hz, hF₀, he (subset_closure (mem_image_of_mem pt hz))]
  rfl

theorem psi_eq {q : Pocket} (h : EqOn (localCoord p.F) (localCoord q.chart) H) : psiIn p = q.inPocket 4 := by
  funext f
  refine N4_6FieldRead.pullAdd_congr_on _ h fun z _ => ?_
  simp [chi4]

/-! ## The fields in the pieces -/

theorem pocket_law {ρL ρR : ℝ} {q : Pocket} (hq : q.ofChord c) {K : Measure HField} [IsProbabilityMeasure K]
    (hK : InteractingSLE.IsGFFWithBoundaryData K (q.inPocket 4) (q.pocketHeights (lw ρL ρR) 4) (q.changes (lw ρL ρR))) :
    HasLawOn K (q.inPocket 4) (pieceData ρL ρR q.side).law := by
  have hv : (pieceData ρL ρR q.side).valid := by cases q.side <;> exact heights_valid _ _
  refine ⟨hK.1.aemeasurable, N47_2Fin.law_of_gff hv ⟨hK.1, fun u hu => hK.2 u ⟨hu.1, hu.2.1, fun x hx => ?_⟩⟩⟩
  have hx0 : x ≠ 0 := fun h => hx (h ▸ mem_insert _ _)
  have hch : ((pieceData ρL ρR q.side).changes : Set ℝ) = {0} := by cases q.side <;> simp [pieceData, heights]
  have h1 := hu.2.2 x (by rw [hch]; exact hx0)
  have e : q.pocketHeights (lw ρL ρR) 4 x = (pieceData ρL ρR q.side).value x := by
    unfold Pocket.pocketHeights
    by_cases h : x ∈ q.side.ray
    · have h2 := N14_1.pocket_atReal_mem_ray hq h
      rw [ite_eq_left h]
      generalize hy : q.atReal x = y at h2
      cases hs : q.side
      · rw [hs] at h h2
        have h3 : x < 0 := N19_1Rep.ray_left.1 h
        have h4 : y < 0 := N19_1Rep.ray_left.1 h2
        rw [lw_heights ρL ρR h4.ne]
        simp [lineData, pieceData, heights, h3, h4]
      · rw [hs] at h h2
        have h3 : 0 < x := by simpa [Side.ray, Side.sign] using h
        have h4 : 0 < y := by simpa [Side.ray, Side.sign] using h2
        rw [lw_heights ρL ρR h4.ne']
        simp [lineData, pieceData, heights, h3.not_gt, h4.not_gt]
    · rw [ite_eq_right h]
      cases hs : q.side
      · rw [hs] at h
        have h3 : ¬ x < 0 := fun h' => h (N19_1Rep.ray_left.2 h')
        simp [pieceData, heights, h3, Side.sign]
      · rw [hs] at h
        have h3 : x < 0 := lt_of_le_of_ne (not_lt.1 fun h' => h (by simpa [Side.ray, Side.sign] using h')) hx0
        simp [pieceData, heights, h3, Side.sign]
  rw [e]; exact h1

theorem pieceFields {ρL ρR : ℝ} (hL : -2 < ρL) (hR : -2 < ρR) (hc : N5_3Fin.Good c) {K : Measure HField}
    [IsProbabilityMeasure K] (hK : PocketFields 4 (lw ρL ρR) c K) : PieceFields ρL ρR c K := by
  have hw := lw_legal hL hR
  refine ⟨inferInstance, fun s p hp => ?_, fun n s p hp hi => ?_⟩
  · obtain ⟨q, hq, rfl, -, he⟩ := pocket_of_piece hc hp
    rw [psi_eq he]
    exact pocket_law hq (hK.1 q ⟨hq, Or.inr (Or.inl hw)⟩)
  · choose q hq _ hU he using fun i => pocket_of_piece hc (hp i)
    have h := hK.2 n q (fun i => ⟨hq i, Or.inr (Or.inl hw)⟩) fun i j e => hi (by
      show (p i).U = (p j).U
      rw [← hU i, ← hU j, show (q i).dom = (q j).dom from e])
    simpa only [psi_eq (he _)] using h

/-- **`S41.Q5_line`**, without hypotheses. -/
theorem Q5_line_of : CriticalFK.S41.Q5_line := by
  intro ρL ρR hL hR
  have hL' : -2 < ρL := by rcases hL with rfl | rfl <;> norm_num
  have hR' : -2 < ρR := by rcases hR with rfl | rfl <;> norm_num
  have ho : ordinary 4 := ⟨by norm_num, le_rfl⟩
  have hw := lw_legal hL' hR'
  have hr := N5_2.ready_of_legal hw
  obtain ⟨hm, hp⟩ := line_pair hL' hR'
  have hlaw : (lineData ρL ρR).law.map ((lineData ρL ρR).line 4 0 0) = chordal 4 (lw ρL ρR) := by
    rw [← N15_6.paired_fst pos4 (lw_ordered ρL ρR), ← hp,
      Measure.map_map (f := fun h => ((lineData ρL ρR).line 4 0 0 h, h)) measurable_fst (hm.prodMk measurable_id)]
    rfl
  refine ⟨heights_valid _ _, ⟨hm.aemeasurable, hlaw.trans (lw_chordal ρL ρR)⟩, ?_⟩
  refine conditional_mono (conditional_of_law hm measurable_id hp (N4_5ConditionalAll.C2 ho hr)) ?_
  rw [hlaw]
  filter_upwards [N4_5I.C3a 4 _ ho hr hw] with c hG ν hν hK
  exact pieceFields hL' hR' ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1⟩ hK

end CriticalFK.P289
