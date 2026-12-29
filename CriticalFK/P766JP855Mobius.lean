import CriticalFK.P766JPlan
import CriticalFK.P472Start

/-! Copy of `P855Mobius` for the path `jumpReadout` (P766).
P855: the readouts of the exploration do not change under automorphisms of the disk (`P470.Gap4`). The model disk with the same canonical field
and the same split is the image of the given disk under an automorphism; the chord fields differ by a dilation, the explorations are similar, and
this gives a link `P470.Par` from the time zero. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.P855
open CriticalFK.P470
open S05 S07 S44 P470
open S04 (DiskAut autMap diskState boundaryLabel initialArc turn arcMeasure)
open P112 (Cht Marks)
open P100 (Fine2 Cov)
open P88 (autI)
open MoT.Anc6 (toStrip ofStrip)

/-! ### The model disk -/

/-- The model disk is the moved disk. -/
theorem model_moved {d : MarkedD} {z : Split} (D : DOK d) (hs : HasSplit d z) :
    ∃ A : DiskAut, Marks (P104.model 2 (P104.cn 2 d, z)) ∧ P158.Fine (P104.model 2 (P104.cn 2 d, z)).1.1 ∧
      autMap A (P104.model 2 (P104.cn 2 d, z)).1.2 = d.1.2 ∧ autMap A (P104.model 2 (P104.cn 2 d, z)).2 = d.2 ∧
      unitField 2 (P104.model 2 (P104.cn 2 d, z)).1.1 = chg 2 dWin (autMap A) (unitField 2 d.1.1) := by
  have hx : ‖d.1.2‖ = 1 := D.marks.1
  have hy : ‖d.2‖ = 1 := D.marks.2.1
  have hne : d.1.2 ≠ d.2 := D.marks.2.2
  have hd : d.1.1 = diskState 2 d.1.1.1 := D.state
  have H : P470.Fine (ofStrip 2 d.1.1.1) := D.fineD
  obtain ⟨h1, h2⟩ := hs
  have hcn : P104.cn 2 d = P104.canonD 2 d := by unfold P104.cn P104.canonD; rw [P104.mk1_eq hy]
  rw [hcn]
  obtain ⟨g, hg, hg1⟩ := P104.canon_moved hd hy
  set k := ofStrip 2 d.1.1.1 with hk
  have H' : P470.Fine (P88.moved 2 g k) := H.moved g
  have hl : (d.1.1.2.2 : Measure ℂ) = LM k := by rw [hd]; exact state_len H
  set c := P104.canonD 2 d with hc
  set f' : S04.StripField := chg 2 quantumStrip Complex.exp c with hf'
  have hk' : ofStrip 2 f' = P88.moved 2 g k := by rw [hf', hg]; exact S06P9.ofStrip_toStrip 2 _
  have H1 : P470.Fine (ofStrip 2 f') := by rw [hk']; exact H'
  have hl' : ((diskState 2 f').2.2 : Measure ℂ) = LM (P88.moved 2 g k) := by rw [state_len H1, hk']
  have hcov : (LM (P88.moved 2 g k)).map (autMap g) = LM k := H.rim.cov g
  have hx' : ‖autMap (autI g) d.1.2‖ = 1 := P88.autMap_circle _ hx
  have hgx : autMap g (autMap (autI g) d.1.2) = d.1.2 := P88.autMap_autI g hx.le
  have hne' : autMap (autI g) d.1.2 ≠ 1 := fun h0 => hne (by rw [← hgx, h0, hg1])
  obtain ⟨p1, p2⟩ := H'.circ
  have q0 : LM (P88.moved 2 g k) univ = (d.1.1.2.2 : Measure ℂ) univ := by
    rw [hl, ← hcov, Measure.map_apply (P88.measurable_autMap g) MeasurableSet.univ, preimage_univ]
  have q1 : (LM (P88.moved 2 g k) (initialArc (autMap (autI g) d.1.2) (turn (autMap (autI g) d.1.2) 1))).toReal = z.1 := by
    rw [← P104.arc_mass g p2.1 hx' norm_one hne', hcov, hgx, hg1, ← h1, hl]
    unfold arcMeasure; rw [Measure.restrict_apply_univ]
  have hs : boundaryLabel (LM (P88.moved 2 g k)) 1 (z.2 / total z) = autMap (autI g) d.1.2 := by
    have := P104.label_back p1 p2 hx' norm_one hne' q1 (b := z.2) (by rw [q0, h2]; rfl)
    rwa [q0, h2] at this
  have hm : P104.model 2 (c, z) = ((diskState 2 f', autMap (autI g) d.1.2), 1) := by
    unfold P104.model; simp only
    rw [← hf', hl', hs]
  have e1 : unitField 2 (diskState 2 f') = chg 2 dWin (autMap g) (unitField 2 d.1.1) := by
    rw [P104.unit_eq rfl, P104.unit_eq hd, hk', unit_moved]
  rw [hm]
  refine ⟨g, ⟨hx', norm_one, hne'⟩, ⟨?_, ?_⟩, hgx, hg1, e1⟩
  · show P47.CriticalGood (unitField 2 (diskState 2 f'))
    rw [P104.unit_eq rfl]; exact H1.bulk
  · show ((diskState 2 f').2.1 : Measure ℂ) = S01.criticalChaos (unitField 2 (diskState 2 f'))
    rw [state_area H1, P104.unit_eq rfl]; rfl

/-! ### The link -/

section Link
variable {A : DiskAut} {c : ℝ≥0} {d d' : MarkedD} {g g' : Geometry}

theorem not_tour_zero (g : Geometry) : ¬ InTour g 0 := by
  rintro ⟨j, a, b, -, h⟩; exact absurd h.1 not_lt_bot

theorem aut_cht (A : DiskAut) : Cht IGBlueprint.D (autMap A) := by
  refine ⟨P100.aut_cont A, ?_, ⟨fun z hz => P100.aut_ball A hz, fun z hz w hw h =>
    P100.aut_inj A (P100.mem_D.1 hz).le (P100.mem_D.1 hw).le h, fun z hz => (P100.aut_image_D A).symm.subset hz⟩, ?_⟩
  · have h := (P88.conf_aut A).diff
    rwa [P104.ptsD] at h
  · rw [P112.closureD]
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun z hz => ?_
    · exact mem_closedBall_zero_iff.2 (P100.aut_le A (mem_closedBall_zero_iff.1 hz))
    · have hz' := mem_closedBall_zero_iff.1 hz
      exact ⟨autMap (autI A) z, mem_closedBall_zero_iff.2 (P100.aut_le _ hz'), P100.aut_right A hz'⟩

/-- **Similar explorations of corresponding disks are linked from the start.** -/
theorem par_of_cov (K : Cov 2 A c d d') (S : P231.Similar c g g') (hf : Fine2 g) (hf' : Fine2 g') :
    Par (autMap A) (fun s => c⁻¹ * s) d d' g g' 0 ⊤ ⊤ := by
  have hc := S.pos
  have hfr : P100.Fair (P231.regap g) := ⟨⟨hf.gen.tame.1, hf.gen.tame.2⟩, hf.gen.full0⟩
  have back : ∀ s : ℝ≥0, c * (c⁻¹ * s) = s := fun s => mul_inv_cancel_left₀ hc.ne' s
  refine ⟨K.marks, K.marks', hf, hf', ?_, ENNReal.coe_lt_top, mul_zero _, fun s t _ h _ => mul_lt_mul_of_pos_left h (inv_pos.2 hc),
    fun s _ _ => ENNReal.coe_lt_top, fun s' _ => ⟨c * s', zero_le, ENNReal.coe_lt_top, inv_mul_cancel_left₀ hc.ne' s'⟩,
    fun s _ _ => ?_, fun s _ _ => ?_, fun s _ _ => ?_, K.field⟩
  · rw [P472.target_start K.marks hf.gen]; exact aut_cht A
  · have h : autMap A (parentTrace d' g' (c⁻¹ * s)) = parentTrace d g (c * (c⁻¹ * s)) := K.trace S.scaled hfr (c⁻¹ * s)
    rw [back] at h; exact h.symm
  · have h : autMap A '' targetComponent d' g' (c⁻¹ * s) = targetComponent d g (c * (c⁻¹ * s)) := K.target S.scaled hfr (c⁻¹ * s)
    rw [back] at h; exact h.symm
  · constructor
    · rintro ⟨j, a, b, hj, h1, h2⟩
      obtain ⟨n, hn⟩ := (S.exc (c⁻¹ * a) (c⁻¹ * b)).2 ⟨j, by rw [back, back]; exact hj⟩
      exact ⟨n, _, _, hn, mul_lt_mul_of_pos_left h1 (inv_pos.2 hc), mul_lt_mul_of_pos_left h2 (inv_pos.2 hc)⟩
    · rintro ⟨j, a, b, hj, h1, h2⟩
      obtain ⟨n, hn⟩ := (S.exc a b).1 ⟨j, hj⟩
      refine ⟨n, _, _, hn, ?_, ?_⟩
      · have := mul_lt_mul_of_pos_left h1 hc; rwa [back] at this
      · have := mul_lt_mul_of_pos_left h2 hc; rwa [back] at this

/-- **A link from the start keeps all readouts.** -/
theorem rd_same {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {h h' : HField} (P : Par f φ d d' g g' 0 ⊤ ⊤) (R : RawOK h d g) (H' : IsTour h' g') (L' : Lps h')
    (F' : P158.Fine d'.1.1) (hy : f d'.2 = d.2) (z₀ : Split) : rd0 z₀ d g = rd0 z₀ d' g' := by
  have h0 := not_tour_zero g
  have R' := RawOK.link P h0 R H' L' F'
  have hb := base_zero d g
  unfold rd0
  refine Prod.ext (raw_same P h0 R R' hb z₀) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext q G
    by_cases hq : 0 < q.1
    · simp only [hq, ite_true]
      have := raw_payload P h0 R R' hq q.2 G.2
      rwa [hb, zero_add] at this
    · simp only [hq, ite_false]
  · funext t Φ
    have := raw_post P h0 R R' hy t Φ
    rwa [hb, zero_add] at this
  · funext t
    have := raw_rem P h0 R R' hy t
    rwa [hb, zero_add] at this

end Link

/-! ### The statement -/

theorem Gap4_of : CriticalFK.P766.J.Gap4 := by
  intro H d z _ D hs
  obtain ⟨A, hm', hF', hx, hy, hu⟩ := model_moved D hs
  refine ⟨A, ?_⟩
  set d' := P104.model 2 (P104.cn 2 d, z) with hd'
  have hm : Marks d := D.marks
  obtain ⟨ρ, hρ, K, hK⟩ := P231.cov_of_marks hm hm' hx hy hu
  have gm : GoodMarks d.1.2 d.2 := hm
  have gm' : GoodMarks d'.1.2 d'.2 := hm'
  obtain ⟨m, e⟩ := H.trans.2.1 0 d.1.2 d.2 gm
  have e' : (levelLaw 0).map (chordField 0 d.1.2 d.2) = zeroLaw := e
  have h1 : ∀ᵐ h ∂zeroLaw, FOK h ∧ FOK (P231.dil ρ h) := H.fok.and (P231.ae_dil hρ H.fok)
  rw [← e'] at h1
  filter_upwards [ae_of_ae_map m.aemeasurable h1] with k ⟨k1, k2⟩ R z₀
  have ec : cF (d', pullAdd dWin (autMap A) (fun _ => 0) k) = P231.dil ρ (cF (d, k)) := P231.chord_dil gm gm' hρ hK 0 k
  have eg : gE (d, k) = S44.crit (cF (d, k)) := gE_crit gm
  have eg' : gE (d', pullAdd dWin (autMap A) (fun _ => 0) k) = S44.crit (P231.dil ρ (cF (d, k))) := by rw [← ec]; exact gE_crit gm'
  rw [eg']
  rw [eg] at R ⊢
  have S := P231.similar_of_scale hρ k1.scale k2.scale
  exact rd_same (par_of_cov K S k1.fin k2.fin) R k2.tour k2.lps hF' hy z₀

end CriticalFK.P766.J.P855
