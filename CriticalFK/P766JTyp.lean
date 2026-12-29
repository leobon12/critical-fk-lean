import CriticalFK.P766JCode
import CriticalFK.P766JRead
import CriticalFK.P766

/-! P766: the facts on one split for the path `jumpReadout`, and that they do not depend on the total length; after `P470Typ`. New: the path of the
rescaled sample is the rescaled path, because the path is determined by the cut disks (`P766.jumpReadout_eq`). -/

set_option autoImplicit false
noncomputable section
namespace CriticalFK.P766.J
open CriticalFK.P470
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open S07 S44 P230
open S05 (MarkedD Geometry PinchDisk rawCut duration jumpPayload K RootInvariant total)
open F04 (positiveQuadrant)
open P156 (dz dz_quad)

/-! ### The value of the path when a piece of the boundary is cut off -/

/-- The length of the arc from `a` to `b`. -/
def arcL (ν : Measure ℂ) (a b : ℂ) : ℝ := (S04.arcMeasure ν a b univ).toReal

/-- **The value of the path when a piece of the old boundary is cut off.** The `n`-th cut `x` contains no loop and has a point `p` of the circle on its
boundary, which was not visited before. Then the arc between the closing point `x.root` and the target is untouched: the path has on this side its
length, and the arc between `p` and `x.root` has in the disk `x` the length which it had in `d`. (`false`: the arc from the source to the target.) -/
def CutVal (d : MarkedD) (g : Geometry) : Prop := ∀ n x, rawCut 2 d g n = some x → x.positive = false → ∀ p : ℂ, ‖p‖ = 1 → p ≠ d.1.2 → p ≠ d.2 →
  p ∈ closure (S05.bornRegion d g (S05.rationalPoint n)) → (∀ r ≤ x.time, S05.parentTrace d g r ≠ p) →
  (x.side = false → ((pinchRun 2 d g).lengths.val (qT d g n)).1 = arcL (d.1.1.2.2 : Measure ℂ) x.root d.2 ∧
    x.perimeter - arcL (x.disk.1.2.2 : Measure ℂ) (S05.incomingPrime d g x) (S05.primePreimage x.chart p) = arcL (d.1.1.2.2 : Measure ℂ) p x.root ∧
    arcL (d.1.1.2.2 : Measure ℂ) p d.2 = arcL (d.1.1.2.2 : Measure ℂ) p x.root + arcL (d.1.1.2.2 : Measure ℂ) x.root d.2) ∧
  (x.side = true → ((pinchRun 2 d g).lengths.val (qT d g n)).2 = arcL (d.1.1.2.2 : Measure ℂ) d.2 x.root ∧
    arcL (x.disk.1.2.2 : Measure ℂ) (S05.incomingPrime d g x) (S05.primePreimage x.chart p) = arcL (d.1.1.2.2 : Measure ℂ) x.root p ∧
    arcL (d.1.1.2.2 : Measure ℂ) d.2 p = arcL (d.1.1.2.2 : Measure ℂ) d.2 x.root + arcL (d.1.1.2.2 : Measure ℂ) x.root p)

theorem arcL_resc (a : ℝ) (D : S04.DiskState) (x y : ℂ) :
    arcL ((resc a D).2.2 : Measure ℂ) x y = fac a * arcL (D.2.2 : Measure ℂ) x y := by
  unfold arcL S04.arcMeasure
  show ((((fac a • D.2.2 : FiniteMeasure ℂ) : Measure ℂ).restrict _) univ).toReal = _
  rw [FiniteMeasure.toMeasure_smul, Measure.restrict_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]

theorem cutVal_scale {a : ℝ} {d d' : MarkedD} {g : Geometry} (h : Shifted a d d') (hD : d'.1.1 = resc a d.1.1) (hd : P112.Marks d) (hg : P100.Fair g)
    (hk : Key d g) (hv : ∀ t, (pinchRun 2 d' g).lengths.val (fac a * t) = dz (fac a) ((pinchRun 2 d g).lengths.val t)) (H : CutVal d g) : CutVal d' g := by
  intro n x' hx' hp p h1 h2 h3 h4 h5
  obtain ⟨c1, c2, c3⟩ := P100.raw_iff.1 hx'
  obtain ⟨-, e2, e3, e4, -⟩ := h.geom g
  have hx : rawCut 2 d g n = some (P100.recd 2 d g (S05.rationalPoint n)) := P100.raw_iff.2 ⟨(h.cuts _).1 c1, by rw [← e3]; exact c2, rfl⟩
  set x := P100.recd 2 d g (S05.rationalPoint n) with hxd
  obtain ⟨x'', k1, k2, k3, k4, k5⟩ := h.raw hx
  obtain rfl : x'' = x' := Option.some.inj (k1.symm.trans hx')
  have hch : (S05.pinchRun 2 d g).offspring n = some (S05.pinchChild 2 d g x) := by
    show (rawCut 2 d g n).map _ = _
    rw [hx]; rfl
  obtain ⟨c', m1, m2, -, -, m3, m4⟩ := child_scale h hd hg hk hch
  have hch' : (S05.pinchRun 2 d' g).offspring n = some (S05.pinchChild 2 d' g x'') := by
    show (rawCut 2 d' g n).map _ = _
    rw [hx']; rfl
  obtain rfl := Option.some.inj (hch'.symm.trans m1)
  have hr : x''.root = x.root := by
    rw [c3]
    show S05.parentTrace d' g (S05.birthTime d' g _).toNNReal = S05.parentTrace d g (S05.birthTime d g _).toNNReal
    rw [h.trace, e2]
  have hq : qT d' g n = fac a * qT d g n := by
    unfold P230.qT
    rw [h.rawT_eq, h.clock hd hg hk, Real.toNNReal_mul (NNReal.coe_nonneg _), Real.toNNReal_coe]
  have hdisk : x''.disk.1 = resc a x.disk.1 := congrArg Prod.fst m3
  have hin : S05.incomingPrime d' g x'' = S05.incomingPrime d g x := congrArg Prod.snd m3
  have hper : x''.perimeter = fac a * x.perimeter := m4
  obtain ⟨A, B⟩ := H n x hx (k4.symm.trans hp) p h1 (by rw [← h.src]; exact h2) (by rw [← h.tgt]; exact h3) (by rw [← e3]; exact h4)
    (fun r hr => by rw [← h.trace]; exact h5 r (by rw [k2]; exact hr))
  have hL : ∀ u v : ℂ, arcL (d'.1.1.2.2 : Measure ℂ) u v = fac a * arcL (d.1.1.2.2 : Measure ℂ) u v := fun u v => by rw [hD]; exact arcL_resc a _ u v
  have hX : ∀ u v : ℂ, arcL (x''.disk.1.2.2 : Measure ℂ) u v = fac a * arcL (x.disk.1.2.2 : Measure ℂ) u v := fun u v => by rw [hdisk]; exact arcL_resc a _ u v
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := A (k3.symm.trans hs)
    rw [hq, hv, hL, hL, hL, hX, hin, k5, hr, hper, h.tgt]
    exact ⟨by rw [← b1]; rfl, by rw [← b2]; ring, by rw [b3]; ring⟩
  · obtain ⟨b1, b2, b3⟩ := B (k3.symm.trans hs)
    rw [hq, hv, hL, hL, hL, hX, hin, k5, hr, h.tgt]
    exact ⟨by rw [← b1]; rfl, by rw [← b2], by rw [b3]; ring⟩

/-- What is used of one split. -/
structure Typ (z : ℝ × ℝ) : Prop where
  pos : z ∈ positiveQuadrant
  meas : AEMeasurable bR (sL z)
  path : (sL z).map (fun p => branchPath (bR p)) = cornerLaw z
  matched : ∀ᵐ p ∂sL z, MatchedJumps (bR p)
  full : FullMarkedLaw (sL z) bR
  cuts : ∀ᵐ p ∂sL z, CutVal p.1 (S44.signedSample 0 p).2

/-- The regularity of the path which is used to recover it from its jumps. -/
theorem corner_facts {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    ∀ᵐ v ∂cornerLaw z, P229.PathRecovery v ∧ v.2.val 0 = z ∧ ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0 := by
  filter_upwards [corner_start hz, (P149.L5_1_of.2 z hz).2.1] with v a b
  exact ⟨a.1, a.2, b.2.2.2.2.2.1⟩

theorem old_run {l : ℝ≥0} (hl : 0 < l) {p : MarkedD × Fld dWin} (G : P230.Good p.1 (S44.signedSample 0 p).2) :
    RunScaled l (S07.cutReadout 2 (S44.signedSample 0 p)) (S07.cutReadout 2 (S44.signedSample 0 (scaleInput l p))) := by
  have := G.run (scaled_input l p)
  rwa [fac_log hl] at this

theorem matched_scale {l : ℝ≥0} (hl : 0 < l) {p : MarkedD × Fld dWin} (G : P230.Good p.1 (S44.signedSample 0 p).2) (hM : MatchedJumps (bR p)) :
    MatchedJumps (withPath (bR (scaleInput l p)) (scP hl (branchPath (bR p)))) := by
  have hf := fac_log hl
  have hS := scaled_input l p
  have hR := old_run hl G
  have hc : ∀ n c, (bR p).exploration.offspring n = some c → ∃ c', (bR (scaleInput l p)).exploration.offspring n = some c' ∧
      c'.time = l * c.time ∧ c'.side = c.side ∧ c'.positive = c.positive ∧ c'.perimeter = l * c.perimeter := by
    intro n c h1
    obtain ⟨c', k1, k2, k3, k4, -, k5⟩ := child_scale hS G.marks G.fair G.key h1
    rw [hf] at k2 k5
    exact ⟨c', k1, k2, k3, k4, k5⟩
  have hl' : (0 : ℝ) < l := hl
  constructor
  · intro n c' h1
    obtain ⟨c, h2, -⟩ := hR.offspring' n c' h1
    obtain ⟨c'', k1, k2, k3, k4, k5⟩ := hc n c h2
    obtain rfl : c'' = c' := Option.some.inj (k1.symm.trans h1)
    obtain ⟨a, a1, a2, a3, a4⟩ := hM.1 n c h2
    obtain ⟨j1, j2⟩ := jump_iff hl (branchPath (bR p)) c.time a
    refine ⟨a, a1.trans k3.symm, ?_, ?_, ?_⟩
    · show IsJump (scP hl (branchPath (bR p))) (_, a); rw [k2]; exact j1.2 a2
    · show _ = |sideJump (scP hl (branchPath (bR p))) a _|; rw [k2, j2, k5, a3, abs_mul, abs_of_pos hl']
    · show _ ↔ 0 < sideJump (scP hl (branchPath (bR p))) a _; rw [k2, j2, k4, a4, mul_pos_iff_of_pos_left hl']
  · rintro ⟨t', a⟩ hj
    change IsJump (scP hl (branchPath (bR p))) _ at hj
    have ht : t' = l * (t' / l) := (mul_div_cancel₀ t' hl.ne').symm
    rw [ht, (jump_iff hl _ _ _).1] at hj
    obtain ⟨n, ⟨c, h1, h2, h3⟩, hu⟩ := hM.2 _ hj
    obtain ⟨c', k1, k2, k3, -⟩ := hc n c h1
    refine ⟨n, ⟨c', k1, by rw [k2, h2]; exact ht.symm, k3.trans h3⟩, ?_⟩
    rintro m ⟨e', m1, m2, m3⟩
    obtain ⟨e, h4, h5, h6, -⟩ := hR.offspring' m e' m1
    refine hu m ⟨e, h4, ?_, h6.symm.trans m3⟩
    change e'.time = t' at m2
    rw [m2, ht] at h5
    exact (mul_left_cancel₀ hl.ne' h5).symm

/-- **The path of the rescaled sample is the rescaled path.** -/
theorem path_scale {l : ℝ≥0} (hl : 0 < l) {p : MarkedD × Fld dWin} (G : P230.Good p.1 (S44.signedSample 0 p).2) (hM : MatchedJumps (bR p))
    (h0 : (scP hl (branchPath (bR p))).2.val 0 = ownSplit (scaleInput l p).1) (hR : P229.PathRecovery (scP hl (branchPath (bR p))))
    (ht : ∀ t : ℝ≥0, (scP hl (branchPath (bR p))).1 ≤ (t : ℝ≥0∞) → (scP hl (branchPath (bR p))).2.val t = 0) :
    branchPath (bR (scaleInput l p)) = scP hl (branchPath (bR p)) := by
  have hd : duration 2 (scaleInput l p).1 (S44.signedSample 0 (scaleInput l p)).2 = (scP hl (branchPath (bR p))).1 := (old_run hl G).path.1
  refine Prod.ext hd ?_
  exact jumpReadout_eq (d := (scaleInput l p).1) (g := (S44.signedSample 0 (scaleInput l p)).2) hd h0 ht hR (matched_scale hl G hM)

/-- **The facts on a split pass to its multiples.** -/
theorem typ_scale (h : Q14_scale) (hm : ∀ z ∈ positiveQuadrant, AEMeasurable (fun w => S07.cutReadout 2 (S44.signedSample 0 w)) (sL z))
    {l : ℝ≥0} (hl : 0 < l) {z : ℝ × ℝ} (T : Typ z) (hg : ∀ᵐ p ∂sL z, P230.Good p.1 (S44.signedSample 0 p).2) : Typ (dz l z) := by
  have hz := T.pos
  have hz' := (dz_quad hl z).2 hz
  have hL : sL (dz l z) = (sL z).map (scaleInput l) := (h l hl z hz 0).1.symm
  have hE := scale_emb (l : ℝ)
  have hmb : AEMeasurable (fun p => branchPath (bR p)) (sL z) := measurable_branchPath.comp_aemeasurable T.meas
  have hbp : ∀ᵐ p ∂sL z, branchPath (bR (scaleInput l p)) = scP hl (branchPath (bR p)) := by
    have h1 := corner_facts hz'
    rw [corner_scale hl hz, ← T.path, AEMeasurable.map_map_of_aemeasurable (measurable_scP hl).aemeasurable hmb] at h1
    have h2 := ae_of_ae_map ((measurable_scP hl).comp_aemeasurable hmb) h1
    have h3 := input_split hz' 0
    rw [show signedInputLaw (dz l z) 0 = _ from hL] at h3
    have h4 := ae_of_ae_map (measurable_scaleInput _).aemeasurable h3
    filter_upwards [hg, T.matched, h2, h4] with p a b c d
    exact path_scale hl a b (c.2.1.trans d.symm) c.1 c.2.2
  have hmz : AEMeasurable bR (sL (dz l z)) := by
    refine measurable_setPath.comp_aemeasurable ((hm _ hz').prodMk (g := fun w : MarkedD × Fld dWin => jumpReadout 2 w.1 (S44.signedSample 0 w).2) ?_)
    rw [hL]
    refine hE.aemeasurable_map_iff.2 ?_
    refine (measurable_snd.comp_aemeasurable ((measurable_scP hl).comp_aemeasurable hmb)).congr ?_
    filter_upwards [hbp] with p hp using (congrArg Prod.snd hp).symm
  refine ⟨hz', hmz, ?_, ?_, ?_, ?_⟩
  · have h1 : AEMeasurable (fun p => branchPath (bR p)) ((sL z).map (scaleInput l)) := by
      rw [← hL]; exact measurable_branchPath.comp_aemeasurable hmz
    rw [corner_scale hl hz, ← T.path, hL, AEMeasurable.map_map_of_aemeasurable h1 (measurable_scaleInput _).aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (measurable_scP hl).aemeasurable hmb]
    exact Measure.map_congr hbp
  · rw [hL]
    refine (hE.ae_map_iff).2 ?_
    filter_upwards [hg, T.matched, hbp] with p hp hM hb
    have := matched_scale hl hp hM
    rw [← hb] at this
    exact this
  · intro n pick hpm hinj f hf hfi hf1 A hA hj
    set pick' : CornerPath → Fin n → ℝ≥0 × S07.Side := fun v i => (l⁻¹ * (pick (scP hl v) i).1, (pick (scP hl v) i).2) with hpick
    have hmS := measurable_scP hl
    have hpm' : Measurable pick' := by
      refine measurable_pi_iff.2 fun i => ?_
      have := (measurable_pi_iff.1 hpm i).comp hmS
      exact (this.fst.const_mul _).prodMk this.snd
    have hback : ∀ v i, pick (scP hl v) i = (l * (pick' v i).1, (pick' v i).2) := fun v i => by
      show _ = (l * (l⁻¹ * _), _)
      rw [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
    have hF := T.full n pick' hpm' (fun v i j h => hinj (scP hl v) (by rw [hback, hback, h])) (fun i S => f i (reD (Real.log l) S))
      (fun i => (hf i).comp (measurable_reD _)) (fun i => root_re _ (hfi i)) (fun i S => hf1 i _) (scP hl ⁻¹' A) (hmS hA)
      (fun v hv i => by
        have := hj _ hv i
        rw [hback] at this
        exact (jump_iff hl _ _ _).1.1 this)
    have hset : (scaleInput l) ⁻¹' ((fun p => branchPath (bR p)) ⁻¹' A) =ᵐ[sL z] (fun p => branchPath (bR p)) ⁻¹' (scP hl ⁻¹' A) := by
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [hbp] with p hp
      show branchPath (bR (scaleInput l p)) ∈ A ↔ _
      rw [hp]; rfl
    have key : ∀ F : (MarkedD × Fld dWin) → ℝ≥0∞, ∫⁻ p in (fun p => branchPath (bR p)) ⁻¹' A, F p ∂sL (dz l z) =
        ∫⁻ p in (fun p => branchPath (bR p)) ⁻¹' (scP hl ⁻¹' A), F (scaleInput l p) ∂sL z := by
      intro F
      rw [hL, hE.restrict_map, hE.lintegral_map]
      exact setLIntegral_congr hset
    rw [key, key]
    have hN : NullMeasurableSet ((fun p => branchPath (bR p)) ⁻¹' (scP hl ⁻¹' A)) (sL z) := hmb.nullMeasurable (hmS hA)
    refine Eq.trans ?_ (hF.trans ?_)
    · refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hg, hbp] with p hp hb
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hb, hback]
      have := payload_scale (scaled_input l p) hp.marks hp.fair hp.key (pick' (branchPath (bR p)) i).1
        (toBool (pick' (branchPath (bR p)) i).2) (f i)
      rwa [fac_log hl] at this
    · refine lintegral_congr_ae ((ae_restrict_iff'₀ hN).2 ?_)
      filter_upwards [hbp] with p hb hA'
      refine Finset.prod_congr rfl fun i _ => ?_
      have hJ := hj _ hA' i
      rw [hback] at hJ
      unfold branchJumpKernel
      rw [hb, hback, (jump_iff hl _ _ _).2, abs_mul, abs_of_nonneg l.coe_nonneg,
        K_scale h hl (abs_pos.2 ((jump_iff hl _ _ _).1.1 hJ).2.2), lintegral_map (hf i) (measurable_reD _)]
  · rw [hL]
    refine (hE.ae_map_iff).2 ?_
    filter_upwards [hg, T.cuts, hbp] with p hp hC hb
    refine cutVal_scale (scaled_input l p) rfl hp.marks hp.fair hp.key (fun t => ?_) hC
    rw [fac_log hl]
    exact (congrArg (fun v : CornerPath => v.2.val (l * t)) hb).trans (scP_val hl _ t)

end CriticalFK.P766.J
