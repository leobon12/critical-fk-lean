import CriticalFK.P1876Ref
import CriticalFK.P1451
import CriticalFK.P567Plan

/-! P1876: `P567.Gap7`, amplification by many compartments and heights for the fields of an ordinary extraction (7b). All readings
factor through the fields in the ball of radius 8 around 10, where the law of the fields is absolutely continuous with respect to
two independent zero boundary fields in a big disk; only this one direction is used, twice. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1876
open MoT.S03S2 I01 S10 S15 P348 P567

/-- The ball of radius 8 around 10. -/
def big : Window := S01.diskWindow 10 8

theorem big_closed : closure (points big) ⊆ Metric.closedBall 10 8 := Metric.closure_ball_subset_closedBall

theorem big_free : MarkFree (closure (points big)) := by
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure big_closed, fun h => ?_, fun h => ?_⟩
  · have := big_closed h
    rw [Metric.mem_closedBall, dist_eq_norm] at this; norm_num at this
  · have := big_closed h
    rw [Metric.mem_closedBall, dist_eq_norm] at this; norm_num at this

theorem big_ball : closure (points big) ⊆ Metric.ball 0 40 := big_closed.trans fun z hz => by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h := norm_add_le (z - 10) 10
  rw [sub_add_cancel, show ‖(10:ℂ)‖ = 10 by norm_num] at h
  exact mem_ball_zero_iff.2 (by linarith)

/-- The fields of an ordinary extraction near 10. -/
theorem fields_ac (h : S02.CLE4SphereLaw) (hU : S10.U6_1b) {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) : IsProbabilityMeasure (fieldLaw x) ∧
      (fieldLaw x).map (S16.localFields big) ≪ ((S01.diskLaw 0 40).prod (S01.diskLaw 0 40)).map (readPair big) := by
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of h hU).1
  have : IsProbabilityMeasure x.law := hx.2.1
  have mF := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  have hO : IsProbabilityMeasure (ordinaryFieldLaw x) := by
    rw [P705.ordinaryFieldLaw_painted x hx.2.2.2.1]; infer_instance
  have hj : Measurable fun ω => (x.limit ω,x.height ω) := hx.2.2.2.1.prodMk hx.2.2.2.2.1
  have e : fieldLaw x = P705.paintedFields (x.law.map fun ω => (x.limit ω,x.height ω)) := by
    change (ordinaryFieldLaw x).map (ordinaryFields x) = _
    rw [P705.ordinaryFieldLaw_painted x hx.2.2.2.1, P705.paintedFields,
      ← P705.push_compProd (κ := (P705.paintedKernel .marks).comap Prod.fst measurable_fst) hj,
      Measure.map_map P705.paintedRead_measurable (hj.prodMap measurable_id)]
    congr 1
  have c1 : fieldLaw x ≪ P1604.real.prod S10.auxiliaryLaw := by
    rw [e, ← P1604.real_eq, ← P701.realLaw_free]
    exact P1451.painted_reference h hU hx.2.2.2.2.2.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff mF.aemeasurable).2 hO, ?_⟩
  have hne : (points big).Nonempty := ⟨10, Metric.mem_ball_self (by norm_num)⟩
  exact ((c1.map (P589.localFields_measurable big)).trans (P1604.window_ac big_free big_ball)).trans
    (pair_class (r := 40) (by norm_num) big_free.1 big_ball big_ball hne).1

/-- The reading at a place, from the fields in the ball. -/
def rdL (v : ℂ) (s t : ℝ) (u : LocalPair big) : LocalPair (Dk 8) :=
  (shift (MoT.S03F1.comp (Dk 8) (aff v s) u.1) t, scalarPullback big (Dk 8) (aff v s) u.2)

theorem ne8 : (points (Dk 8)).Nonempty := ⟨0, Metric.mem_ball_self (by norm_num)⟩

theorem measurable_rdL {v : ℂ} {s t : ℝ} (hc : MoT.Conf (aff v s) (Dk 8) big) : Measurable (rdL v s t) :=
  ((Lib.N25_2.measurable_add_fld _).comp ((MoT.S03F1.measurable_comp hc).comp measurable_fst)).prodMk
    ((measurable_pull ne8 hc).comp measurable_snd)

theorem rdL_pair {v : ℂ} {s t : ℝ} (hc : MoT.Conf (aff v s) (Dk 8) big) (p : Fld (Dk 40) × Fld (Dk 40)) :
    rdL v s t (readPair big p) = rd (Dk 8) v s t p := by
  have h0 : big ≤ Dk 40 := subset_closure.trans big_ball
  unfold rdL rd readPair
  rw [pull_red ne8 hc, comp_rest hc h0, comp_rest hc h0]

theorem rdL_zoom {v : ℂ} {s τ : ℝ} (hc : MoT.Conf (aff v s) (Dk 8) big) (b : ℝ) (F : FieldPair) :
    S15.zoomPair nest v s τ (shift F.1 b) F.2 = rdL v s (2 * Real.log s + τ + b) (S16.localFields big F) := by
  have hc' : MoT.Conf (aff v s) (Dk 8) ⊤ := ⟨hc.diff, hc.inj, fun _ _ => trivial⟩
  refine Prod.ext ?_ (pull_local ne8 hc F.2)
  change shift (MoT.S03F1.comp (Dk 8) (aff v s) (shift F.1 b)) (2 * Real.log s + τ) =
    shift (MoT.S03F1.comp (Dk 8) (aff v s) (restrictField big F.1)) (2 * Real.log s + τ + b)
  rw [P53.comp_shift hc', comp_rest hc le_top, Lib.N21_2Fin.shift_shift, add_comm b]

theorem conf_place {v : ℂ} {s : ℝ} (hs : 0 < s) (h : ‖v - 10‖ + s * 8 ≤ 8) : MoT.Conf (aff v s) (Dk 8) big :=
  conf_to hs (Metric.ball_subset_ball' (by rw [dist_eq_norm]; linarith))

/-- **`P567.Gap7`**, from the law of the sphere with its loops and from the exterior determination of the auxiliary field. -/
theorem Gap7_of (h : CriticalFK.S02.CLE4SphereLaw) (hU : CriticalFK.S10.U6_1b) : CriticalFK.P567.Gap7 := by
  intro Ω _ _ x p q hp hq
  obtain ⟨hF, hac⟩ := fields_ac h hU x.property.1
  have hP := P53.disk_probability 0 (show (0:ℝ) < 40 by norm_num)
  have hP' := P53.disk_probability 0 (show (0:ℝ) < 16 by norm_num)
  have mL := P589.localFields_measurable big
  have h0 : big ≤ Dk 40 := subset_closure.trans big_ball
  have mRP : ∀ {N D : Window}, N ≤ D → Measurable (readPair N (D := D)) := fun h =>
    ((Lib.N2_3R.measurable_restrictField h).comp measurable_fst).prodMk
      ((Lib.N21_2Fin.measurable_reduce _).comp ((Lib.N2_3R.measurable_restrictField h).comp measurable_snd))
  have m40 := mRP h0
  have m16 := mRP (show Dk 8 ≤ Dk 16 from Metric.ball_subset_ball (by norm_num))
  have hν : IsProbabilityMeasure ((fieldLaw x.val).map (S16.localFields big)) :=
    (Measure.isProbabilityMeasure_map_iff mL.aemeasurable).2 hF
  have sub1 : ∀ {a : ℝ≥0∞}, a ≤ 1 → 1 - (1 - a) = a := fun ha => ENNReal.sub_sub_cancel ENNReal.one_ne_top ha
  -- the mean in the reference place
  have hc1 : MoT.Conf (aff 10 1) (Dk 8) big := conf_place one_pos (by norm_num)
  have mr1 := measurable_rdL (t := 0) hc1
  have hac1 : ((fieldLaw x.val).map (S16.localFields big)).map (rdL 10 1 0) ≪
      ((S01.diskLaw 0 16).prod (S01.diskLaw 0 16)).map (readPair (Dk 8)) := by
    refine (hac.map mr1).trans ?_
    rw [Measure.map_map mr1 m40, show rdL 10 1 0 ∘ readPair big = rd (Dk 8) 10 1 0 from funext fun p => rdL_pair hc1 p]
    refine place_ac one_pos fun w hw => ?_
    have h1 : dist w 10 < 1 * 16 := hw
    rw [dist_eq_norm] at h1
    have h2 := norm_add_le (w - 10) 10
    rw [sub_add_cancel, show ‖(10:ℂ)‖ = 10 by norm_num] at h2
    exact mem_Dk.2 (by linarith)
  have hν1 : IsProbabilityMeasure (((fieldLaw x.val).map (S16.localFields big)).map (rdL 10 1 0)) :=
    (Measure.isProbabilityMeasure_map_iff mr1.aemeasurable).2 hν
  obtain ⟨p₂, hp₂, H1⟩ := P1451.uniform_small hac1 (show 0 < p / 2 by positivity)
  -- small in the reference, small for the ordinary law
  obtain ⟨ε, hε, H2⟩ := P1451.uniform_small hac (show 0 < q / 2 by positivity)
  obtain ⟨M, z, s, hM, hs, hs1, hz, hsep, Hz⟩ := amplify hp₂ hε
  have hcj : ∀ j, MoT.Conf (aff (10 + z j) s) (Dk 8) big := fun j => conf_place hs (by
    have := (hz j (z j) (by simp; positivity)).2
    rw [add_sub_cancel_left]; linarith)
  refine ⟨M, z, s, ⟨hM, hs, fun j w hw => hz j w (by rw [← dist_eq_norm]; exact hw), fun i j hij => ?_⟩, fun m => ?_⟩
  · refine Metric.closedBall_disjoint_closedBall ?_
    have := hsep i j hij
    rw [dist_eq_norm]; linarith
  obtain ⟨H, hH⟩ := Hz (2 * Real.log s + m * Real.log 2)
  refine ⟨H, fun (χ : LocalPair (Dk 8) → ℝ≥0∞) (mχ : Measurable χ) (hχ : ∀ v, χ v ≤ 1) hmean => ?_⟩
  -- the mean
  have hmean' : ENNReal.ofReal p₂ ≤ ∫⁻ q, χ (readPair (Dk 8) q) ∂(S01.diskLaw 0 16).prod (S01.diskLaw 0 16) := by
    by_contra hlt
    have e1 : (fun v => 1 - (1 - χ v)) = χ := funext fun v => sub1 (hχ v)
    have h1 := H1 (fun v => 1 - χ v) (measurable_const.sub mχ) (by
      rw [e1, lintegral_map mχ m16]; exact (not_le.1 hlt).le)
    rw [e1] at h1
    have mc : Measurable fun u => χ (rdL 10 1 0 u) := mχ.comp mr1
    rw [lintegral_map mχ mr1, lintegral_map mc mL] at h1
    have e : ∀ F : FieldPair, S15.zoomPair nest 10 1 0 F.1 F.2 = rdL 10 1 0 (S16.localFields big F) := fun F => by
      have := rdL_zoom (τ := 0) hc1 0 F
      rwa [Lib.N21_2Fin.shift_zero, Real.log_one, mul_zero, add_zero, add_zero] at this
    simp only [e] at hmean
    have h2 := hmean.trans h1
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    linarith
  -- the product
  let Φ : LocalPair big → ℝ≥0∞ := fun u =>
    ∏ j, ∏ b ∈ H, (1 - χ (rdL (10 + z j) s (2 * Real.log s + m * Real.log 2 + (b:ℚ)) u))
  have mΦ : Measurable Φ := Finset.measurable_prod _ fun j _ => Finset.measurable_prod _ fun b _ =>
    measurable_const.sub (mχ.comp (measurable_rdL (hcj j)))
  have hΦ : ∀ u, Φ u ≤ 1 := fun u => Finset.prod_le_one fun _ _ => Finset.prod_le_one fun _ _ => tsub_le_self
  have h1 := H2 (fun u => 1 - Φ u) (measurable_const.sub mΦ) (by
    simp only [sub1 (hΦ _)]
    rw [lintegral_map mΦ m40]
    refine (lintegral_congr fun p => ?_).trans_le (hH χ mχ hχ hmean')
    simp only [Φ, fail, rdL_pair (hcj _)])
  simp only [sub1 (hΦ _)] at h1
  rw [lintegral_map mΦ mL] at h1
  refine (lintegral_congr fun F => ?_).trans_le h1
  simp only [Φ, rdL_zoom (hcj _)]

end CriticalFK.P1876
#print axioms CriticalFK.P567.Gap7
#print axioms CriticalFK.P1876.Gap7_of
