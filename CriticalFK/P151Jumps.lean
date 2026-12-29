import CriticalFK.P229Clock

/-! P151, part 1: the symmetric sum over the large jumps of the raw Cauchy
path converges to the path, uniformly on compact time intervals. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P151
open P31 P229

/-- Times up to `t` of the jumps larger than `δ`, of both signs. -/
def largeJumps (f : ℝ≥0 → ℝ) (δ : ℝ) (t : ℝ≥0) : Set ℝ≥0 :=
  {u | u ∈ Ioc 0 t ∧ δ < |MoT.Lev.jump f u|}

def largeSum (f : ℝ≥0 → ℝ) (δ : ℝ) (t : ℝ≥0) : ℝ := ∑ᶠ u ∈ largeJumps f δ t, MoT.Lev.jump f u

/-- The path is the uniform limit of its symmetric jump sums up to time `T`. -/
def SideRecovery (f : ℝ≥0 → ℝ) (T : ℝ≥0) : Prop :=
  ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∀ t ≤ T, |f t - f 0 - largeSum f ((1 / 2 : ℝ) ^ n) t| < η

lemma finite_largeJumps {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {δ : ℝ} (hδ : 0 < δ) (t : ℝ≥0) :
    (largeJumps f δ t).Finite :=
  (MoT.Pf.S27_F1.finite_jumps hf hδ t).subset fun _ hu => ⟨hu.1.2, hu.2⟩

/-- An integral over a finite window of marked times is a finite sum. -/
lemma lintegral_marks (J : Set ℝ≥0) (m : ℝ≥0 → ℝ) {A : Set JumpSpace} (hA : MeasurableSet A)
    {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ z ∈ A, 0 ≤ g z.2)
    (hfin : {u | u ∈ J ∧ (u, m u) ∈ A}.Finite) :
    (∫⁻ z in A, ENNReal.ofReal (g z.2) ∂MoT.Lev.markMeasure J m).toReal =
      ∑ᶠ u ∈ {u | u ∈ J ∧ (u, m u) ∈ A}, g (m u) := by
  classical
  have hm : Measurable (A.indicator fun z : JumpSpace => ENNReal.ofReal (g z.2)) :=
    (hg.comp measurable_snd).ennreal_ofReal.indicator hA
  rw [← lintegral_indicator hA, MoT.Lev.markMeasure, lintegral_sum_measure]
  simp_rw [lintegral_dirac' _ hm]
  have h1 : (∑' v : J, A.indicator (fun z : JumpSpace => ENNReal.ofReal (g z.2)) ((v : ℝ≥0), m v)) =
      ∑ u ∈ hfin.toFinset, ENNReal.ofReal (g (m u)) := by
    rw [tsum_subtype J (fun v => A.indicator (fun z : JumpSpace => ENNReal.ofReal (g z.2)) (v, m v)),
      tsum_eq_sum (s := hfin.toFinset)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hu := hfin.mem_toFinset.1 hu
      rw [indicator_of_mem hu.1, indicator_of_mem hu.2]
    · intro u hu
      rw [hfin.mem_toFinset] at hu
      by_cases h2 : u ∈ J
      · rw [indicator_of_mem h2, indicator_of_notMem fun h => hu ⟨h2, h⟩]
      · rw [indicator_of_notMem h2]
  rw [h1, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_congr rfl fun u hu => ENNReal.toReal_ofReal ?_
  exact h0 _ (hfin.mem_toFinset.1 hu).2

lemma cutoffSum_marks {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {δ : ℝ} (hδ : 0 < δ) (t : ℝ≥0) :
    cutoffSum (MoT.Lev.markMeasure {u | MoT.Lev.jump f u ≠ 0} (MoT.Lev.jump f)) δ t =
      largeSum f δ t := by
  have hfin := finite_largeJumps hf hδ t
  set P := {u | u ∈ {u | MoT.Lev.jump f u ≠ 0} ∧ (u, MoT.Lev.jump f u) ∈ Ioc 0 t ×ˢ Ioi δ} with hP
  set N := {u | u ∈ {u | MoT.Lev.jump f u ≠ 0} ∧ (u, MoT.Lev.jump f u) ∈ Ioc 0 t ×ˢ Iio (-δ)} with hN
  have eP : ∀ u, u ∈ P ↔ u ∈ Ioc 0 t ∧ δ < MoT.Lev.jump f u := fun u =>
    ⟨fun h => h.2, fun h => ⟨(hδ.trans h.2).ne', h⟩⟩
  have eN : ∀ u, u ∈ N ↔ u ∈ Ioc 0 t ∧ MoT.Lev.jump f u < -δ := fun u =>
    ⟨fun h => h.2, fun h => ⟨(h.2.trans (neg_lt_zero.2 hδ)).ne, h⟩⟩
  have hU : largeJumps f δ t = P ∪ N := by
    ext u
    rw [mem_union, eP, eN, ← and_or_left]
    refine and_congr_right fun _ => ?_
    rw [lt_abs]
    exact or_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩
  have fP : P.Finite := hfin.subset (hU ▸ subset_union_left)
  have fN : N.Finite := hfin.subset (hU ▸ subset_union_right)
  have hd : Disjoint P N := disjoint_left.2 fun u h1 h2 => by
    have a := ((eP u).1 h1).2; have b := ((eN u).1 h2).2; linarith
  unfold cutoffSum largeSum
  rw [lintegral_marks (g := fun x => x) _ _ (measurableSet_Ioc.prod measurableSet_Ioi) measurable_id
      (fun z hz => (hδ.trans hz.2).le) fP,
    lintegral_marks (g := fun x => -x) _ _ (measurableSet_Ioc.prod measurableSet_Iio) measurable_neg
      (fun z hz => by have : z.2 < -δ := hz.2; linarith) fN,
    hU, finsum_mem_union hd fP fN]
  rw [finsum_mem_neg_distrib _ fN, sub_neg_eq_add]

lemma scalarRun_recovery : ∀ᵐ j ∂jumpLaw, ∀ T, SideRecovery (fun t => scalarRun t j) T := by
  filter_upwards [signed_compensated jumpLaw_poisson MoT.S04J0.measurable_pointMeasure
      (by norm_num),
    signed_atoms (c := 1 / 2) (by norm_num) criticalIndex false
      jumpLaw_poisson MoT.S04J0.measurable_pointMeasure,
    scalarRun_levy.zero, scalarRun_levy.cadlag] with j h1 h2 h0 hc T η hη
  have h3 := Metric.tendstoUniformlyOn_iff.1 (h1 T) η hη
  filter_upwards [h3] with n hn t ht
  have h4 := hn t ht
  have h5 : compensatedSum (1 / 2) (criticalIndex : ℝ) false (MoT.pointMeasure j) (cutoff n) t =
      largeSum (fun t => scalarRun t j) ((1 / 2 : ℝ) ^ n) t := by
    simp only [compensatedSum, cutoffDrift_symmetric, mul_zero, add_zero]
    rw [h2]
    exact cutoffSum_marks (f := fun t => scalarRun t j) hc (cutoff_pos n) t
  rw [h5, Real.dist_eq] at h4
  simp only [h0, sub_zero]
  exact h4

/-- What holds almost surely for the scalar run holds for both coordinates of the raw pair. -/
theorem raw_of_run {S : (ℝ≥0 → ℝ) → Prop} (hS : ∀ᵐ j ∂jumpLaw, S fun t => scalarRun t j) :
    ∀ᵐ w ∂S07.rawCauchyLaw, ∀ a, S fun t => S07.coordinate a (w.val t) := by
  have : StandardBorelSpace (Option JumpSpace) := IGBlueprint.Lib.N79_1Std.option_standard
  let ρ : Measure (JumpList × JumpList) := jumpLaw.prod jumpLaw
  let X : ℝ≥0 → JumpList × JumpList → ℝ × ℝ := fun t p => (scalarRun t p.1, scalarRun t p.2)
  have hmX : ∀ t, Measurable (X t) := fun t =>
    ((measurable_scalarRun t).comp measurable_fst).prodMk
      ((measurable_scalarRun t).comp measurable_snd)
  have hL : MoT.Lev.IsLevy (fun t p => (X t p).1) ρ :=
    F04.Transfer.levy_pullback scalarRun_levy measurable_scalarRun measurePreserving_fst
  have hR : MoT.Lev.IsLevy (fun t p => (X t p).2) ρ :=
    F04.Transfer.levy_pullback scalarRun_levy measurable_scalarRun measurePreserving_snd
  have hc : ∀ᵐ p ∂ρ, IsCadlag fun t => X t p := by
    filter_upwards [hL.cadlag, hR.cadlag] with p h1 h2
    exact h1.continuous_comp₂ h2 (φ := fun x y : ℝ => (x, y)) continuous_id
  obtain ⟨φ, hφ, he⟩ := F04.CanonicalLaw.cadlag_version (Measurable.of_eval hmX) hc
  have hmL : ∀ t, Measurable (fun w : F04.CadlagPath => (w.val t).1) := fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).fst
  have hmR : ∀ t, Measurable (fun w : F04.CadlagPath => (w.val t).2) := fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).snd
  have heL : ∀ᵐ p ∂ρ, ∀ t, (X t p).1 = ((φ p).val t).1 := by
    filter_upwards [he] with p hp t
    exact (congrArg (fun w : F04.CoordinatePath => (w t).1) hp).symm
  have heR : ∀ᵐ p ∂ρ, ∀ t, (X t p).2 = ((φ p).val t).2 := by
    filter_upwards [he] with p hp t
    exact (congrArg (fun w : F04.CoordinatePath => (w t).2) hp).symm
  have hi : IndepFun (fun p t => (X t p).1) (fun p t => (X t p).2) ρ :=
    indepFun_prod (Measurable.of_eval measurable_scalarRun) (Measurable.of_eval measurable_scalarRun)
  have hP : F04.IsCauchyPairLaw (ρ.map φ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
    · exact F04.Transfer.levy_map hmL
        (fun w => w.property.continuous_comp continuous_fst) hφ (F04.Transfer.levy_congr hL heL)
    · exact F04.Transfer.levy_map hmR
        (fun w => w.property.continuous_comp continuous_snd) hφ (F04.Transfer.levy_congr hR heR)
    · apply (F04.Transfer.independent_pair_map_iff hφ
        (Measurable.of_eval hmL) (Measurable.of_eval hmR)).mpr
      exact hi.congr (heL.mono fun p hp => funext hp) (heR.mono fun p hp => funext hp)
    · intro t
      exact F04.CanonicalLaw.law_map hφ (hmL t)
        (((scalarRun_law t).comp measurePreserving_fst.hasLaw).congr
          (heL.mono fun p hp => (hp t).symm))
    · intro t
      exact F04.CanonicalLaw.law_map hφ (hmR t)
        (((scalarRun_law t).comp measurePreserving_snd.hasLaw).congr
          (heR.mono fun p hp => (hp t).symm))
  rw [F04.raw_cauchy_unique P164.rawCauchyLaw_spec hP]
  apply ThickPoints.Ha.ae_map_of_ae hφ
  filter_upwards [he, measurePreserving_fst.quasiMeasurePreserving.ae hS,
    measurePreserving_snd.quasiMeasurePreserving.ae hS] with p h1 h2 h3 a
  rw [h1]
  cases a
  · exact h2
  · exact h3

lemma sideRecovery_congr {f g : ℝ≥0 → ℝ} {T : ℝ≥0} {c : ℝ} (hv : ∀ u ≤ T, g u = c + f u)
    (hj : ∀ u ≤ T, MoT.Lev.jump f u = MoT.Lev.jump g u) (hf : SideRecovery f T) :
    SideRecovery g T := by
  intro η hη
  filter_upwards [hf η hη] with n hn t ht
  have hs : largeSum f ((1 / 2 : ℝ) ^ n) t = largeSum g ((1 / 2 : ℝ) ^ n) t := by
    have h1 : largeJumps f ((1 / 2 : ℝ) ^ n) t = largeJumps g ((1 / 2 : ℝ) ^ n) t := by
      ext u
      refine and_congr_right fun hu => ?_
      rw [hj u (hu.2.trans ht)]
    unfold largeSum
    rw [h1]
    exact finsum_mem_congr rfl fun u hu => hj u (hu.1.2.trans ht)
  rw [hv t ht, hv 0 (zero_le (a := T)), ← hs, add_sub_add_left_eq_sub]
  exact hn t ht

/-- The jump sums recover the corner path on every compact surviving interval. -/
theorem corner_recovery {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂S07.cornerLaw z, ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → ∀ a,
      SideRecovery (S07.sidePath v a) T := by
  have key : ∀ q : ℚ≥0, ∀ᵐ v ∂S07.cornerLaw z, ((q : ℝ≥0) : ℝ≥0∞) < v.1 →
      ∀ a, SideRecovery (fun t => S07.coordinate a ((stopCadlag (q : ℝ≥0) v.2).val t)) q := by
    intro q
    refine corner_of_raw hz q (Φ := fun y => ∀ a,
      SideRecovery (fun t => S07.coordinate a (y.val t)) q) ?_
    filter_upwards [raw_of_run (S := fun f => ∀ T, SideRecovery f T) scalarRun_recovery] with w hw a
    refine sideRecovery_congr (c := S07.coordinate a z) (fun u hu => ?_) (fun u hu => ?_) (hw a q)
    · change S07.coordinate a (z + w.val (min u q)) = _
      rw [min_eq_left hu, P164.coordinate_add]
    have h1 := jump_stop (P164.coord_cadlag a (shiftCadlag z w)) hu
    have h2 := jump_shift _ (P164.coord_cadlag a w) (S07.coordinate a z) u
    refine h2.symm.trans (Eq.trans ?_ h1.symm)
    congr 1
    funext s
    exact (P164.coordinate_add a z (w.val s)).symm
  filter_upwards [ae_all_iff.mpr key] with v hv T hT a η hη
  obtain ⟨t', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hT
  obtain ⟨q, hq1, hq2⟩ := P164.rat_between (ENNReal.coe_lt_coe.mp h1)
  have h3 := hv q ((ENNReal.coe_lt_coe.mpr hq2).trans h2) a
  have h4 : SideRecovery (S07.sidePath v a) q :=
    sideRecovery_congr (c := 0) (fun u hu => by
      show S07.coordinate a (v.2.val u) = 0 + S07.coordinate a (v.2.val (min u q))
      rw [min_eq_left hu, zero_add])
      (fun u hu => jump_stop (P164.coord_cadlag a v.2) hu) h3
  exact (h4 η hη).mono fun n hn t ht => hn t (ht.trans hq1.le)

end CriticalFK.P151
