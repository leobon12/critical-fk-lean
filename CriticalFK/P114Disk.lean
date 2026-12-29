import CriticalFK.P114Creep
import CriticalFK.P114Lift
import CriticalFK.P100Zone
import CriticalFK.P100Mass
import CriticalFK.P104Cont

/-! P114: almost sure facts of the strip with a branch, read on the disks with prescribed lengths. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P100 (Conv Fine2 flat seenFrom cc scaleB)
open P110 (tra)

variable {γ : ℝ}

/-- For almost all splits no mark is at the point `1`. -/
theorem ae_off_one (h : Subcritical γ) : ∀ᵐ z ∂volume.restrict positiveSplits, ∀ᵐ d ∂J γ z, d.1.2 ≠ 1 ∧ d.2 ≠ 1 := by
  have hγ := P105.sub04 h
  have mM : MeasurableSet {d : MarkedD | d.1.2 ≠ 1 ∧ d.2 ≠ 1} :=
    (measurable_fst.snd (measurableSet_singleton 1).compl).inter (measurable_snd (measurableSet_singleton 1).compl)
  have mJ := P101.measurable_J (Or.inl hγ)
  have mF : Measurable fun z : Split => J γ z {d : MarkedD | d.1.2 ≠ 1 ∧ d.2 ≠ 1}ᶜ := (Measure.measurable_coe mM.compl).comp mJ
  have key : ∀ s : ℝ, 0 < s → ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), S04.prescribedTargetLaw γ s t {d : MarkedD | d.1.2 ≠ 1 ∧ d.2 ≠ 1}ᶜ = 0 := by
    intro s hs
    have hd := P91.diskLaw_good hγ hs
    have hP := P101.disk_prob (Or.inl hγ) s
    have h1 : ∀ᵐ p ∂S04.sampledRootLaw γ s, S04.CircleLength p.1.2.2 s ∧ p.2 ≠ 1 := by
      rw [P91.sampled_eq]
      refine P91.ae_graph _ (((P91.measurableSet_circleLength s).preimage measurable_fst.snd.snd).inter
        (measurable_snd (measurableSet_singleton 1).compl)) (hd.mono fun d hd => ?_)
      have h2 : ∀ᵐ x ∂S04.lengthProbability d.2.2, x ≠ 1 := by
        rw [ae_iff]
        simp only [not_not]
        show ((d.2.2 : Measure ℂ) univ)⁻¹ • (d.2.2 : Measure ℂ) {1} = 0
        rw [hd.2.2.1 1, smul_zero]
      filter_upwards [show ∀ᵐ x ∂(P91.lenOf id measurable_id) d, x ≠ 1 from h2] with x hx using ⟨hd, hx⟩
    have h3 : ((S04.sampledRootLaw γ s).bind fun p => (S04.lengthProbability p.1.2.2).map fun y => (p, y)) {d : MarkedD | d.1.2 ≠ 1 ∧ d.2 ≠ 1}ᶜ = 0 := by
      refine P91.ae_graph (P91.lenOf (fun p : S04.RootedState => p.1) measurable_fst) mM (h1.mono fun p hp => ?_)
      have h2 : ∀ᵐ x ∂S04.lengthProbability p.1.2.2, x ≠ 1 := by
        rw [ae_iff]
        simp only [not_not]
        show ((p.1.2.2 : Measure ℂ) univ)⁻¹ • (p.1.2.2 : Measure ℂ) {1} = 0
        rw [hp.1.2.2.1 1, smul_zero]
      filter_upwards [show ∀ᵐ x ∂(P91.lenOf (fun p : S04.RootedState => p.1) measurable_fst) p, x ≠ 1 from h2] with x hx using ⟨hp.2, hx⟩
    have mT : Measurable (S04.prescribedTargetLaw γ s) := by
      rw [show S04.prescribedTargetLaw γ s = S05.J γ ∘ fun t : ℝ => ((s * t, s * (1 - t)) : Split) from funext fun t => (P100.J_polar γ hs t).symm]
      exact mJ.comp (by fun_prop)
    rw [P91.tonelli hs hd, Measure.bind_apply mM.compl mT.aemeasurable] at h3
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe mM.compl).comp mT)).1 h3
  have h4 : ∫⁻ z in positiveSplits, J γ z {d : MarkedD | d.1.2 ≠ 1 ∧ d.2 ≠ 1}ᶜ = 0 := by
    rw [P100.lintegral_polar mF]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_).trans lintegral_zero
    have hs' : 0 < s := hs
    simp only [P100.J_polar γ hs']
    rw [lintegral_congr_ae (key s hs')]
    simp
  exact (lintegral_eq_zero_iff mF).1 h4

/-- The strip field of a disk, as a measurable function. -/
def fl (γ : ℝ) (q : MarkedD) : S04.StripField := P110.praw γ (unitField γ q.1.1) (P110.sel (q.1.2, q.2)).1 (P110.sel (q.1.2, q.2)).2

theorem fl_eq {d : MarkedD} (hd : P112.Marks d) : fl γ d = flat γ d := by
  unfold fl
  rw [P110.sel_eq (p := (d.1.2, d.2)) ⟨hd.1, hd.2.1, hd.2.2⟩]
  refine MoT.S03S2.chg_congr' γ (fun u _ => ?_) _
  show P110.Mo _ (P110.mid _ _) _ = P110.Mo _ (P101.mid _ _) _
  rw [P110.mid_same]

theorem split_ac (γ : ℝ) : volume.restrict positiveSplits ≪ splitIntensity γ (diskConstant γ) := by
  have mt : Measurable fun z : Split => total z := measurable_fst.add measurable_snd
  refine withDensity_absolutelyContinuous' ((mt.pow_const _).const_mul _).ennreal_ofReal.aemeasurable ?_
  have hS : MeasurableSet positiveSplits := P104.isOpen_positive.measurableSet
  filter_upwards [ae_restrict_mem hS] with z hz
  have h0 : 0 < total z := add_pos hz.1 hz.2
  exact (ENNReal.ofReal_pos.2 (mul_pos (P100.diskConstant_pos γ) (Real.rpow_pos_of_pos h0 _))).ne'

/-- **Transfer from the strips to the disks with prescribed lengths.** -/
theorem strip_to_disk (h0 : U4_4_exploration) (h1 : U4_4_strip) (h : Subcritical γ) {R : S04.StripField → Geometry → Prop}
    (hR : ∀ᵐ p ∂(sigmaD γ).prod (branchLaw (kappa γ)), R (liftField p.1) p.2) :
    ∀ᵐ z ∂volume.restrict positiveSplits, ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)),
      ∃ v b, P112.Marks p.1 ∧ Conv (kappa γ) b ∧ Same p.2 (branchGeometry (kappa γ) b) ∧
        R (tra γ v (flat γ p.1)) (branchGeometry (kappa γ) (scaleB (cc v) b)) := by
  obtain ⟨-, sD, ml, -⟩ := h1 γ h
  have hB := (h0.2.2 γ h).2.1
  have hm := ((h0.2.2 γ h).2.2.1)
  have hγ := P105.sub04 h
  obtain ⟨B, hB'⟩ := P100.exists_nice h
  set P := branchSampleLaw (kappa γ)
  -- samples in the place of geometries
  have a1 : ∀ᵐ q ∂(sigmaD γ).prod P, R (liftField q.1) (branchGeometry (kappa γ) q.2) := by
    obtain ⟨Z, hZ, mZ, zZ⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
    have b1 : ∀ᵐ q ∂(sigmaD γ).prod P, (q.1, hm.mk _ q.2) ∉ Z := by
      refine (Measure.ae_prod_iff_ae_ae ((measurable_fst.prodMk (hm.measurable_mk.comp measurable_snd)) mZ).compl).2 ?_
      filter_upwards [(Measure.measure_prod_null mZ).1 zZ] with l hl
      have b2 : ∀ᵐ b ∂P, branchGeometry (kappa γ) b ∉ Prod.mk l ⁻¹' Z := ae_of_ae_map hm (measure_eq_zero_iff_ae_notMem.1 hl)
      filter_upwards [b2, hm.ae_eq_mk] with b b3 b4
      rw [b4] at b3; exact b3
    filter_upwards [b1, Measure.quasiMeasurePreserving_snd.ae hm.ae_eq_mk] with q b2 b3
    by_contra k
    rw [b3] at k
    exact b2 (hZ k)
  -- the law of the field
  set ν : Measure S04.StripField := (sigmaD γ).map liftField
  have a2 : ∀ᵐ q ∂ν.prod P, R q.1 (branchGeometry (kappa γ) q.2) := by
    have e : ν.prod P = ((sigmaD γ).prod P).map (Prod.map liftField id) := by
      conv_lhs => rw [← Measure.map_id (μ := P)]
      exact Measure.map_prod_map _ _ ml measurable_id
    rw [e]
    exact (P100.ae_map_any (ml.prodMap measurable_id)).2 a1
  obtain ⟨N, hN, mN, zN⟩ := exists_measurable_superset_of_null (ae_iff.1 a2)
  set Φ : S04.StripField → ℝ≥0∞ := fun k => P (Prod.mk k ⁻¹' N)
  have mΦ : Measurable Φ := measurable_measure_prodMk_left mN
  have a3 : ∀ᵐ l ∂sigmaD γ, Φ (liftField l) = 0 := ae_of_ae_map ml.aemeasurable ((Measure.measure_prod_null mN).1 zN)
  have mfl : Measurable (fl γ) := P110.measurable_rawq γ
  filter_upwards [(split_ac γ).ae_le (P100.ae_disint h1 h (p := fun k => Φ k = 0) a3), ae_off_one h, ae_restrict_mem P104.isOpen_positive.measurableSet] with z b1 b2 hz
  have sJ := J_prob h hz
  have b3 : ∀ᵐ d ∂J γ z, P112.Marks d := P112.ae_marks h hz
  have b4 : ∀ᵐ d ∂J γ z, ∀ᵐ v : ℝ, Φ (tra γ v (fl γ d)) = 0 := by
    filter_upwards [b1, b2, b3, P104.parent_ae hγ hB'.meas hB'.full hz] with d c1 c2 c3 c4
    obtain ⟨t, ht⟩ := P100.flat_seen (γ := γ) (H := d.1.1.1) (x := d.1.2) (b := d.2) ⟨c3.1, c3.2.1, c2.1, c2.2, c3.2.2⟩
    rw [← c4.state] at ht
    have ht' : flat γ d = tra γ t (seenFrom γ d) := ht
    have := (quasiMeasurePreserving_add_right (volume : Measure ℝ) t).ae c1
    filter_upwards [this] with v hv
    rw [fl_eq c3, ht', P110.tra_tra]; exact hv
  have m1 : Measurable fun q : MarkedD × ℝ => Φ (tra γ q.2 (fl γ q.1)) :=
    mΦ.comp ((P110.measurable_tra γ).comp ((mfl.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨v, hv⟩ := ((Measure.ae_ae_comm (μ := J γ z) (ν := (volume : Measure ℝ)) (p := fun d v => Φ (tra γ v (fl γ d)) = 0) (m1 (measurableSet_singleton 0))).1 b4).exists
  have m2 : Measurable fun q : MarkedD × BranchSample => (tra γ v (fl γ q.1), scl (cc v) q.2) :=
    ((P110.measurable_tra γ).comp ((mfl.comp measurable_fst).prodMk measurable_const)).prodMk ((meas_scl _).comp measurable_snd)
  have b5 : ∀ᵐ q ∂(J γ z).prod P, (tra γ v (fl γ q.1), scl (cc v) q.2) ∉ N := by
    refine (Measure.ae_prod_iff_ae_ae (m2 mN).compl).2 ?_
    filter_upwards [hv] with d hd
    exact (scl_quasi (kappa γ) (P100.cc_pos v)).ae (measure_eq_zero_iff_ae_notMem.1 hd)
  refine lift_sample (μ := J γ z) h0 h (Q := fun d g => ∃ v b, P112.Marks d ∧ Conv (kappa γ) b ∧ Same g (branchGeometry (kappa γ) b) ∧
    R (tra γ v (flat γ d)) (branchGeometry (kappa γ) (scaleB (cc v) b))) (p := fun d b => P112.Marks d ∧ (tra γ v (fl γ d), scl (cc v) b) ∉ N) ?_ ?_
  · filter_upwards [b5, Measure.quasiMeasurePreserving_fst.ae b3] with q c1 c2 using ⟨c2, c1⟩
  · intro d b g hp hc hs
    refine ⟨v, b, hp.1, hc, hs, ?_⟩
    have h6 : R (tra γ v (fl γ d)) (branchGeometry (kappa γ) (scl (cc v) b)) := by
      by_contra k; exact hp.2 (hN k)
    rwa [geo_scl (P100.cc_pos v) hc.1, fl_eq hp.1] at h6

end CriticalFK.P114
