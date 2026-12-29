import CriticalFK.P348Harm
import CriticalFK.P40DiskProcess
import IGBlueprint.Lib.N4_1CorrA

/-! P348: the field of a fixed disk seen in a small disk is a harmonic part plus an independent field of the same law, exactly
and for every sample; the constants do not depend on the place. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P348
open MoT.S03S2 InteractingSLE.GFF LQGMetric

/-- The chart of the disk of radius s around z. -/
def aff (z : ℂ) (s : ℝ) (w : ℂ) : ℂ := z + (s : ℂ) * w

abbrev Dk (r : ℝ) : Window := S01.diskWindow 0 r

theorem mem_Dk {r : ℝ} {z : ℂ} : z ∈ points (Dk r) ↔ ‖z‖ < r := mem_ball_zero_iff

theorem dist_aff {z : ℂ} {s : ℝ} (hs : 0 < s) (v w : ℂ) : dist (aff z s v) (aff z s w) = s * dist v w := by
  unfold aff
  rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]

theorem dist_aff_center {z : ℂ} {s : ℝ} (hs : 0 < s) (w : ℂ) : dist (aff z s w) z = s * ‖w‖ := by
  have := dist_aff (z := z) hs w 0
  rwa [show aff z s 0 = z by unfold aff; simp, dist_zero_right] at this

theorem aff_inv {z : ℂ} {s : ℝ} (hs : 0 < s) (y : ℂ) : aff z s ((y - z) / s) = y := by
  have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  unfold aff; field_simp; ring

theorem diff_aff (z : ℂ) (s : ℝ) : Differentiable ℂ (aff z s) := by unfold aff; fun_prop

theorem inj_aff {z : ℂ} {s : ℝ} (hs : 0 < s) : Function.Injective (aff z s) := fun v w h => by
  have h1 := dist_aff (z := z) hs v w
  rw [h, dist_self] at h1
  exact dist_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hs.ne')

theorem conf_aff {z : ℂ} {s : ℝ} (hs : 0 < s) (r : ℝ) : MoT.Conf (aff z s) (Dk r) (S01.diskWindow z (s * r)) :=
  ⟨(diff_aff z s).differentiableOn, (inj_aff hs).injOn, fun w hw => by
    change dist _ _ < _
    rw [dist_aff_center hs]; exact mul_lt_mul_of_pos_left (mem_Dk.1 hw) hs⟩

theorem conf_to {z : ℂ} {s : ℝ} (hs : 0 < s) {r : ℝ} {U : Window} (h : S01.diskWindow z (s * r) ≤ U) :
    MoT.Conf (aff z s) (Dk r) U := ⟨(conf_aff hs r).diff, (conf_aff hs r).inj, fun _ hz => h ((conf_aff hs r).maps hz)⟩

theorem image_aff {z : ℂ} {s : ℝ} (hs : 0 < s) (r : ℝ) : aff z s '' points (Dk r) = points (S01.diskWindow z (s * r)) := by
  refine Subset.antisymm (image_subset_iff.2 (conf_aff hs r).maps) fun y hy => ⟨(y - z) / s, ?_, aff_inv hs y⟩
  have h1 : dist y z < s * r := hy
  have h2 := dist_aff_center (z := z) hs ((y - z) / s)
  rw [aff_inv hs] at h2
  rw [mem_Dk]
  rw [h2] at h1
  exact lt_of_mul_lt_mul_left h1 hs.le

theorem comp_add' {U V : Window} {f : ℂ → ℂ} (hf : MoT.Conf f V U) (a b : Fld U) :
    MoT.S03F1.comp V f (a + b) = MoT.S03F1.comp V f a + MoT.S03F1.comp V f b := by
  refine fext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  unfold MoT.S03F1.comp
  rw [add_app, hψ.apply hf.diff hf.inj hf.maps continuousOn_const, hψ.apply hf.diff hf.inj hf.maps continuousOn_const,
    hψ.apply hf.diff hf.inj hf.maps continuousOn_const, add_app]
  simp

theorem comp_reg' {U V : Window} {f : ℂ → ℂ} (hf : MoT.Conf f V U) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    MoT.S03F1.comp V f (regular U u) = regular V fun z => u (f z) := by
  have h0 : MoT.S03F1.comp V f (0 : Fld U) = 0 := by
    have := comp_add' hf (0 : Fld U) 0
    rwa [add_zero, left_eq_add] at this
  have := comp_add hf 0 hu
  rwa [zero_add, h0, zero_add] at this

theorem harm_cont {V : Window} {g : ℂ → ℝ} (hg : InnerProductSpace.HarmonicOnNhd g (points V)) : ContinuousOn g (points V) :=
  fun z hz => (hg z hz).1.continuousAt.continuousWithinAt

/-- What the split of the field of the disk of radius R in the disk of radius s r around z gives. `w` is the harmonic part as a
field on the big disk, `i` the inner field at unit scale, `Y` bounds the harmonic part. -/
structure Patch (R r κ : ℝ) (z : ℂ) (s : ℝ) (M : ℝ → ℝ≥0∞) (w : Fld (Dk R) → Fld (Dk R)) (i : Fld (Dk R) → Fld (Dk r))
    (Y : Fld (Dk R) → ℝ) : Prop where
  mw : Measurable w
  mi : Measurable i
  mY : Measurable Y
  Y0 : ∀ T, 0 ≤ Y T
  split : ∀ h, MoT.S03F1.comp (Dk r) (aff z s) h = MoT.S03F1.comp (Dk r) (aff z s) (w h) + i h
  law : (S01.diskLaw 0 R).map (fun h => (w h, i h)) = ((S01.diskLaw 0 R).map w).prod (S01.diskLaw 0 r)
  harm : ∀ᵐ h ∂S01.diskLaw 0 R, ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points (Dk r)) ∧
    MoT.S03F1.comp (Dk r) (aff z s) (w h) = regular (Dk r) g ∧ ∀ v : ℂ, ‖v‖ ≤ κ → |g v| ≤ Y (w h)
  out : ∀ᵐ h ∂S01.diskLaw 0 R, ∀ W : Window, W ≤ Dk R → Disjoint (points W) (Metric.closedBall z (s * r)) →
    restrictField W (w h) = restrictField W h
  mom : ∀ t, 0 ≤ t → ∫⁻ h, ENNReal.ofReal (Real.exp (t * Y (w h))) ∂S01.diskLaw 0 R ≤ M t

theorem Patch.law_i {R r κ : ℝ} {z : ℂ} {s : ℝ} {M : ℝ → ℝ≥0∞} {w : Fld (Dk R) → Fld (Dk R)} {i : Fld (Dk R) → Fld (Dk r)}
    {Y : Fld (Dk R) → ℝ} (H : Patch R r κ z s M w i Y) (hR : 0 < R) (hr : 0 < r) : (S01.diskLaw 0 R).map i = S01.diskLaw 0 r := by
  have := P53.disk_probability 0 hR
  have := P53.disk_probability 0 hr
  have : IsProbabilityMeasure ((S01.diskLaw 0 R).map w) := (Measure.isProbabilityMeasure_map_iff H.mw.aemeasurable).2 inferInstance
  have h1 := congrArg (Measure.map Prod.snd) H.law
  rw [Measure.map_map measurable_snd (H.mw.prodMk H.mi), Measure.map_snd_prod, measure_univ, one_smul] at h1
  exact h1

/-- **The split**, with one moment bound for all places z. -/
theorem exists_patch {R r κ s : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hr : κ < r) (hs : 0 < s) :
    ∃ M : ℝ → ℝ≥0∞, (∀ t, M t ≠ ⊤) ∧ ∀ z : ℂ, S01.diskWindow z (s * r) ≤ Dk R →
      ∃ w i Y, Patch R r κ z s M w i Y := by
  have hr0 : 0 < r := hκ.trans hr
  have hb : Bornology.IsBounded ((Dk R : Window) : Set ℂ) := Metric.isBounded_ball
  obtain ⟨M, hM, H⟩ := harm_sup_unif hb (κ := s * κ) (ρ := s * r) (by positivity) (by gcongr)
  refine ⟨M, hM, fun z hsub => ?_⟩
  have hadm : ZBAdmissible (Dk R) := P40.disk_admissible 0 R
  have hP := P53.disk_probability 0 hR
  have hZ : IsZeroBoundaryGFF (Dk R) id (S01.diskLaw 0 R) := P40.disk_zeroGFF 0 R
  obtain ⟨G, mG, hG⟩ := exists_markovMap hsub hadm
  have H1 : IsMarkovDecomposition (S01.diskWindow z (s * r)) (Dk R) id G (S01.diskLaw 0 R) := hG hZ
  obtain ⟨Y, mY, hY0, hYm, hYb⟩ := H z hsub hZ H1
  have mw : Measurable fun h : Fld (Dk R) => h - G h :=
    measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp mG)
  have hc := conf_aff (z := z) hs r
  have hc' := conf_to hs hsub
  have mc := MoT.S03F1.measurable_comp hc'
  have mi : Measurable fun h : Fld (Dk R) => MoT.S03F1.comp (Dk r) (aff z s) (G h) := mc.comp mG
  refine ⟨fun h => h - G h, fun h => MoT.S03F1.comp (Dk r) (aff z s) (G h), Y, mw, mi, mY, hY0, fun h => ?_, ?_, ?_, ?_, hYm⟩
  · rw [← comp_add' hc', sub_add_cancel]
  · have hz : IsZeroBoundaryGFF (Dk r) (fun h => MoT.S03F1.comp (Dk r) (aff z s) (G h)) (S01.diskLaw 0 R) := by
      have h1 := comp_zb hc (image_aff hs r) (gff_iff_zb.2 ⟨hP, H1.isZeroBoundaryGFF⟩)
      have h2 := (gff_iff_zb.1 h1).2
      have e : (fun h => MoT.S03F1.comp (Dk r) (aff z s) (G h)) =
          fun h => MoT.S03F1.comp (Dk r) (aff z s) (restrictDist (S01.diskWindow z (s * r)) (G h)) :=
        funext fun h => by rw [← Lib.N25_2.restrictField_eq hsub, comp_rest hc hsub]
      rw [e]; exact h2
    have hi : IndepFun (fun h => h - G h) (fun h => MoT.S03F1.comp (Dk r) (aff z s) (G h)) (S01.diskLaw 0 R) :=
      H1.indepFun.symm.comp measurable_id mc
    refine ((indepFun_iff_map_prod_eq_prod_map_map mw.aemeasurable mi.aemeasurable).1 hi).trans ?_
    congr 1
    have := IsZeroBoundaryGFF.map_eq hz (P40.disk_zeroGFF 0 r)
    rwa [Measure.map_id] at this
  · filter_upwards [H1.ae_harmonic, hYb] with h ⟨g, hg, hgφ⟩ hb
    have hgc : ContinuousOn g (points (S01.diskWindow z (s * r))) := harm_cont hg
    have e1 : restrictField (S01.diskWindow z (s * r)) (h - G h) = regular (S01.diskWindow z (s * r)) g := by
      refine fext fun φ => ?_
      rw [Lib.N25_2.restrictField_eq hsub, reg_apply (loc_cont hgc)]
      exact hgφ φ
    refine ⟨fun v => g (aff z s v), fun v hv => ?_, ?_, fun v hv => ?_⟩
    · exact Lib.N4_1.harmonicAt_comp (hg _ (hc.maps hv)) ((diff_aff z s).analyticAt v)
    · rw [← comp_rest hc hsub, e1, comp_reg' hc hgc]
    · exact hb g ⟨hg, hgφ⟩ _ (by rw [Metric.mem_closedBall, dist_aff_center hs]; gcongr)
  · filter_upwards [H1.ae_restrictDist_outside_eq_zero] with h hh W hW hd
    have h1 : W ≤ outsideOpens (S01.diskWindow z (s * r)) (Dk R) := fun y hy =>
      ⟨hW hy, fun hc => disjoint_left.1 hd hy (Metric.closure_ball_subset_closedBall hc)⟩
    have h2 : outsideOpens (S01.diskWindow z (s * r)) (Dk R) ≤ Dk R := outsideOpens_le _ _
    have h3 : restrictField W (G h) = 0 := by
      rw [← rest_rest h1 h2, Lib.N25_2.restrictField_eq h2, hh]
      refine fext fun φ => ?_
      rw [MoT.S03F1.restrict_eval h1]; rfl
    have h4 : restrictField W h = restrictField W (h - G h) + restrictField W (G h) := by rw [← rest_add hW, sub_add_cancel]
    rw [h4, h3, add_zero]

end CriticalFK.P348
