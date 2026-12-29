import CriticalFK.P604Plan
import MoT.S03TWN

/-! P844: `P604.Gap1`, Brownian motion of variance rate one with drift `-a`, split at its maximum. The library has the splitting for every variance
rate as the chart at the first hit (`MoT.S04B2.map_ch`); `MoT.S03TWN.n7Split` is the case of variance rate two, here is rate one, written with
`P604.maxPath`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P844
open P604

/-- The path which is added: `t ↦ g t + a t`. -/
def addLin (a : ℝ) (g : MoT.HalfPath) : MoT.HalfPath := ⟨fun t => a * t + g t, by fun_prop⟩

theorem meas_addLin (a : ℝ) : Measurable (addLin a) := by
  rw [ContinuousMap.measurable_iff_eval]
  exact fun t => ((continuous_eval_const t).measurable).const_add _

/-- The measurable version of `maxPath`. -/
def mpath (a : ℝ) (q : Two × ℝ) : MoT.HalfPath :=
  addLin a (S03TWN.rst (S04B2.two 0 (S04B2.pt (q.2 - 0, S04B2.cp 1 a q.1.1, S04B2.cp 1 a q.1.2))))

theorem meas_mpath (a : ℝ) : Measurable (mpath a) := by
  refine (meas_addLin a).comp (S03TWN.meas_rst.comp ((S04B2.continuous_two 0).measurable.comp (S04B2.measurable_pt.comp ?_)))
  exact (measurable_snd.sub_const 0).prodMk (((S04B2.measurable_cp 1 a).comp measurable_fst.fst).prodMk
    ((S04B2.measurable_cp 1 a).comp measurable_fst.snd))

/-- What is needed of one half: last visits to all levels, and it tends to infinity. -/
def Good (x : MoT.HalfPath) : Prop := (∀ m : ℝ, 0 < m → S04B2.GoodHalf m x) ∧ Tendsto x atTop atTop

theorem ae_good {a : ℝ} (ha : 0 < a) : ∀ᵐ b ∂S01.vectorWiener, Good (S04B2.cp 1 a b) := by
  have ht := S04L1.ae_tendsto_atTop one_pos ha.le (le_refl (0 : ℝ))
  rw [S04L1.condPosFrom_zero zero_le_one] at ht
  exact (S04B2.mp_cp 1 a).quasiMeasurePreserving.ae ((S04B2.ae_goodHalf one_pos ha).and ht)

/-- The last time at which the deficit is at most `M` is the last visit to `M`. -/
theorem endT_eq {a M : ℝ} (hM : 0 < M) {w : Two} (h : Good (S04B2.cp 1 a w.1)) :
    endT a w M = Lev.lastVisit (S04B2.cp 1 a w.1) M := by
  set x := S04B2.cp 1 a w.1 with hx
  obtain ⟨hL, hmax⟩ := (h.1 M hM).last
  have hd : ∀ t : ℝ, 0 ≤ t → dfc a w t = x t.toNNReal := fun t ht => by
    unfold dfc S01.radialDeficit; rw [ite_eq_left ht]; rfl
  refine IsGreatest.csSup_eq ⟨⟨NNReal.coe_nonneg _, ?_⟩, ?_⟩
  · rw [hd _ (NNReal.coe_nonneg _), Real.toNNReal_coe]; exact le_of_eq hL
  · rintro t ⟨ht, hle⟩
    rw [hd t ht] at hle
    obtain ⟨s, hs⟩ := eventually_atTop.1 (h.2.eventually_gt_atTop M)
    obtain ⟨u, hu, huM⟩ := intermediate_value_Icc (le_max_left t.toNNReal s) x.continuous.continuousOn
      ⟨hle, (hs _ (le_max_right _ _)).le⟩
    have := hu.1.trans (hmax huM)
    exact (Real.toNNReal_le_iff_le_coe).1 this

theorem maxPath_eq {a M : ℝ} (hM : 0 < M) {w : Two} (h1 : Good (S04B2.cp 1 a w.1)) (h2 : Good (S04B2.cp 1 a w.2)) :
    maxPath a (w, M) = mpath a (w, M) := by
  have z1 : S04B2.cp 1 a w.1 0 = 0 := (h1.1 1 one_pos).zero
  have z2 : S04B2.cp 1 a w.2 0 = 0 := (h2.1 1 one_pos).zero
  obtain ⟨p0, -, p2⟩ := S04B2.first_hit_path (m := M) (r := 0) (h1.1 (M - 0) (by linarith)) z2
  rw [p0] at p2
  have key : (fun t : ℝ≥0 => a * t + M - dfc a w (endT a w M - t)) = mpath a (w, M) := by
    funext t
    have e := p2 t
    rw [show Lev.lastVisit (S04B2.cp 1 a w.1) (M - 0) = Lev.lastVisit (S04B2.cp 1 a w.1) M by rw [sub_zero]] at e
    rw [endT_eq hM h1]
    set L := Lev.lastVisit (S04B2.cp 1 a w.1) M
    show _ = a * (t : ℝ) + S04B2.two 0 (S04B2.pt (M - 0, S04B2.cp 1 a w.1, S04B2.cp 1 a w.2)) (t : ℝ)
    rw [← e, add_sub_assoc]
    congr 1
    unfold dfc S01.radialDeficit
    split_ifs with h
    · rw [S04B2.two_left z2 (by linarith), show -(-(L : ℝ) + t) = L - t by ring]; rfl
    · rw [S04B2.two_right z1 (by linarith), show -(L : ℝ) + t = -(L - t) by ring]; rfl
  show Lev.toC (fun t : ℝ≥0 => a * t + M - dfc a w (endT a w M - t)) = _
  rw [key]
  ext t
  exact S04L2.toC_apply (mpath a (w, M)).continuous t

theorem ae_eq {a : ℝ} (ha : 0 < a) : maxPath a =ᵐ[twoLaw.prod (volume.restrict (Ioi (0 : ℝ)))] mpath a := by
  have g1 := (Measure.quasiMeasurePreserving_fst (μ := S01.vectorWiener) (ν := S01.vectorWiener)).ae (ae_good ha)
  have g2 := (Measure.quasiMeasurePreserving_snd (μ := S01.vectorWiener) (ν := S01.vectorWiener)).ae (ae_good ha)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := twoLaw) (ν := volume.restrict (Ioi (0 : ℝ)))).ae (g1.and g2),
    (Measure.quasiMeasurePreserving_snd (μ := twoLaw) (ν := volume.restrict (Ioi (0 : ℝ)))).ae (ae_restrict_mem measurableSet_Ioi)]
    with ⟨w, M⟩ h hM
  exact maxPath_eq hM h.1 h.2

/-- The height with its density. -/
theorem dens_eq (a : ℝ) : (twoLaw.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity (fun q =>
    ENNReal.ofReal (2 * a * Real.exp (-(2 * a * q.2)))) = twoLaw.prod ((maxInt 1 a).restrict (Ici 0)) := by
  have hf : Measurable fun m : ℝ => ENNReal.ofReal (2 * a * Real.exp (-(2 * a * m))) := by fun_prop
  rw [← prod_withDensity_right hf, ← restrict_withDensity measurableSet_Ioi]
  have e : maxInt 1 a = volume.withDensity fun m : ℝ => ENNReal.ofReal (2 * a * Real.exp (-(2 * a * m))) := by
    unfold maxInt
    congr 1; funext m
    rw [div_one, neg_mul]
  rw [e]
  congr 1
  exact Measure.restrict_congr_set ((withDensity_absolutelyContinuous _ _).ae_eq Ioi_ae_eq_Ici)

/-- **The splitting at the maximum**, for the measurable version. -/
theorem map_mpath {a : ℝ} (ha : 0 < a) : (twoLaw.prod ((maxInt 1 a).restrict (Ici 0))).map (mpath a) = MoT.wiener := by
  have hp : MeasurePreserving (fun q : TwoSided × ℝ => (q.1.2, q.2)) (twoSided.prod ((maxInt 1 a).restrict (Ici 0)))
      (twoLaw.prod ((maxInt 1 a).restrict (Ici 0))) :=
    (measurePreserving_snd (μ := MoT.wiener) (ν := twoLaw)).prod (MeasurePreserving.id _)
  have mr : Measurable (addLin a ∘ S03TWN.rst) := (meas_addLin a).comp S03TWN.meas_rst
  rw [← hp.map_eq, Measure.map_map (meas_mpath a) hp.measurable]
  have e1 : (mpath a ∘ fun q : TwoSided × ℝ => (q.1.2, q.2)) = (addLin a ∘ S03TWN.rst) ∘ S04B2.ch 1 a 0 := rfl
  rw [e1, ← Measure.map_map mr (S04B2.measurable_ch 1 a 0), ← S04B2.excM_restrict, S04B2.map_ch one_pos ha 0]
  have hc : ENNReal.ofReal (Real.exp (-(2 * a * 0 / 1))) = 1 := by simp
  have hq : MeasurePreserving (fun b : TwoSided => b.1) twoSided MoT.wiener := measurePreserving_fst
  have hfd : (fun b : TwoSided => MoT.Anc.toR (MoT.Anc.firstDown 1 a 0 b)) =ᵐ[twoSided] fun b => S04B2.two 0 (S04B2.fd 1 a b) := by
    filter_upwards [S04B2.ae_twoSided one_pos ha] with b hb using S04B2.toR_firstDown 0 hb.1 hb.2.2.1
  have hmt : Measurable fun b : TwoSided => S04B2.two 0 (S04B2.fd 1 a b) :=
    (S04B2.continuous_two 0).measurable.comp (S04B2.mp_fd 1 a).measurable
  rw [hc, one_smul, Measure.map_congr hfd, Measure.map_map mr hmt]
  refine (Measure.map_congr ?_).trans hq.map_eq
  filter_upwards [S04B2.ae_twoSided one_pos ha] with b hb
  ext t
  show a * (t : ℝ) + S04B2.two 0 (S04B2.fd 1 a b) (t : ℝ) = b.1 t
  have z : (S04B2.fd 1 a b).2 0 = 0 := hb.2.2.1
  rw [S04B2.two_right z t.coe_nonneg, Real.toNNReal_coe]
  show a * (t : ℝ) + (0 - (0 + √1 * -b.1 t + a * (t : ℝ))) = _
  rw [Real.sqrt_one]
  ring

/-- **`P604.Gap1`.** -/
theorem Gap1_of : CriticalFK.P604.Gap1 := fun a ha => by
  refine ⟨(meas_mpath a).aemeasurable.congr (ae_eq ha).symm, ?_⟩
  rw [Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_eq (ae_eq ha)), dens_eq, map_mpath ha]

end CriticalFK.P844
