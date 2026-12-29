import CriticalFK.S05DefsAuxiliary
import MoT.S06O2R
import MoT.S05M6

/-! P110: translations of a field on the strip, and how the transverse average and the centre change with them. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Real
namespace CriticalFK.P110
open CriticalFK.S04 Lib.N76_1Fin Lib.N76_1CirclePatch Lib.N76_1CircleRead

/-- Translation of a field on the strip. -/
def tra (γ t : ℝ) (h : StripField) : StripField := chg γ quantumStrip (fun z => z + (t : ℂ)) h

theorem conf_tra (t : ℝ) : Conf (fun z : ℂ => z + (t : ℂ)) quantumStrip quantumStrip := by
  refine ⟨(differentiable_id.add_const _).differentiableOn, (add_left_injective _).injOn, fun z hz => ?_⟩
  have h := S06O2.mem_strip.1 hz
  exact S06O2.mem_strip.2 (by simpa using h)

theorem corr_tra (γ t : ℝ) (z : ℂ) : corr γ (fun z : ℂ => z + (t : ℂ)) z = 0 := by
  simp [corr]

theorem tra_eq (γ t : ℝ) (h : StripField) : tra γ t h = pullAdd quantumStrip (fun z => z + (t : ℂ)) (fun _ => 0) h :=
  Lib.N21_2Fin.pullAdd_congr_window h (fun _ _ => rfl) fun z _ => corr_tra γ t z

theorem tra_tra (γ s t : ℝ) (h : StripField) : tra γ s (tra γ t h) = tra γ (s + t) h := by
  have h1 := conf_tra t
  have h2 := conf_tra s
  have c0 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points quantumStrip) := continuousOn_const
  rw [tra_eq, tra_eq, tra_eq, Lib.N4_6FieldCompose.pullAdd_comp h1.diff h1.inj h1.maps c0 h2.diff h2.inj h2.maps c0 h]
  refine Lib.N21_2Fin.pullAdd_congr_window h (fun z _ => ?_) fun z _ => by simp
  simp only [Function.comp, Complex.ofReal_add]; ring

theorem tra_zero (γ : ℝ) (h : StripField) : tra γ 0 h = h := by
  rw [tra_eq]
  refine (Lib.N21_2Fin.pullAdd_congr_window h (g := id) (b := fun _ => 0) (fun z _ => by simp) fun _ _ => rfl).trans ?_
  rw [Lib.N21_2.pullAdd_id_restrict le_rfl]
  exact Lib.N25_2.fld_ext fun φ => by
    rw [Lib.N2_3R.restrictField_apply le_rfl]
    congr 1
    exact S06O2.test_ext fun z => S03F1.asTest_apply le_rfl φ z

theorem measurable_tra (γ : ℝ) : Measurable fun q : StripField × ℝ => tra γ q.2 q.1 := by
  refine S05M6.measurable_chg_family γ (F := fun (t : ℝ) z => z + (t : ℂ)) (fun t => conf_tra t) fun z _ => ?_
  fun_prop

theorem ball_tra {t : ℝ} {z : ℂ} {r : ℝ} : Metric.closedBall (z + (t : ℂ)) r ⊆ points quantumStrip ↔
    Metric.closedBall z r ⊆ points quantumStrip := by
  constructor <;> intro h w hw
  · have h1 := S06O2.mem_strip.1 (@h (w + t) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw))
    exact S06O2.mem_strip.2 (by simpa using h1)
  · have h1 := S06O2.mem_strip.1 (@h (w - t) (by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
      rwa [show w - (t : ℂ) - z = w - (z + t) by ring]))
    exact S06O2.mem_strip.2 (by simpa using h1)

theorem tra_test {γ t : ℝ} (h : StripField) {φ ψ : Test quantumStrip} (hψ : ∀ z, ψ (z + (t : ℂ)) = φ z) :
    tra γ t h φ = h ψ := by
  have hc := conf_tra t
  rw [tra_eq]
  obtain ⟨P, p1, p2, -, p4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (b := fun _ => (0 : ℝ)) hc.diff hc.inj hc.maps
    continuousOn_const
  rw [p2]
  simp only [zero_mul, integral_zero, add_zero]
  congr 1
  refine S06O2.test_ext fun w => ?_
  have e : ((w - (t : ℂ)) + (t : ℂ)) = w := by ring
  by_cases hw : w ∈ points quantumStrip
  · have hw' : w - (t : ℂ) ∈ points quantumStrip :=
      S06O2.mem_strip.2 (by simpa using S06O2.mem_strip.1 hw)
    have := p4 φ _ hw'
    simp only [e] at this
    have hd : deriv (fun z : ℂ => z + (t : ℂ)) (w - t) = 1 := by simp
    rw [hd, norm_one, one_pow, mul_one] at this
    rw [this, ← hψ, e]
  · have h1 : P φ w = 0 := image_eq_zero_of_notMem_tsupport fun h' => hw ((P φ).tsupport_subset h')
    have h2 : ψ w = 0 := image_eq_zero_of_notMem_tsupport fun h' => hw (ψ.tsupport_subset h')
    rw [h1, h2]

theorem circle_tra (γ t : ℝ) (h : StripField) (z : ℂ) (r : ℝ) :
    quantumCircle (tra γ t h) z r = quantumCircle h (z + (t : ℂ)) r := by
  unfold quantumCircle
  congr 1
  funext n
  unfold circleTerm
  by_cases hc : 0 < r ∧ Metric.closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points quantumStrip
  · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, ball_tra.2 hc.2⟩]
    refine tra_test h fun w => ?_
    rw [circleTest_apply hc.1 hc.2, circleTest_apply hc.1 (ball_tra.2 hc.2),
      Lib.N76_1CircleCovariance.circleKernel_translate, Lib.N76_1CircleCovariance.circleKernel_translate _ _ z]
    congr 1; ring
  · rw [ite_eq_right hc, ite_eq_right fun h' => hc ⟨h'.1, ball_tra.1 h'.2⟩]

theorem avg_tra (γ t : ℝ) (h : StripField) (y : ℝ) :
    S05.transverseAverage (tra γ t h) y = S05.transverseAverage h (y + t) := by
  unfold S05.transverseAverage
  congr 1
  funext n
  congr 2
  funext a
  rw [circle_tra]
  congr 1
  push_cast; ring

/-- The places of the maximum of the transverse average. -/
def tops (h : StripField) : Set ℝ := {u | S05.transverseAverage h u = sSup (range (S05.transverseAverage h))}

theorem gauge_eq (h : StripField) : S05.fieldGauge h = sInf (tops h) := rfl

theorem tops_tra (γ t : ℝ) (h : StripField) : tops (tra γ t h) = (fun u => u - t) '' tops h := by
  have hr : range (S05.transverseAverage (tra γ t h)) = range (S05.transverseAverage h) := by
    ext v; constructor
    · rintro ⟨y, rfl⟩; exact ⟨y + t, (avg_tra γ t h y).symm⟩
    · rintro ⟨y, rfl⟩; exact ⟨y - t, by rw [avg_tra]; simp⟩
  ext u
  simp only [tops, mem_ofPred_eq, mem_image, hr, avg_tra]
  constructor
  · intro h1; exact ⟨u + t, h1, by ring⟩
  · rintro ⟨v, hv, rfl⟩; simpa using hv

/-- The centre is well defined. -/
def Nice (h : StripField) : Prop := (tops h).Nonempty ∧ BddBelow (tops h)

theorem gauge_tra {h : StripField} (H : Nice h) (γ t : ℝ) : S05.fieldGauge (tra γ t h) = S05.fieldGauge h - t := by
  rw [gauge_eq, gauge_eq, tops_tra]
  exact ((OrderIso.subRight t).map_csInf' H.1 H.2).symm

theorem nice_tra {h : StripField} (H : Nice h) (γ t : ℝ) : Nice (tra γ t h) := by
  rw [Nice, tops_tra]
  exact ⟨H.1.image _, Monotone.map_bddBelow (fun a b hab => sub_le_sub_right hab t) H.2⟩

theorem nice_of_eq {h : StripField} (H : tops h = {0}) : Nice h ∧ S05.fieldGauge h = 0 := by
  rw [Nice, gauge_eq, H]
  exact ⟨⟨singleton_nonempty _, bddBelow_singleton⟩, csInf_singleton _⟩

end CriticalFK.P110
