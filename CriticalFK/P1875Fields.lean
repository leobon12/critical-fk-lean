import CriticalFK.P1875Small
import CriticalFK.P1602Fields
import CriticalFK.P923Chart

/-! P1875: the fields around 0 (window `nest`), read in the ball `big` around 10. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875
open I01 P567

/-- Restriction after a pullback of the auxiliary field. -/
theorem local_pull {U : Window} (hU : (points U).Nonempty) {f : ℂ → ℂ} (hf : MoT.Conf f ⊤ ⊤) (J : S10.LocalAuxiliaryField ⊤) :
    S10.localField U (S10.scalarPullback ⊤ ⊤ f J) = S10.scalarPullback ⊤ U f J := by
  obtain ⟨h, rfl⟩ := Quot.exists_rep J
  change S10.localField U (S10.scalarPullback ⊤ ⊤ f (reduceField S10.commonPeriod h)) =
    S10.scalarPullback ⊤ U f (reduceField S10.commonPeriod h)
  have hfU : MoT.Conf f U ⊤ := ⟨hf.diff.mono (subset_univ _), hf.inj.mono (subset_univ _), fun _ _ => trivial⟩
  rw [P348.pull_red (U := ⊤) ⟨(0:ℂ), trivial⟩ hf, P348.pull_red hU hfU, P923.local_reduce, P53.rest_comp hf le_top]

theorem back_conf : MoT.Conf (fun w : ℂ => w - 10) big nest :=
  ⟨by fun_prop, fun u _ v _ h => sub_left_injective h, fun w hw => by
    change dist (w - 10) 0 < 8
    have : dist w 10 < 8 := hw
    rwa [dist_zero_right, ← dist_eq_norm]⟩

def back (v : S15.LocalPair nest) : S15.LocalPair big :=
  (MoT.S03F1.comp big (fun w => w - 10) v.1, S10.scalarPullback nest big (fun w => w - 10) v.2)

theorem back_measurable : Measurable back :=
  ((MoT.S03F1.measurable_comp back_conf).comp measurable_fst).prodMk ((P519.pull_measurable back_conf).comp measurable_snd)

theorem back_zoom (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (τ : ℝ) (F : FieldPair) :
    back (S15.zoomPair nest c ρ τ F.1 F.2) = S16.localFields big (zoomFields (c - 10 * ρ) ρ τ F) := by
  have hb : (points big).Nonempty := ⟨10, Metric.mem_ball_self (by norm_num)⟩
  have hn : (points nest).Nonempty := ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hf := P519.zoom_conf nest c hρ
  have hg := P519.zoom_conf ⊤ (c - 10 * ρ) hρ
  have e : (fun w : ℂ => c + ρ * w) ∘ (fun w => w - 10) = fun w => c - 10 * ρ + ρ * w := by
    funext w; simp only [Function.comp]; ring
  refine Prod.ext ?_ ?_
  · change MoT.S03F1.comp big _ (shift (MoT.S03F1.comp nest _ F.1) _) = restrictField big (shift (MoT.S03F1.comp ⊤ _ F.1) _)
    rw [P53.comp_shift back_conf, P348.comp_comp hf back_conf, e, P02.restrictField_shift_general le_top, P53.rest_comp hg le_top,
      Complex.norm_real, Real.norm_of_nonneg hρ.le]
  · change S10.scalarPullback nest big _ (S10.scalarPullback ⊤ nest _ _) = S10.localField big (S10.scalarPullback ⊤ ⊤ _ _)
    rw [P1602.pull_comp hn hb hf back_conf, e, local_pull hb hg]

end CriticalFK.P1875
