import CriticalFK.P512Dilation
import CriticalFK.P397Tangent
import CriticalFK.I01StatementsMainTangents

/-! Core infima on the same joint array, with all shifts and base labels. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Classical

namespace CriticalFK.P512

def coreInf (w : S20.TangentRecord) : ℝ≥0∞ := ⨅ j, w.oscillation j

lemma continuous_oscillation (j : ℕ) :
    Continuous (fun w : S20.TangentRecord => w.oscillation j) := by
  have h : Continuous (fun w : S20.TangentRecord => (w.windows, w.offsets, w.oscillation)) :=
    continuous_induced_dom
  exact (continuous_apply j).comp h.snd.snd

lemma measurable_coreInf : Measurable coreInf :=
  Measurable.iInf fun j => (continuous_oscillation j).measurable

lemma coreInf_dilation {R : ℕ} (hR : 1 ≤ R) {w : ℤ → S20.TangentRecord}
    (hw : S20.DilationCoherent R w) (h : ℤ)
    (hmono : Antitone (w h).oscillation) :
    coreInf (w (h + 1)) = (R : ℝ≥0∞) * coreInf (w h) := by
  have he : (⨅ j, (w h).oscillation (R * (j + 1) - 1)) = coreInf (w h) := by
    apply le_antisymm
    · refine le_iInf fun j => ?_
      refine (iInf_le _ j).trans (hmono ?_)
      have hh := Nat.mul_le_mul_right (j + 1) hR
      omega
    · exact le_iInf fun j => iInf_le _ _
  simp only [coreInf, hw.1]
  rw [← ENNReal.mul_iInf_of_ne (by exact_mod_cast (Nat.ne_of_gt hR))
    (ENNReal.natCast_ne_top R)]
  exact congrArg (fun x : ℝ≥0∞ => (R : ℝ≥0∞) * x) he

/-- Stationarity and deterministic dilation force the limiting core infimum
to be zero or infinity, simultaneously at every shift and base. -/
lemma coreInf_zero_or_top {d R : ℕ}
    (μ : Measure (I01.MainTangentArray d)) [IsFiniteMeasure μ]
    (hR : 2 ≤ R)
    (hshift : μ.map (fun w h => w (h + 1)) = μ)
    (hcoherent : ∀ᵐ w ∂μ, ∀ a, S20.DilationCoherent R (fun h => w h a))
    (hmono : ∀ᵐ w ∂μ, ∀ h a, Antitone (w h a).oscillation) :
    ∀ᵐ w ∂μ, ∀ h a, coreInf (w h a) = 0 ∨ coreInf (w h a) = ∞ := by
  apply ae_all_iff.mpr
  intro h
  apply ae_all_iff.mpr
  intro a
  have hm : Measurable (fun w : I01.MainTangentArray d => coreInf (w h a)) :=
    measurable_coreInf.comp ((measurable_pi_apply a).comp (measurable_pi_apply h))
  have hs : Measurable (fun w : I01.MainTangentArray d => fun k => w (k + 1)) :=
    Measurable.of_eval fun k => measurable_pi_apply (k + 1)
  have hi : IdentDistrib (fun w : I01.MainTangentArray d => coreInf (w (h + 1) a))
      (fun w => coreInf (w h a)) μ μ := by
    refine ⟨(hm.comp hs).aemeasurable, hm.aemeasurable, ?_⟩
    change μ.map ((fun w => coreInf (w h a)) ∘ (fun w k => w (k + 1))) = _
    rw [← Measure.map_map hm hs, hshift]
  have he : (fun w : I01.MainTangentArray d => coreInf (w (h + 1) a)) =ᵐ[μ]
      (fun w => (R : ℝ≥0∞) * coreInf (w h a)) := by
    filter_upwards [hcoherent, hmono] with w hw hm
    exact coreInf_dilation (by omega) (hw a) h (hm h a)
  exact ae_zero_or_top_of_dilation (by exact_mod_cast (show 1 < R by omega))
    (hi.symm.trans (IdentDistrib.of_ae_eq hi.aemeasurable_fst he))

/-- Once finite oscillation propagates across annuli, the zero-or-infinity
infimum gives precisely the two alternatives in the skeleton. -/
lemma core_alternative_of_inf (w : S20.TangentRecord)
    (hmono : Antitone w.oscillation)
    (hprop : (∃ j, w.oscillation j < ∞) → ∀ j, w.oscillation j < ∞)
    (hlim : coreInf w = 0 ∨ coreInf w = ∞) :
    S20.SingularCore w ∨ S20.FiniteCore w := by
  rcases hlim with hz | ht
  · right
    have hex : ∃ j, w.oscillation j < ∞ := by
      by_contra h
      have he : ∀ j, w.oscillation j = ∞ := by
        simpa only [not_exists, not_lt, top_le_iff] using h
      have htop : coreInf w = ∞ := by simp [coreInf, he]
      exact ENNReal.zero_ne_top (hz.symm.trans htop)
    refine ⟨hprop hex, ?_⟩
    have h := tendsto_atTop_iInf hmono
    rwa [show (⨅ j, w.oscillation j) = 0 from hz] at h
  · left
    intro j
    exact top_le_iff.mp (ht ▸ iInf_le w.oscillation j)

end CriticalFK.P512
