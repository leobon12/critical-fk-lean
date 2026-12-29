import CriticalFK.P61Basic
import CriticalFK.P51Gaussian
import MoT.S03S2C

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61
open S01 S31 MoT MoT.S03S2

lemma independent_disk_parts {z : ℂ} {r : ℝ} {m : ℕ}
    (c : Fin m → ℂ) (s : Fin m → ℝ)
    (hs : ∀ i, 0 < s i ∧ Metric.closedBall (c i) (s i) ⊆ Metric.ball z r)
    (hd : Pairwise fun i j => Disjoint (Metric.ball (c i) (s i)) (Metric.ball (c j) (s j))) :
    ∃ (g : ∀ i, Fld (diskWindow z r) → Fld (diskWindow (c i) (s i)))
      (w : Fin m → Fld (diskWindow z r) → ℂ → ℝ),
      (∀ i, Measurable (g i) ∧ (diskLaw z r).map (g i) = diskLaw (c i) (s i)) ∧
      iIndepFun g (diskLaw z r) ∧
      (∀ i h, ContinuousOn (w i h) (Metric.ball (c i) (s i))) ∧
      ∀ᵐ h ∂diskLaw z r, ∀ i,
        restrictField (diskWindow (c i) (s i)) h =
          g i h + regular (diskWindow (c i) (s i)) (w i h) := by
  let W : Fin m → Window := fun i => diskWindow (c i) (s i)
  let V : Window := ⨆ i, W i
  have hWU i : W i ≤ diskWindow z r := Metric.ball_subset_closedBall.trans (hs i).2
  have hVU : V ≤ diskWindow z r := iSup_le hWU
  have hWV i : W i ≤ V := le_iSup W i
  letI := diskLaw_probability z r
  have hG : GFF (diskLaw z r) (id : Fld (diskWindow z r) → _) (fun _ => 0) :=
    Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball)
      locallyIntegrableOn_zero
  obtain ⟨Z, w, hZ, hw, hsplit⟩ := markov_core (D := diskWindow z r) Metric.isBounded_ball hVU hG
  have hZlaw : (diskLaw z r).map Z = gffLaw V (fun _ => 0) :=
    Lib.N25_2.map_eq_gffLaw_zero
      (LQGMetric.zbAdmissible_of_isBounded (Metric.isBounded_ball.subset hVU)) (gff_iff_zb.mp hZ).2
  let g : ∀ i, Fld (diskWindow z r) → Fld (W i) :=
    fun i h => restrictField (W i) (Z h)
  have hgm i : Measurable (g i) :=
    (Lib.N25_2.measurable_restrictField (hWV i)).comp hZ.2.1
  have hjoint : (diskLaw z r).map (fun h i => g i h) =
      Measure.pi (fun i => diskLaw (c i) (s i)) := by
    have H := P51.disjoint_gff_restrictions W W
      (Metric.isBounded_ball.subset hVU) hd (fun _ => le_rfl)
    have he i : (fun T : Fld (W i) => InteractingSLE.GFF.restrictDist (W i) T) = id := by
      funext T
      rw [← Lib.N25_2.restrictField_eq le_rfl, Lib.N21_2.restrictField_self]
      rfl
    simp_rw [he, Measure.map_id] at H
    rw [← hZlaw, Measure.map_map
      (measurable_pi_iff.mpr fun i => InteractingSLE.GFF.measurable_restrictDist (W i))
      hZ.2.1] at H
    convert H using 1
    · congr 1
      funext h i
      exact Lib.N25_2.restrictField_eq (hWV i) (Z h)
    · rfl
  letI : ∀ i, IsProbabilityMeasure (diskLaw (c i) (s i)) := fun i => diskLaw_probability _ _
  have hgl i : (diskLaw z r).map (g i) = diskLaw (c i) (s i) := by
    have H := congrArg (fun μ => μ.map (Function.eval i)) hjoint
    rw [Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hgm),
      (measurePreserving_eval (fun i => diskLaw (c i) (s i)) i).map_eq] at H
    exact H
  refine ⟨g, fun _ => w, fun i => ⟨hgm i, hgl i⟩, ?_,
    fun i h => (hw h).mono (hWV i), ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hgm i).aemeasurable)]
    simpa only [hgl] using hjoint
  · filter_upwards [hsplit] with h hh i
    have H := congrArg (restrictField (W i)) hh
    rw [rest_rest (hWV i) hVU, rest_add (hWV i), rest_reg (hWV i) (loc_cont (hw h))] at H
    exact H

end CriticalFK.P61
