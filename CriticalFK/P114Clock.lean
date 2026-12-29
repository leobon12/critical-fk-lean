import CriticalFK.P114Disk
import CriticalFK.P106Readout

/-! P114: **the quantum clock of a disk with prescribed lengths.** `U4_4_clock` says for the strip with its translation
that the clock is monotone, continuous and constant on the excursions. Here: the same for almost every disk of the
law `J γ z`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P100 (Conv Fine2 flat seenFrom cc AllGood scaleB Scaled)
open P110 (tra)

structure ClockOK (γ : ℝ) (d : MarkedD) (g : Geometry) : Prop where
  mono : Monotone (quantumClock γ d g)
  cont : Continuous (quantumClock γ d g)
  exc : ∀ n a b, g.excursion n = some (a, b) → ∀ u ∈ Icc a b, quantumClock γ d g u = quantumClock γ d g a

variable {γ : ℝ} {B : Set IGBlueprint.HField}

/-- The clock along corresponding parents. -/
theorem ClockOK.back (h : Subcritical γ) (hB : P100.Nice γ B) {A : S04.DiskAut} {c : ℝ≥0} {d d' : MarkedD} {g g' : Geometry}
    (r : P100.Rel γ B A c d d' g g') (k : ClockOK γ d' g') : ClockOK γ d g := by
  have hc := r.scl.pos
  have e : quantumClock γ d g = fun s => quantumClock γ d' g' (c⁻¹ * s) := by
    funext s; rw [← r.clock h hB, mul_inv_cancel_left₀ hc.ne']
  refine ⟨?_, ?_, fun n a b hn u hu => ?_⟩
  · rw [e]; exact fun s t hst => k.mono (mul_le_mul_right hst _)
  · rw [e]; exact k.cont.comp (continuous_const.mul continuous_id)
  · obtain ⟨m, hm⟩ := (r.scl.exc (c⁻¹ * a) (c⁻¹ * b)).2 ⟨n, by rw [mul_inv_cancel_left₀ hc.ne', mul_inv_cancel_left₀ hc.ne']; exact hn⟩
    rw [e]
    exact k.exc m _ _ hm _ ⟨mul_le_mul_right hu.1 _, mul_le_mul_right hu.2 _⟩

theorem Same.scaled {g g₀ g' : Geometry} {c : ℝ≥0} (s : Same g g₀) (k : Scaled c g₀ g') : Scaled c g g' :=
  ⟨k.pos, fun t => by rw [s.full]; exact k.full t, fun t => by rw [s.driver]; exact k.driver t,
    fun t => by rw [s.force]; exact k.force t, fun a b => by rw [s.exc]; exact k.exc a b⟩

theorem clock_ok (h0 : U4_4_exploration) (h1 : U4_4_strip) (h2 : U4_4_clock) (h : Subcritical γ) :
    ∀ᵐ z ∂volume.restrict positiveSplits, ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), ClockOK γ p.1 p.2 := by
  obtain ⟨B, hB⟩ := P100.exists_nice h
  have hp : IsProbabilityMeasure (branchLaw (kappa γ)) := (h0.2.2 γ h).2.1
  have a1 := (h2 γ h).2.1 (sigmaD γ) (by simp)
  have a2 := P100.good_joint h0 h1 (P106.TailReadout_of h0) h hB
  have a3 : ∀ᵐ p ∂(sigmaD γ).prod (branchLaw (kappa γ)), Fine2 p.2 := Measure.quasiMeasurePreserving_snd.ae (P100.ae_fine2 h0 h)
  have hR : ∀ᵐ p ∂(sigmaD γ).prod (branchLaw (kappa γ)), (fun (k : S04.StripField) g => ClockOK γ (fieldParent k) g ∧
      AllGood γ B (fieldParent k) g ∧ Fine2 g) (liftField p.1) p.2 := by
    filter_upwards [a1, a2, a3] with p b1 b2 b3 using ⟨⟨b1.1, b1.2.1, b1.2.2⟩, b2, b3⟩
  filter_upwards [strip_to_disk h0 h1 h (R := fun k g => ClockOK γ (fieldParent k) g ∧ AllGood γ B (fieldParent k) g ∧ Fine2 g) hR] with z hz
  filter_upwards [hz, Measure.quasiMeasurePreserving_snd.ae (P100.ae_fine2 h0 h)] with p hp hf
  obtain ⟨v, b, c1, c2, c3, c4, c5, c6⟩ := hp
  obtain ⟨A, k⟩ := P100.cov_flat γ c1 v
  exact c4.back h hB (P100.Rel.mk' hB k (c3.scaled (P100.geo_scale (P100.cc_pos v) c2)) hf c6 c5)

end CriticalFK.P114
