import CriticalFK.P475Area
import CriticalFK.P475Sim

/-! P475: **one invariant test for all lengths** which vanishes for almost every critical disk of each length and detects the regular disks (`OA`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (diskState DiskAut autMap automorphismLaw)
open P88 (moved autM autI)
open MoT.Anc6 (ofStrip toStrip)

theorem unit_moved' (g : DiskAut) (k : HField) :
    chg 2 dWin S04.uncayley (moved 2 g k) = chg 2 dWin (autMap g) (chg 2 dWin S04.uncayley k) := by
  have r := (act_rel (k, 1) g (by simp)).1
  rw [unit_mk, unit_mk] at r
  exact r

theorem ArH.moved {k : HField} (H : ArH k) (g : DiskAut) : ArH (moved 2 g k) := by
  unfold ArH
  rw [unit_moved']
  refine ⟨P158.good_chart (P104.aut_onto g) H.1, ⟨?_⟩⟩
  have h1 := congrArg (fun μ : Measure ℂ => μ univ) (P54.criticalChaos_chart (P104.aut_onto g) H.1)
  simp only [Measure.map_apply (P88.measurable_autMap g) MeasurableSet.univ, preimage_univ] at h1
  rw [h1]
  have := H.2
  exact measure_lt_top _ _

theorem arH_moved {k : HField} {g : DiskAut} : ArH (P88.moved 2 g k) ↔ ArH k :=
  ⟨fun H => by have := H.moved (autI g); rwa [P104.moved_one] at this, fun H => H.moved g⟩

/-- **An invariant Borel set of good fields**, of full measure for every length. -/
theorem exists_goodSet : ∃ A : Set HField, MeasurableSet A ∧ (∀ k ∈ A, OKf k ∧ ArH k) ∧ (∀ g : DiskAut, ∀ k ∈ A, moved 2 g k ∈ A) ∧
    ∀ s : ℝ, 0 < s → ∀ᵐ k ∂S04.diskHalfLaw 2 s, k ∈ A := by
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hP := P88.half_prob (Or.inr rfl) 1
  have hQ : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  have hT : Measurable fun q : HField × (DiskAut × ℝ) => IGBlueprint.shift (moved 2 q.2.1 q.1) q.2.2 :=
    S04C3.meas_shift (Measurable.comp (g := fun p : DiskAut × HField => moved 2 p.1 p.2) (f := fun q : HField × (DiskAut × ℝ) => (q.2.1, q.1))
      (P88.measurable_moved 2) (measurable_snd.fst.prodMk measurable_fst)) measurable_snd.snd
  have i2 : NeZero (automorphismLaw.prod (volume : Measure ℝ)) := ⟨fun h0 => by
    have h1 := congrArg (fun μ : Measure (DiskAut × ℝ) => μ univ) h0
    simp only [← univ_prod_univ, Measure.prod_prod, measure_univ, Real.volume_univ, Measure.coe_zero, Pi.zero_apply, one_mul] at h1
    exact ENNReal.top_ne_zero h1⟩
  obtain ⟨A0, -, a1, a2⟩ := exists_arSet
  have h0 : ∀ᵐ k ∂S04.diskHalfLaw 2 1, OKf k ∧ ArH k := by
    filter_upwards [surf_half one_pos, a2 1 one_pos] with k b c using ⟨b, a1 k c⟩
  obtain ⟨A, h1, h2, h3, h4⟩ := S34J1.exists_inv (ν := automorphismLaw.prod (volume : Measure ℝ)) hT h0 fun k g => by
    show OKf (IGBlueprint.shift (moved 2 g.1 k) g.2) ∧ ArH (IGBlueprint.shift (moved 2 g.1 k) g.2) ↔ _
    rw [okf_shift, okf_moved, arH_shift, arH_moved]
  have b1 : ∀ g : DiskAut, ∀ k ∈ A, moved 2 g k ∈ A := fun g => by
    refine h4 (moved 2 g) (fun q => (autM g q.1, q.2)) ?_ fun k q => ?_
    · exact S34J1.quasi_prod (P88.qmp_left g) (Measure.QuasiMeasurePreserving.id volume)
    · show IGBlueprint.shift (moved 2 q.1 (moved 2 g k)) q.2 = IGBlueprint.shift (moved 2 (autM g q.1) k) q.2
      rw [P88.moved_moved]
  have b2 : ∀ c, ∀ k ∈ A, IGBlueprint.shift k c ∈ A := fun c => by
    refine h4 (fun k => IGBlueprint.shift k c) (fun q => (q.1, q.2 + c)) ?_ fun k q => ?_
    · exact S34J1.quasi_prod (Measure.QuasiMeasurePreserving.id automorphismLaw) (measurePreserving_add_right volume c).quasiMeasurePreserving
    · show IGBlueprint.shift (moved 2 q.1 (IGBlueprint.shift k c)) q.2 = IGBlueprint.shift (moved 2 q.1 k) (q.2 + c)
      rw [moved_shift, S04C3.shift_shift, add_comm c]
  refine ⟨A, h1, h2, b1, fun s hs => ?_⟩
  refine (ae_map_iff (P88.measurable_halfSample 2 s).aemeasurable h1).2 ?_
  have h5 := ae_of_ae_map (P88.measurable_halfSample 2 1).aemeasurable h3
  filter_upwards [h5, half_scale hs] with ω k1 k2
  have : IGBlueprint.shift (ofStrip 2 (S04.diskField 2 1 ω)) (Real.log s) ∈ A := b2 _ _ k1
  rw [← k2] at this
  exact this

/-- **The test.** -/
theorem exists_tstOA : ∃ T : S05.D → ℝ≥0∞, Tst T ∧ (∀ l : ℝ, 0 < l → ∀ᵐ d ∂S05.K 2 l, T d = 0) ∧
    ∀ d, d.1 = diskState 2 d.1.1 → T d = 0 → OA d := by
  obtain ⟨A, mA, a1, a2, a3⟩ := exists_goodSet
  let f : HField × ℂ → ℝ≥0∞ := fun x => if x.1 ∈ A then 0 else 1
  have inv : ∀ (g : DiskAut) (k : HField), moved 2 g k ∈ A ↔ k ∈ A := fun g k =>
    ⟨fun h => by have := a2 (autI g) _ h; rwa [P104.moved_one] at this, a2 g k⟩
  have T := tst_of (f := f) (Measurable.ite (measurable_fst mA) measurable_const measurable_const)
    (fun x θ => by
      show (if moved 2 θ x.1 ∈ A then (0 : ℝ≥0∞) else 1) = if x.1 ∈ A then 0 else 1
      simp only [inv]) (fun x => by show (if x.1 ∈ A then (0 : ℝ≥0∞) else 1) ≤ 1; split_ifs <;> simp) (c := 1) le_rfl
  refine ⟨_, T, fun l hl => ?_, fun d hd h => ?_⟩
  · filter_upwards [ae_K_field hl (a3 l hl)] with d hd
    rw [ite_eq_left hd.2.2]
    exact ite_eq_left hd.1
  · by_cases hn : ‖d.2‖ = 1
    · rw [ite_eq_left hn] at h
      have hA : ofStrip 2 d.1.1 ∈ A := by
        by_contra hA
        have : f (rd d) = 1 := ite_eq_right hA
        rw [this] at h; exact one_ne_zero h
      exact ⟨⟨(a1 _ hA).1, hd, hn⟩, by rw [hd]; exact (arH_iff _).1 (a1 _ hA).2⟩
    · rw [ite_eq_right hn] at h; exact absurd h one_ne_zero

end CriticalFK.P475
