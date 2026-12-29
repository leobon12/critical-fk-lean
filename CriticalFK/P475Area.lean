import CriticalFK.P475Joint
import CriticalFK.P158Law

/-! P475: **disks whose area is also read in every chart** (`OA`): the area of the disk is the critical chaos of its field. For two charts
of such a disk all invariant tests agree, also those which look at the area. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (diskState DiskAut autMap)
open S07 (freshMarked)
open MoT.Anc6 (ofStrip)

/-- Regular, with the area of the field. -/
structure OA (d : S05.D) : Prop where
  ok : OK d
  ar : P158.Fine d.1

/-- The field read in the strip. -/
theorem strip_read (D : S04.DiskState) : chg 2 quantumStrip S04.compactify (unitField 2 D) = D.1 := by
  show chg 2 quantumStrip S04.compactify (chg 2 dWin (fun z => Complex.log (S04.uncayley z)) D.1) = D.1
  rw [chg_comp 2 P104.conf_strip P107.conf_compactify]
  exact (S03S2.chg_congr' 2 (g := id) (fun z hz => P107.expand_compactify hz) _).trans (chg_id 2 _)

theorem fine_move {D D' : S04.DiskState} (h : P158.Fine D) (h' : D' = diskState 2 D'.1) {θ : DiskAut}
    (e : unitField 2 D' = chg 2 dWin (autMap θ) (unitField 2 D)) :
    P158.Fine D' ∧ (D.2.1 : Measure ℂ) = (D'.2.1 : Measure ℂ).map (autMap θ) := by
  have h1 : P47.CriticalGood (unitField 2 D') := by rw [e]; exact P158.good_chart (P104.aut_onto θ) h.1
  have h2 : (S01.criticalChaos (unitField 2 D')).map (autMap θ) = S01.criticalChaos (unitField 2 D) := by
    rw [e]; exact P54.criticalChaos_chart (P104.aut_onto θ) h.1
  have hf : IsFiniteMeasure (S01.criticalChaos (unitField 2 D')) := by
    have h3 := congrArg (fun μ : Measure ℂ => μ univ) h2
    simp only [Measure.map_apply (P88.measurable_autMap θ) MeasurableSet.univ, preimage_univ] at h3
    exact ⟨by rw [h3, ← h.2]; exact measure_lt_top _ _⟩
  have h4 := P158.good_chart P158.ontoS h1
  have h5 := P54.criticalChaos_chart P158.ontoS h1
  rw [strip_read] at h4 h5
  have h6 : P158.Fine D' := by rw [h']; exact P158.fine_state h4 (by rw [h5]; exact hf)
  exact ⟨h6, by rw [h.2, h6.2]; exact h2.symm⟩

variable {θ : DiskAut} {d d' : S05.D}

theorem OA.move (h : OA d) (h' : OK d') (r : Rel θ d d') : OA d' := ⟨h', (fine_move h.ar h'.form r.1).1⟩

theorem supp_OA (h : OA d) : DiskDataSupported d.1 := by
  refine ⟨?_, h.ok.rootOK.intr.circle⟩
  rw [h.ar.2]
  refine measure_mono_null ?_ (P47.criticalChaos_local _).1
  rw [P104.ptsD]
  exact compl_subset_compl.2 Metric.ball_subset_closedBall

/-- Invariant tests of the rooted disk agree. -/
theorem OA.root (h : OA d) (h' : OA d') (r : Rel θ d d') {V : Type} {G : S05.D → V} (hG : RootInvariant 2 G) : G d = G d' := by
  refine hG _ _ (autMap θ) (supp_OA h) (supp_OA h') (P107.aut_onto θ) (P107.cont_aut θ) ?_ (fine_move h.ar h'.ok.form r.1).2 (r.bdry h.ok h'.ok)
  unfold rootSurface Srf.pull
  have e2 : bdryMark dWin d'.2 = (bdryMark dWin d.2).comap (autMap θ) ⊓ 𝓟 (points dWin) := by
    rw [← r.2]; exact P107.mark_aut θ h'.ok.root.le
  simp only
  rw [r.1, e2]

/-- Invariant tests of the disk with two marks agree. -/
theorem OA.mark {D D' : MarkedD} (h : OA D.1) (h' : OA D'.1) (r : Rel θ D.1 D'.1) (n : ‖D'.2‖ ≤ 1) (e : autMap θ D'.2 = D.2) {V : Type}
    {G : MarkedD → V} (hG : MarkInvariant 2 G) : G D = G D' := by
  refine hG _ _ (autMap θ) (supp_OA h) (supp_OA h') (P107.aut_onto θ) (P107.cont_aut θ) ?_ (fine_move h.ar h'.ok.form r.1).2 (r.bdry h.ok h'.ok)
  unfold markedSurface Srf.pull
  have e2 : (![bdryMark dWin D'.1.2, bdryMark dWin D'.2] : Fin 2 → Filter ℂ) =
      fun i => (![bdryMark dWin D.1.2, bdryMark dWin D.2] i).comap (autMap θ) ⊓ 𝓟 (points dWin) := by
    funext i; fin_cases i
    · show bdryMark dWin D'.1.2 = _; rw [← r.2]; exact P107.mark_aut θ h'.ok.root.le
    · show bdryMark dWin D'.2 = _; rw [← e]; exact P107.mark_aut θ n
  simp only
  rw [r.1, e2]

/-! ## Almost surely -/

/-- The area of a half-plane field is good and finite. -/
def ArH (k : HField) : Prop := P47.CriticalGood (chg 2 dWin S04.uncayley k) ∧ IsFiniteMeasure (S01.criticalChaos (chg 2 dWin S04.uncayley k))

theorem arH_iff (f : S04.StripField) : ArH (ofStrip 2 f) ↔ P158.Fine (diskState 2 f) := by
  have e : unitField 2 (diskState 2 f) = chg 2 dWin S04.uncayley (ofStrip 2 f) := P100.unit_read 2 _
  constructor
  · rintro ⟨h1, hf⟩
    rw [← e] at h1 hf
    have h4 := P158.good_chart P158.ontoS h1
    have h5 := P54.criticalChaos_chart P158.ontoS h1
    rw [strip_read] at h4 h5
    exact P158.fine_state h4 (by
      show IsFiniteMeasure ((S01.criticalChaos (diskState 2 f).1).map S04.compactify)
      rw [h5]; exact hf)
  · intro h
    unfold ArH
    rw [← e]
    exact ⟨h.1, by rw [← h.2]; infer_instance⟩

theorem ArH.shift {k : HField} (H : ArH k) (c : ℝ) : ArH (IGBlueprint.shift k c) := by
  have e : chg 2 dWin S04.uncayley (IGBlueprint.shift k c) = IGBlueprint.shift (chg 2 dWin S04.uncayley k) c := S08J.chg_shift P88.conf_uncayley k c
  have e2 := P47.criticalChaos_eq (P47.sequenceLimit_add H.1.1 H.1.2.2 (u := fun _ => c) continuousOn_const)
  have hF := H.2
  unfold ArH
  rw [e]
  refine ⟨P47.criticalGood_add H.1 continuousOn_const, ?_⟩
  have e3 : S01.criticalChaos (IGBlueprint.shift (chg 2 dWin S04.uncayley k) c) =
      ENNReal.ofReal (Real.exp (2 * c)) • S01.criticalChaos (chg 2 dWin S04.uncayley k) := e2.trans (withDensity_const _)
  rw [e3]
  exact ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem arH_shift {k : HField} {c : ℝ} : ArH (IGBlueprint.shift k c) ↔ ArH k := by
  refine ⟨fun H => ?_, fun H => H.shift c⟩
  have := H.shift (-c)
  rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at this

/-- One Borel set for all lengths (as `exists_okSet`). -/
theorem exists_arSet : ∃ A : Set HField, MeasurableSet A ∧ (∀ k ∈ A, ArH k) ∧ ∀ s : ℝ, 0 < s → ∀ᵐ k ∂S04.diskHalfLaw 2 s, k ∈ A := by
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hP := P88.half_prob (Or.inr rfl) 1
  have hS : IsProbabilityMeasure (S04.shapeLaw 2) := P88.shape_prob (γ := 2) (Or.inr rfl)
  have hT : Measurable fun q : HField × ℝ => IGBlueprint.shift q.1 q.2 := S04C3.meas_shift measurable_fst measurable_snd
  have h0 : ∀ᵐ k ∂S04.diskHalfLaw 2 1, ArH k :=
    MoT.S34J1.ae_map' (P88.measurable_halfSample 2 1) ((P158.sample_fine one_pos).mono fun ω h => (arH_iff _).2 h)
  obtain ⟨A, h1, h2, h3, h4⟩ := S34J1.exists_inv (ν := (volume : Measure ℝ)) hT h0 fun k g => arH_shift
  have a2 : ∀ c, ∀ k ∈ A, IGBlueprint.shift k c ∈ A := fun c => by
    refine h4 (fun k => IGBlueprint.shift k c) (fun q => q + c) (measurePreserving_add_right volume c).quasiMeasurePreserving fun k q => ?_
    show IGBlueprint.shift (IGBlueprint.shift k c) q = IGBlueprint.shift k (q + c)
    rw [S04C3.shift_shift, add_comm c]
  refine ⟨A, h1, h2, fun s hs => ?_⟩
  refine (ae_map_iff (P88.measurable_halfSample 2 s).aemeasurable h1).2 ?_
  have h5 := ae_of_ae_map (P88.measurable_halfSample 2 1).aemeasurable h3
  filter_upwards [h5, half_scale hs] with ω k1 k2
  have : IGBlueprint.shift (ofStrip 2 (S04.diskField 2 1 ω)) (Real.log s) ∈ A := a2 _ _ k1
  rw [← k2] at this
  exact this

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {μ : Measure S05.D}

omit [IsFiniteMeasure ρ] in
theorem ae_OA_bind (hρ : ∀ᵐ l ∂ρ, 0 < l) : ∀ᵐ d ∂ρ.bind (S05.K 2), OA d := by
  obtain ⟨A, mA, a1, a2⟩ := exists_arSet
  have mf : Measurable fun d : S05.D => ofStrip 2 d.1.1 := measurable_fst.comp measurable_rd
  have h := P11.ae_bind_of_measurable (P := ρ) meas_K.aemeasurable (mf mA) (hρ.mono fun l hl => (ae_K_field hl (a2 l hl)).mono fun d hd => hd.1)
  filter_upwards [h, ae_OK_bind hρ] with d hd ho
  exact ⟨ho, by rw [ho.form]; exact (arH_iff _).1 (a1 _ hd)⟩

theorem ae_OA {s : ℝ} (hs : 0 < s) : ∀ᵐ d ∂S05.K 2 s, OA d := by
  have h := ae_OA_bind (ρ := Measure.dirac s) ((ae_dirac_iff measurableSet_Ioi).2 hs)
  rwa [Measure.dirac_bind meas_K] at h

/-- All disks near the critical disks have a regular area. -/
theorem Near.oa (hρ : ∀ᵐ l ∂ρ, 0 < l) (h : Near ρ μ) : ∀ᵐ d ∂μ, OA d :=
  h.all (fun _ h => h.ok) (fun _ _ _ h h' r => h.move h' r) (ae_OA_bind hρ)

end CriticalFK.P475
