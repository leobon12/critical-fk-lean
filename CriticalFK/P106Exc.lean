import CriticalFK.P106Ae
import CriticalFK.P105Excursion
import CriticalFK.P105Branch
import MoT.S06P1

/-! P106: two facts about almost every branch: the force point moves continuously, and an
excursion is known from its end. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P106
open CriticalFK.S05

theorem gap_abs (b : BranchSample) (t : ℝ≥0) : |signedGap b t| = Real.sqrt (b.1 t) := by
  unfold signedGap
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  split_ifs <;> simp

theorem gap_cont {b : BranchSample} (hb : ∀ t, 0 ≤ b.1 t) : Continuous (signedGap b) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases (hb t).eq_or_lt with h | h
  · have h0 : signedGap b t = 0 := by unfold signedGap; rw [← h]; simp
    unfold ContinuousAt
    rw [h0]
    refine squeeze_zero_norm (a := fun s => Real.sqrt (b.1 s)) (fun s => (gap_abs b s).le) ?_
    have := (Real.continuous_sqrt.comp b.1.continuous).tendsto t
    simp only [Function.comp_apply, ← h, Real.sqrt_zero] at this
    exact this
  · have hU : {s | 0 < b.1 s} ∈ 𝓝 t := (isOpen_lt continuous_const b.1.continuous).mem_nhds h
    obtain ⟨ε, hε, hC⟩ := Metric.mem_nhds_iff.1 hU
    have hoc : (Metric.ball t ε).OrdConnected := by
      have e : Metric.ball t ε = ((↑) : ℝ≥0 → ℝ) ⁻¹' Metric.ball (t : ℝ) ε := rfl
      rw [e, Real.ball_eq_Ioo]
      exact ordConnected_Ioo.preimage_mono NNReal.coe_mono
    have hsame : ∀ s ∈ Metric.ball t ε, sameExcursion b.1 s t := fun s hs u hu =>
      hC (hoc.uIcc_subset hs (Metric.mem_ball_self hε) hu)
    have he : (fun s => (if b.2 (excursionIndex b.1 t) then (1 : ℝ) else -1) * Real.sqrt (b.1 s)) =ᶠ[𝓝 t]
        signedGap b := by
      filter_upwards [Metric.ball_mem_nhds t hε] with s hs
      unfold signedGap
      rw [P105.label_congr (hsame s hs)]
    exact ((continuous_const.mul (Real.continuous_sqrt.comp b.1.continuous)).continuousAt).congr he

theorem force_cont {κ : ℝ} {b : BranchSample} (hb : ∀ t, 0 ≤ b.1 t) (hd : Continuous (branchDriver κ b)) :
    Continuous (branchForce κ b) := by
  have e : branchForce κ b = fun t => branchDriver κ b t - Real.sqrt κ * signedGap b t := by
    ext t; unfold branchDriver; ring
  rw [e]; exact hd.sub (continuous_const.mul (gap_cont hb))

/-- The two ends of the excursion with number `m`; zero if there is none. -/
def ends (m : ℕ) (g : Geometry) : ℝ≥0 × ℝ≥0 := (g.excursion m).elim (0, 0) id
def has (m : ℕ) (g : Geometry) : Prop := ∃ e, g.excursion m = some e

theorem ends_meas (m : ℕ) : Measurable (ends m) :=
  (MoT.S06P1.measurable_elim (0, 0) measurable_id).comp (measurable_excursion m)

theorem has_meas (m : ℕ) : MeasurableSet {g | has m g} := by
  have h : Measurable fun g : Geometry => (g.excursion m).elim (0 : ℝ) fun _ => 1 :=
    (MoT.S06P1.measurable_elim (0 : ℝ) (f := fun _ : ℝ≥0 × ℝ≥0 => (1 : ℝ)) measurable_const).comp (measurable_excursion m)
  have := h (measurableSet_singleton 1)
  convert this using 1
  ext g
  show has m g ↔ (g.excursion m).elim (0 : ℝ) (fun _ => 1) = 1
  unfold has
  cases g.excursion m <;> simp

theorem exc_iff {m : ℕ} {g : Geometry} {a s : ℝ≥0} :
    g.excursion m = some (a, s) ↔ has m g ∧ (ends m g).1 = a ∧ (ends m g).2 = s := by
  unfold has ends
  cases h : g.excursion m with
  | none => simp
  | some e => simp [Prod.ext_iff]

/-- An excursion is known from its end. -/
def Uq (g : Geometry) : Prop := ∀ n m, has n g → has m g → 0 < (ends n g).2 →
  (ends n g).2 = (ends m g).2 → (ends n g).1 = (ends m g).1

theorem Uq_meas : MeasurableSet {g | Uq g} := by
  have : {g | Uq g} = ⋂ n, ⋂ m, ({g | has n g}ᶜ ∪ ({g | has m g}ᶜ ∪ ({g | 0 < (ends n g).2}ᶜ ∪
      ({g | (ends n g).2 = (ends m g).2}ᶜ ∪ {g | (ends n g).1 = (ends m g).1})))) := by
    ext g
    simp only [Uq, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    refine forall₂_congr fun n m => ?_
    tauto
  rw [this]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => (has_meas n).compl.union
    ((has_meas m).compl.union ((measurableSet_lt measurable_const (ends_meas n).snd).compl.union
      ((measurableSet_eq_fun (ends_meas n).snd (ends_meas m).snd).compl.union
        (measurableSet_eq_fun (ends_meas n).fst (ends_meas m).fst))))

theorem ae_exc (h : U4_4_exploration) {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ g ∂branchLaw (kappa γ), Continuous g.force ∧ Uq g := by
  obtain ⟨hB, -, hm, hb, -⟩ := h.2.2 γ hγ
  have hP := hB.1
  have h0 : ∀ᵐ b ∂branchSampleLaw (kappa γ), ∀ t, 0 ≤ b.1 t := by
    have hc : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac true) := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
    have : SFinite fairSigns := by unfold fairSigns; infer_instance
    exact Measure.quasiMeasurePreserving_fst.ae (hB.2.1.mono fun w hw => hw.2)
  unfold branchLaw
  refine (ae_map_iff hm (p := fun g => Continuous g.force ∧ Uq g) (measurableSet_force.inter Uq_meas)).2 ?_
  filter_upwards [hb, h0] with b hb hb0
  refine ⟨force_cont hb0 (P103.driver_continuous hb.2.2.2.1), fun n m hn hk hpos he => ?_⟩
  exact P105.interval_unique b hpos ⟨n, exc_iff.2 ⟨hn, rfl, rfl⟩⟩ ⟨m, exc_iff.2 ⟨hk, rfl, he.symm⟩⟩

end CriticalFK.P106
