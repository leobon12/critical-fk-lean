import CriticalFK.K13Law
import CriticalFK.P149BoundaryLaw
import CriticalFK.P157Field
import CriticalFK.P230Field
import CriticalFK.P228Circle

/-! P1853. **The rim of every caller which a tree can visit is a good circle measure** (no atoms, full support, positive finite mass), almost surely. This is
the clause `charts` of `K13.IsExploration`. The perimeter 0 is not excluded by its text; there the reference disk is the bare shape, whose rim is good too. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1853
open K13

/-- A good rim. -/
def GoodRim (ν : Measure ℂ) : Prop := ∃ l, 0 < l ∧ S04.CircleLength ν l

theorem goodRim_iff (ν : FiniteMeasure ℂ) : GoodRim (ν : Measure ℂ) ↔ P228.CircleGood (ν : Measure ℂ) ∧ 0 < (ν : Measure ℂ) univ := by
  constructor
  · rintro ⟨l,hl,h⟩
    exact ⟨P228.circleGood_of_length h,by rw [h.2.1]; exact ENNReal.ofReal_pos.2 hl⟩
  · rintro ⟨h,h0⟩
    exact ⟨_,ENNReal.toReal_pos h0.ne' (measure_ne_top _ _),h.length⟩

theorem goodRim_measurable : MeasurableSet {ν : FiniteMeasure ℂ | GoodRim (ν : Measure ℂ)} := by
  simp only [goodRim_iff]
  exact P228.measurableSet_circleGood.inter
    (measurableSet_lt measurable_const ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe))

theorem goodRim_smul {ν : FiniteMeasure ℂ} (h : GoodRim (ν : Measure ℂ)) {c : ℝ≥0} (hc : 0 < c) : GoodRim ((c • ν : FiniteMeasure ℂ) : Measure ℂ) := by
  obtain ⟨l,hl,h1,h2,h3,h4⟩ := h
  have e : ((c • ν : FiniteMeasure ℂ) : Measure ℂ) = c • (ν : Measure ℂ) := rfl
  have hc' : (0 : ℝ≥0∞) < c := ENNReal.coe_pos.2 hc
  refine ⟨c * l,mul_pos (NNReal.coe_pos.2 hc) hl,?_,?_,fun z => ?_,fun O hO hn => ?_⟩
  · rw [e, Measure.smul_apply, h1, smul_zero]
  · rw [e, Measure.smul_apply, h2, ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]; rfl
  · rw [e, Measure.smul_apply, h3, smul_zero]
  · rw [e, Measure.smul_apply]
    exact ENNReal.mul_pos hc'.ne' (h4 O hO hn).ne'

theorem field_zero (ω : S04.StripNoise) : ∃ c, S04.diskField 2 0 ω = shift (S04.diskField 2 1 ω) c := by
  refine ⟨-S04.perimeterShift 2 (1 / S04.boundaryScale 2) (S04.shapePerimeter 2 ω),?_⟩
  have h0 : S04.perimeterShift 2 (0 / S04.boundaryScale 2) (S04.shapePerimeter 2 ω) = 0 := by
    unfold S04.perimeterShift; rw [zero_div, zero_div, Real.log_zero, mul_zero]
  unfold S04.diskField
  rw [P130.shift_shift, h0, add_neg_cancel]

theorem state_measurable (t : ℝ) : Measurable fun ω => S04.diskState 2 (S04.diskField 2 t ω) := by
  have h : Measurable (fun ω : S04.StripNoise => ((t,ω) : ℝ × S04.StripNoise)) := measurable_prodMk_left
  have h2 := P157.measurable_state2.comp h
  simp only [Function.comp_def] at h2
  exact h2

theorem reference_zero : ∀ᵐ d ∂S04.diskLaw 2 0, GoodRim (d.2.2 : Measure ℂ) := by
  have mG : MeasurableSet {d : S04.DiskState | GoodRim (d.2.2 : Measure ℂ)} := measurable_snd.snd goodRim_measurable
  have h0 := P149.critical_boundary_good one_pos
  unfold S04.diskLaw at h0 ⊢
  have h1 := ae_of_ae_map (state_measurable 1).aemeasurable h0
  refine (ae_map_iff (state_measurable 0).aemeasurable mG).2 (h1.mono fun ω h => ?_)
  obtain ⟨c,hc⟩ := field_zero ω
  rw [hc, P230.diskState_shift]
  exact goodRim_smul ⟨1,one_pos,h⟩ (P230.fac_pos _)

/-- The rim of the reference disk, also at perimeter 0. -/
theorem reference_rim {s : ℝ} (hs : 0 ≤ s) : ∀ᵐ d ∂S04.criticalDisk s, GoodRim (d.2.2 : Measure ℂ) := by
  rcases hs.lt_or_eq with hs | rfl
  · exact (P149.critical_boundary_good hs).mono fun d hd => ⟨s,hs,hd⟩
  · exact reference_zero

theorem bind_ae {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {κ : A → Measure B} (hκ : AEMeasurable κ μ) {p : B → Prop}
    (hp : MeasurableSet {x | p x}) (h : ∀ a, ∀ᵐ x ∂κ a, p x) : ∀ᵐ x ∂μ.bind κ, p x := by
  refine ae_iff.2 ?_
  have h1 : MeasurableSet {x | ¬p x} := hp.compl
  rw [Measure.bind_apply h1 hκ]
  exact (lintegral_congr fun a => ae_iff.1 (h a)).trans lintegral_zero

/-- **All rims are good.** -/
theorem rims_good {P : Measure S11.ComparisonBase} {n : ℕ} (h : BirthMarginal P n) :
    ∀ᵐ b ∂P, S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1 → GoodRim ((b.quantum 0 n).disk.2.2 : Measure ℂ) := by
  obtain ⟨h1,-,h3,-⟩ := h
  refine ae_imp_of_ae_restrict (s := {b | S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1}) ?_
  have hq := P227.measurable_quantum 0 n
  have hp := h1.prodMk (P231.measurable_disk.comp hq).aemeasurable
  have mG : MeasurableSet {x : S11.CallerMetadata × S04.DiskState | 0 ≤ x.1.1 → GoodRim (x.2.2.2 : Measure ℂ)} :=
    (measurableSet_le measurable_const measurable_fst.fst).imp (measurable_snd.snd.snd goodRim_measurable)
  have hr : ∀ᵐ x ∂((P.restrict {b | S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1}).map
      fun b => S11.callerMetadata depth b 0 n).bind (fun m => (S04.criticalDisk m.1).map fun d => (m,d)),
      0 ≤ x.1.1 → GoodRim (x.2.2.2 : Measure ℂ) := by
    refine bind_ae P223.measurable_mixture.aemeasurable mG fun m => ?_
    refine (ae_map_iff measurable_prodMk_left.aemeasurable mG).2 ?_
    by_cases hm : 0 ≤ m.1
    · exact (reference_rim hm).mono fun d hd _ => hd
    · exact ae_of_all _ fun d h => absurd h hm
  refine (ae_of_ae_map hp (h3.ae_le hr)).mono fun b hb => hb ENNReal.toReal_nonneg

theorem exploration_rims {Λ : Measure Input} {q : Kernel Input Data} [SFinite Λ] (h : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → GoodRim (rim r.2.1 n) := by
  have := h.markov
  refine ae_all_iff.2 fun n => ?_
  have h2 : (Λ ⊗ₘ q).map Prod.snd = Λ.bind q := Measure.snd_compProd Λ q
  have h1 := h.charts n
  rw [← h2, Measure.map_map alone_measurable measurable_snd] at h1
  exact ae_of_ae_map (alone_measurable.comp measurable_snd).aemeasurable (rims_good h1)

end CriticalFK.P1853
#print axioms CriticalFK.P1853.exploration_rims
