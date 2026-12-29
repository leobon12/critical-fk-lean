import CriticalFK.P106Win
import CriticalFK.S05DefsRun

/-! P106: zeros of a random continuous function on a compact set; the unique preimage. -/
noncomputable section
open Set Filter Topology MeasureTheory
open IGBlueprint hiding H
open scoped ENNReal NNReal
namespace CriticalFK.P106
open CriticalFK.S05

variable {X : Type*} [MeasurableSpace X]

theorem zero_meas {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] {T : Set Y} (hT : IsCompact T)
    {η : X → Y → ℂ} (hc : ∀ x, ContinuousOn (η x) T) (hm : ∀ t ∈ T, Measurable fun x => η x t) :
    MeasurableSet {x | ∃ t ∈ T, η x t = 0} := by
  have h1 := MoT.S05M2.measurable_off_image hT hc hm
  have h : Measurable fun x => (win (η x '' T)ᶜ, (0 : ℂ)) := h1.prodMk measurable_const
  have := (h MoT.S05M2.meas_mem).compl
  convert this using 1
  ext x
  have e : points (win (η x '' T)ᶜ) = (η x '' T)ᶜ := MoT.S05M2.points_win (hT.image_of_continuousOn (hc x)).isClosed
  show _ ↔ ¬ (0 : ℂ) ∈ points (win (η x '' T)ᶜ)
  rw [e, mem_compl_iff, not_not]
  rfl

theorem equal_meas {f : X → ℝ → ℂ} {v : X → ℂ} (hc : ∀ x, ContinuousOn (f x) (Icc 0 1))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, Measurable fun x => f x t) (hv : Measurable v) {c : ℝ} (h : c ≤ 1) :
    MeasurableSet {x | ∃ a ∈ Icc 0 c, f x a = v x} := by
  have hs : Icc 0 c ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right h
  have := zero_meas (η := fun x a => f x a - v x) (isCompact_Icc (a := (0 : ℝ)) (b := c))
    (fun x => ((hc x).mono hs).sub continuousOn_const) (fun t ht => (hm t (hs ht)).sub hv)
  simpa only [sub_eq_zero] using this

/-- The first angle where the value is taken. -/
def first (f : ℝ → ℂ) (v : ℂ) : ℝ := sInf {a : ℝ | a ∈ Icc 0 1 ∧ f a = v}

theorem first_nonneg (f : ℝ → ℂ) (v : ℂ) : 0 ≤ first f v := Real.sInf_nonneg fun _ ha => ha.1.1

theorem first_meas {f : X → ℝ → ℂ} {v : X → ℂ} (hc : ∀ x, ContinuousOn (f x) (Icc 0 1))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, Measurable fun x => f x t) (hv : Measurable v) :
    Measurable fun x => first (f x) (v x) := by
  refine measurable_of_Iio fun c => ?_
  by_cases h0 : c ≤ 0
  · convert MeasurableSet.empty (α := X) using 1
    ext x
    simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
    exact h0.trans (first_nonneg _ _)
  push Not at h0
  have e : (fun x => first (f x) (v x)) ⁻¹' Iio c =
      (⋃ k : ℕ, {x | ∃ a ∈ Icc 0 (min 1 (c - 1 / ((k : ℝ) + 1))), f x a = v x}) ∪
        {x | ∃ a ∈ Icc (0 : ℝ) 1, f x a = v x}ᶜ := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_ofPred_eq, mem_compl_iff]
    by_cases hx : ∃ a ∈ Icc (0 : ℝ) 1, f x a = v x
    · simp only [hx, not_true, or_false]
      unfold first
      refine (csInf_lt_iff (s := {a : ℝ | a ∈ Icc 0 1 ∧ f x a = v x}) ⟨0, fun a ha => ha.1.1⟩ hx).trans ?_
      constructor
      · rintro ⟨a, ⟨ha, hv⟩, hac⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hac)
        exact ⟨k, a, ⟨ha.1, le_min ha.2 (by linarith)⟩, hv⟩
      · rintro ⟨k, a, ha, hv⟩
        have h1 := le_min_iff.1 ha.2
        have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact ⟨a, ⟨⟨ha.1, h1.1⟩, hv⟩, by linarith [h1.2]⟩
    · simp only [hx, not_false_iff, or_true, iff_true]
      have : {a : ℝ | a ∈ Icc 0 1 ∧ f x a = v x} = ∅ := eq_empty_of_forall_notMem fun a ha => hx ⟨a, ha⟩
      unfold first
      rw [this, Real.sInf_empty]; exact h0
  rw [e]
  exact (MeasurableSet.iUnion fun k => equal_meas hc hm hv (min_le_left _ _)).union
    (equal_meas hc hm hv le_rfl).compl

theorem circle_iff {q : ℂ} : q ∈ S04.boundaryCircle ↔ ∃ a ∈ Icc (0 : ℝ) 1, S04.circleFrom 1 a = q := by
  constructor
  · intro h
    have h1 : ‖q‖ = 1 := h
    have hpi := Real.pi_pos
    have e : Complex.exp (q.arg * Complex.I) = q := by
      have := Complex.norm_mul_exp_arg_mul_I q
      rwa [h1, Complex.ofReal_one, one_mul] at this
    by_cases h0 : 0 ≤ q.arg
    · refine ⟨q.arg / (2 * Real.pi), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one (by positivity)]; linarith [Complex.arg_le_pi q]
      · unfold S04.circleFrom
        rw [one_mul, show 2 * Real.pi * (q.arg / (2 * Real.pi)) = q.arg by field_simp]; exact e
    · push Not at h0
      refine ⟨q.arg / (2 * Real.pi) + 1, ⟨?_, ?_⟩, ?_⟩
      · have : -1 ≤ q.arg / (2 * Real.pi) := by
          rw [le_div_iff₀ (by positivity)]; linarith [Complex.neg_pi_lt_arg q]
        linarith
      · have : q.arg / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos h0 (by positivity)
        linarith
      · unfold S04.circleFrom
        rw [one_mul, show 2 * Real.pi * (q.arg / (2 * Real.pi) + 1) = q.arg + 2 * Real.pi by field_simp]
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact e
  · rintro ⟨a, -, rfl⟩
    show ‖_‖ = 1
    unfold S04.circleFrom
    rw [one_mul, Complex.norm_exp_ofReal_mul_I]

theorem circleFrom_cont : Continuous (S04.circleFrom 1) := by unfold S04.circleFrom; fun_prop

/-- Existence of exactly one preimage on the circle is a measurable condition. -/
theorem unique_meas {C : X → ℂ → ℂ} {v : X → ℂ}
    (hc : ∀ x, ContinuousOn (fun a => C x (S04.circleFrom 1 a)) (Icc 0 1))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, Measurable fun x => C x (S04.circleFrom 1 t)) (hv : Measurable v) :
    MeasurableSet {x | ∃! q, q ∈ S04.boundaryCircle ∧ C x q = v x} := by
  let T : ℕ → Set (ℝ × ℝ) := fun m => (Icc 0 1 ×ˢ Icc 0 1) ∩
    {p | 1 / ((m : ℝ) + 1) ≤ ‖S04.circleFrom 1 p.1 - S04.circleFrom 1 p.2‖}
  have hT : ∀ m, IsCompact (T m) := fun m => (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const ((circleFrom_cont.comp continuous_fst).sub
      (circleFrom_cont.comp continuous_snd)).norm)
  let η : X → ℝ × ℝ → ℂ := fun x p => ((‖C x (S04.circleFrom 1 p.1) - v x‖ +
    ‖C x (S04.circleFrom 1 p.2) - v x‖ : ℝ) : ℂ)
  have hη : ∀ x p, η x p = 0 ↔ C x (S04.circleFrom 1 p.1) = v x ∧ C x (S04.circleFrom 1 p.2) = v x := fun x p => by
    simp only [η, Complex.ofReal_eq_zero]
    rw [add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _), norm_eq_zero, norm_eq_zero, sub_eq_zero, sub_eq_zero]
  have hU : ∀ m, MeasurableSet {x | ∃ p ∈ T m, η x p = 0} := fun m => by
    refine zero_meas (hT m) (fun x => ?_) (fun p hp => ?_)
    · have h1 : ContinuousOn (fun p : ℝ × ℝ => C x (S04.circleFrom 1 p.1)) (T m) :=
        (hc x).comp continuousOn_fst fun p hp => hp.1.1
      have h2 : ContinuousOn (fun p : ℝ × ℝ => C x (S04.circleFrom 1 p.2)) (T m) :=
        (hc x).comp continuousOn_snd fun p hp => hp.1.2
      exact Complex.continuous_ofReal.comp_continuousOn
        ((h1.sub continuousOn_const).norm.add (h2.sub continuousOn_const).norm)
    · exact Complex.measurable_ofReal.comp (((hm _ hp.1.1).sub hv).norm.add ((hm _ hp.1.2).sub hv).norm)
  have e : {x | ∃! q, q ∈ S04.boundaryCircle ∧ C x q = v x} =
      {x | ∃ a ∈ Icc (0 : ℝ) 1, C x (S04.circleFrom 1 a) = v x} ∩ ⋂ m, {x | ∃ p ∈ T m, η x p = 0}ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · rintro ⟨q, ⟨hq, hq'⟩, hu⟩
      obtain ⟨a, ha, rfl⟩ := circle_iff.1 hq
      refine ⟨⟨a, ha, hq'⟩, fun m => ?_⟩
      rintro ⟨p, hp, h0⟩
      obtain ⟨h1, h2⟩ := (hη x p).1 h0
      have e1 := hu _ ⟨circle_iff.2 ⟨p.1, hp.1.1, rfl⟩, h1⟩
      have e2 := hu _ ⟨circle_iff.2 ⟨p.2, hp.1.2, rfl⟩, h2⟩
      have h3 : 1 / ((m : ℝ) + 1) ≤ ‖S04.circleFrom 1 p.1 - S04.circleFrom 1 p.2‖ := hp.2
      rw [e1, e2, sub_self, norm_zero] at h3
      exact absurd h3 (not_le.2 (by positivity))
    · rintro ⟨⟨a, ha, hv⟩, hn⟩
      refine ⟨_, ⟨circle_iff.2 ⟨a, ha, rfl⟩, hv⟩, ?_⟩
      rintro q ⟨hq, hq'⟩
      obtain ⟨b, hb, rfl⟩ := circle_iff.1 hq
      by_contra hne
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 hne))
      exact hn m ⟨(b, a), ⟨⟨hb, ha⟩, hm.le⟩, (hη x _).2 ⟨hq', hv⟩⟩
  rw [e]
  exact (equal_meas hc hm hv le_rfl).inter (MeasurableSet.iInter fun m => (hU m).compl)

end CriticalFK.P106
