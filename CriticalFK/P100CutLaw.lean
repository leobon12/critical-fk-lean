import CriticalFK.P100Projection
import CriticalFK.P102Construction

/-! The compensated length changes read from the Poisson cuts have the law of the stopped
stable pair. The disks and their pinches are forgotten first. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P100
open CriticalFK.S05 CriticalFK.P102

/-- side, time, sign, size -/
abbrev Q := Bool × ℝ × Bool × ℝ
def forget (a : CutAtom) : Q := (a.2.1, a.1, a.2.2.1, a.2.2.2.1)
def tag (i : Bool) (a : ℝ × ℝ) : Q := (i, a.1, decide (0 < a.2), |a.2|)

theorem measurable_forget : Measurable forget :=
  measurable_snd.fst.prodMk (measurable_fst.prodMk
    (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.fst))

theorem measurable_sign : Measurable fun u : ℝ => decide (0 < u) :=
  measurable_to_bool (by
    have : (fun u : ℝ => decide (0 < u)) ⁻¹' {true} = Ioi 0 := by ext; simp
    rw [this]; exact measurableSet_Ioi)

theorem measurable_tag (i : Bool) : Measurable (tag i) :=
  measurable_const.prodMk (measurable_fst.prodMk
    ((measurable_sign.comp measurable_snd).prodMk measurable_snd.abs))

/-! ## The change as a function of the forgotten measure -/

def qSet (i : Bool) (t : ℝ≥0) (n : ℕ) : Set Q :=
  {a | a.2.1 ≤ t ∧ a.1 = i ∧ (1 / 2 : ℝ) ^ n < a.2.2.2}
def qSize (a : Q) : ℝ := if a.2.2.1 then a.2.2.2 else -a.2.2.2
def qTerm (i : Bool) (t : ℝ≥0) (n : ℕ) : Q → ℝ := (qSet i t n).indicator qSize

theorem measurable_qTerm (i : Bool) (t : ℝ≥0) (n : ℕ) : Measurable (qTerm i t n) := by
  refine Measurable.indicator ?_ ?_
  · refine Measurable.ite ?_ measurable_snd.snd.snd measurable_snd.snd.snd.neg
    exact measurable_snd.snd.fst (measurableSet_singleton true)
  · exact (measurableSet_le measurable_snd.fst measurable_const).inter
      ((measurable_fst (measurableSet_singleton i)).inter
        (measurableSet_lt measurable_const measurable_snd.snd.snd))

def change (γ : ℝ) (N : Measure Q) (i : Bool) (t : ℝ≥0) : ℝ :=
  limUnder atTop fun n : ℕ => (∫ a, qTerm i t n a ∂N) -
      (t : ℝ) * ((jumpCoefficient γ true - jumpCoefficient γ false) /
        (index γ - 1) * ((1 / 2 : ℝ) ^ n) ^ (1 - index γ))

theorem measurable_change (γ : ℝ) (i : Bool) (t : ℝ≥0) :
    Measurable fun N : Measure Q => change γ N i t :=
  (StronglyMeasurable.limUnder fun n =>
    ((measurable_integral_measure (measurable_qTerm i t n)).sub_const _).stronglyMeasurable).measurable

theorem cutsChange_forget (γ : ℝ) (C : CutConfiguration) (i : Bool) (t : ℝ≥0) :
    cutsChange γ C i t = change γ (C.map forget) i t := by
  rw [cutsChange_eq]
  unfold change
  congr 1
  funext n
  rw [integral_map measurable_forget.aemeasurable (measurable_qTerm i t n).aestronglyMeasurable]
  rfl

/-- The two coordinates up to time `t`. -/
def changes (γ : ℝ) (t : ℝ≥0) (N : Measure Q) (s : ℝ≥0) : Split :=
  (change γ N false (min s t), change γ N true (min s t))

theorem measurable_changes (γ : ℝ) (t : ℝ≥0) : Measurable (changes γ t) :=
  measurable_pi_iff.2 fun _ => (measurable_change γ _ _).prodMk (measurable_change γ _ _)

/-! ## The change of a pair of jump lists -/

def early (t : ℝ≥0) : Set Q := {a | a.2.1 ≤ t}
theorem measurableSet_early (t : ℝ≥0) : MeasurableSet (early t) :=
  measurableSet_le measurable_snd.fst measurable_const

def tagged (i : Bool) (j : RawJumps) : Measure Q := (pointMeasure j).map (tag i)
def joint (t : ℝ≥0) (j : RawJumps × RawJumps) : Measure Q :=
  (tagged false j.1 + tagged true j.2).restrict (early t)

theorem qTerm_tag (i k : Bool) (t : ℝ≥0) (n : ℕ) (a : ℝ × ℝ) :
    qTerm i t n (tag k a) = if k = i then (if a.1 ≤ t ∧ eps n < |a.2| then a.2 else 0) else 0 := by
  by_cases hk : k = i
  · subst hk
    by_cases h : a.1 ≤ t ∧ eps n < |a.2|
    · have hm : tag k a ∈ qSet k t n := ⟨h.1, rfl, h.2⟩
      rw [qTerm, indicator_of_mem hm]
      simp only [h, and_self, ite_true, qSize, tag, decide_eq_true_eq]
      split_ifs with h0
      · exact abs_of_pos h0
      · rw [abs_of_nonpos (not_lt.1 h0), neg_neg]
    · have hm : tag k a ∉ qSet k t n := fun hm => h ⟨hm.1, hm.2.2⟩
      rw [qTerm, indicator_of_notMem hm]
      simp [h]
  · have hm : tag k a ∉ qSet i t n := fun hm => hk hm.2.1
    rw [qTerm, indicator_of_notMem hm]
    simp [hk]

theorem integral_list {j : RawJumps} (hj : Good j) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun a : ℝ × ℝ => if a.1 ≤ t ∧ eps n < |a.2| then a.2 else 0) (pointMeasure j) ∧
    ∫ a, (if a.1 ≤ t ∧ eps n < |a.2| then a.2 else 0) ∂pointMeasure j =
      ∑' k, term j (eps n) t k := by
  set f : ℝ × ℝ → ℝ := fun a => if a.1 ≤ t ∧ eps n < |a.2| then a.2 else 0
  have mf : Measurable f := Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd.abs)) measurable_snd measurable_const
  obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
  have hi : Integrable f (pointMeasure j) := by
    refine ⟨mf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, S04J0.lintegral_pointMeasure _ mf.enorm]
    have : ∀ k, (j k).elim 0 (fun a => ‖f a‖ₑ) = ‖term j (eps n) t k‖ₑ := by
      intro k
      unfold term
      cases j k <;> simp [f]
    simp_rw [this]
    rw [tsum_eq_sum (s := (hj T n).toFinset) fun k hk => by
      rw [term_support hT fun h => hk ((hj T n).mem_toFinset.2 h), enorm_zero]]
    exact ENNReal.sum_lt_top.2 fun _ _ => enorm_lt_top
  refine ⟨hi, ?_⟩
  unfold pointMeasure at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr fun k => ?_
  unfold term
  cases j k with
  | none => simp
  | some a => simp only [Option.elim_some]; rw [integral_dirac' _ _ mf.stronglyMeasurable]

theorem joint_integral {j : RawJumps × RawJumps} (h1 : Good j.1) (h2 : Good j.2)
    {s t : ℝ≥0} (hst : s ≤ t) (i : Bool) (n : ℕ) :
    Integrable (qTerm i s n) (joint t j) ∧ ∫ a, qTerm i s n a ∂joint t j =
      if i then ∑' k, term j.2 (eps n) s k else ∑' k, term j.1 (eps n) s k := by
  have m := measurable_qTerm i s n
  have e : ∫ a, qTerm i s n a ∂joint t j = ∫ a, qTerm i s n a ∂(tagged false j.1 + tagged true j.2) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_
    exact indicator_of_notMem (fun h : a ∈ qSet i s n =>
      ha ((show a.2.1 ≤ (s : ℝ) from h.1).trans (NNReal.coe_le_coe.2 hst))) _
  have I : ∀ (k : Bool) {l : RawJumps}, Good l → Integrable (qTerm i s n) (tagged k l) ∧
      ∫ a, qTerm i s n a ∂tagged k l = if k = i then ∑' p, term l (eps n) s p else 0 := by
    intro k l hl
    unfold tagged
    rw [integrable_map_measure m.aestronglyMeasurable (measurable_tag k).aemeasurable,
      integral_map (measurable_tag k).aemeasurable m.aestronglyMeasurable]
    have e2 : (qTerm i s n ∘ tag k) = fun a : ℝ × ℝ =>
        if k = i then (if a.1 ≤ (s : ℝ) ∧ eps n < |a.2| then a.2 else 0) else 0 :=
      funext fun a => qTerm_tag i k s n a
    have e3 : ∫ a, qTerm i s n (tag k a) ∂pointMeasure l = ∫ a : ℝ × ℝ,
        (if k = i then (if a.1 ≤ (s : ℝ) ∧ eps n < |a.2| then a.2 else 0) else 0) ∂pointMeasure l :=
      integral_congr_ae (Eventually.of_forall fun a => qTerm_tag i k s n a)
    rw [e2, e3]
    by_cases hk : k = i
    · rw [ite_eq_left hk]
      simp only [ite_eq_left hk]
      exact integral_list hl s n
    · rw [ite_eq_right hk]
      simp only [ite_eq_right hk]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  refine ⟨((I false h1).1.add_measure (I true h2).1).mono_measure Measure.restrict_le_self, ?_⟩
  rw [e, integral_add_measure (I false h1).1 (I true h2).1, (I false h1).2, (I true h2).2]
  cases i <;> simp

theorem integrable_joint {j : RawJumps × RawJumps} (h1 : Good j.1) (h2 : Good j.2)
    (t : ℝ≥0) (i : Bool) (n : ℕ) : Integrable (qTerm i t n) (joint t j) :=
  (joint_integral h1 h2 le_rfl i n).1

theorem integral_joint {j : RawJumps × RawJumps} (h1 : Good j.1) (h2 : Good j.2)
    {s t : ℝ≥0} (hst : s ≤ t) (i : Bool) (n : ℕ) : ∫ a, qTerm i s n a ∂joint t j =
      if i then ∑' k, term j.2 (eps n) s k else ∑' k, term j.1 (eps n) s k :=
  (joint_integral h1 h2 hst i n).2

theorem change_joint (γ : ℝ) {j : RawJumps × RawJumps} (h1 : Good j.1) (h2 : Good j.2)
    {s t : ℝ≥0} (hst : s ≤ t) :
    change γ (joint t j) false s = stableCoordinate γ j.1 s ∧
    change γ (joint t j) true s = stableCoordinate γ j.2 s := by
  constructor
  · unfold change stableCoordinate
    simp only [integral_joint h1 h2 hst]
    rfl
  · unfold change stableCoordinate
    simp only [integral_joint h1 h2 hst]
    rfl

end CriticalFK.P100
