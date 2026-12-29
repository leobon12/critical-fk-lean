import MoT.S04J1
import MoT.POIA
import MoT.S04C2BA

/-! P430, part A: Mecke's formula for an enumerated Poisson collection. A function of a point and of a list, which does not see the
enumeration of the list, is a Borel function of the point and of the point measure (`exists_borel_param`, the argument of `MoT.S04J1`
with a parameter); so `MoT.POIA.mecke` can be used for it (`mecke_raw`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace CriticalFK.P430
open MoT MoT.Sk04 MoT.S04J1

variable {X : Type} [MeasurableSpace X]

/-- One more point in front of a list. -/
def cons (x : X) (r : ℕ → Option X) : ℕ → Option X
  | 0 => some x
  | n + 1 => r n

theorem pointMeasure_cons (x : X) (r : ℕ → Option X) : pointMeasure (cons x r) = pointMeasure r + Measure.dirac x := by
  ext A hA
  rw [Measure.add_apply, S04J0.pointMeasure_apply _ hA, S04J0.pointMeasure_apply _ hA, tsum_eq_zero_add' ENNReal.summable, add_comm,
    Measure.dirac_apply' _ hA]
  rfl

theorem exists_borel_param [StandardBorelSpace X] [Inhabited X] {B : ℕ → Set X} (hB : ∀ i, MeasurableSet (B i)) (hU : ⋃ i, B i = univ)
    {T : Set (X × (ℕ → Option X))} (hT : MeasurableSet T) (hinv : ∀ p r s, SamePoints r s → ((p, r) ∈ T ↔ (p, s) ∈ T)) :
    ∃ V : Set (X × Measure X), MeasurableSet V ∧ ∀ p r, (∀ i, pointMeasure r (B i) < ⊤) → ((p, r) ∈ T ↔ (p, pointMeasure r) ∈ V) := by
  have : StandardBorelSpace (Option X) := Lib.N79_1Std.option_standard
  let _ := upgradeStandardBorel X
  let F : X × (ℕ → Option X) → X × (ℕ × alg X → ℝ≥0∞) := fun q => (q.1, obs B (pointMeasure q.2))
  have hF : Measurable F := measurable_fst.prodMk (((measurable_obs hB).comp S04J0.measurable_pointMeasure).comp measurable_snd)
  let K : Set (X × (ℕ → Option X)) := {q | ∀ i, pointMeasure q.2 (B i) < ⊤}
  have hK : MeasurableSet K := by
    have e : K = ⋂ i, {q | pointMeasure q.2 (B i) < ⊤} := by ext q; simp [K]
    rw [e]
    exact MeasurableSet.iInter fun i => measurableSet_lt
      (((Measure.measurable_coe (hB i)).comp S04J0.measurable_pointMeasure).comp measurable_snd) measurable_const
  have a1 : AnalyticSet (F '' (T ∩ K)) := (hT.inter hK).analyticSet_image hF
  have a2 : AnalyticSet (F '' (Tᶜ ∩ K)) := (hT.compl.inter hK).analyticSet_image hF
  have hd : Disjoint (F '' (T ∩ K)) (F '' (Tᶜ ∩ K)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨p, r⟩, ⟨hr, hr'⟩, rfl⟩ ⟨⟨p', s⟩, ⟨hs, hs'⟩, h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only at h1 h2
    subst h1
    exact hs ((hinv p' r s (samePoints_of_pointMeasure (obs_inj hU hr' h2.symm))).1 hr)
  obtain ⟨V, h1, h2, hV⟩ := a1.measurablySeparable a2 hd
  refine ⟨(fun q : X × Measure X => (q.1, obs B q.2)) ⁻¹' V,
    (measurable_fst.prodMk ((measurable_obs hB).comp measurable_snd)) hV, fun p r hr => ⟨fun h => h1 ⟨(p, r), ⟨h, hr⟩, rfl⟩, fun h => ?_⟩⟩
  by_contra h3
  exact Set.disjoint_left.1 h2 ⟨(p, r), ⟨h3, hr⟩, rfl⟩ h

theorem sup_rat (x : ℝ≥0∞) : (⨆ q : ℚ≥0, if ((q : ℝ≥0) : ℝ≥0∞) < x then ((q : ℝ≥0) : ℝ≥0∞) else 0) = x := by
  refine le_antisymm (iSup_le fun q => ?_) (le_of_forall_lt fun c hc => ?_)
  · split_ifs with h
    · exact h.le
    · exact zero_le
  · obtain ⟨q, hq0, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
    let q' : ℚ≥0 := ⟨q, hq0⟩
    have e : ((q' : ℝ≥0) : ℝ≥0∞) = ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) := by
      congr 1
      refine NNReal.eq ?_
      rw [Real.coe_toNNReal _ (by exact_mod_cast hq0)]
      rfl
    refine lt_of_lt_of_le h1 (le_trans ?_ (le_iSup _ q'))
    rw [e, ite_eq_left h2]

/-- A function which does not see the enumeration is a Borel function of the point measure. -/
theorem exists_fun_param [StandardBorelSpace X] [Inhabited X] {B : ℕ → Set X} (hB : ∀ i, MeasurableSet (B i)) (hU : ⋃ i, B i = univ)
    {G : X × (ℕ → Option X) → ℝ≥0∞} (hG : Measurable G) (hinv : ∀ p r s, SamePoints r s → G (p, r) = G (p, s)) :
    ∃ G' : X × Measure X → ℝ≥0∞, Measurable G' ∧ ∀ p r, (∀ i, pointMeasure r (B i) < ⊤) → G (p, r) = G' (p, pointMeasure r) := by
  have h : ∀ q : ℚ≥0, ∃ V : Set (X × Measure X), MeasurableSet V ∧ ∀ p r, (∀ i, pointMeasure r (B i) < ⊤) →
      ((p, r) ∈ {x | ((q : ℝ≥0) : ℝ≥0∞) < G x} ↔ (p, pointMeasure r) ∈ V) := fun q =>
    exists_borel_param hB hU (measurableSet_lt measurable_const hG) fun p r s hrs => by
      simp only [mem_ofPred_eq, hinv p r s hrs]
  choose V hV h using h
  refine ⟨fun x => ⨆ q : ℚ≥0, if x ∈ V q then ((q : ℝ≥0) : ℝ≥0∞) else 0,
    Measurable.iSup fun q => Measurable.ite (hV q) measurable_const measurable_const, fun p r hr => ?_⟩
  rw [← sup_rat (G (p, r))]
  refine iSup_congr fun q => ?_
  have := h q p r hr
  simp only [mem_ofPred_eq] at this
  simp only [this]

/-- **Mecke's formula for lists.** -/
theorem mecke_raw [StandardBorelSpace X] [Inhabited X] {μ : Measure X} [SigmaFinite μ] {G : X × (ℕ → Option X) → ℝ≥0∞}
    (hG : Measurable G) (hinv : ∀ p r s, SamePoints r s → G (p, r) = G (p, s)) (hins : ∀ p r, G (p, cons p r) = G (p, r)) :
    ∫⁻ r, ∑' n, (r n).elim 0 (fun p => G (p, r)) ∂poissonSeq μ = ∫⁻ p, ∫⁻ r, G (p, r) ∂poissonSeq μ ∂μ := by
  obtain ⟨G', hG', h⟩ := exists_fun_param (fun i => measurableSet_spanningSets μ i) (iUnion_spanningSets μ) hG hinv
  have hP := S04J0.isPoisson_poissonSeq μ
  have hf := S04J1.ae_finite hP
  have h1 : ∀ᵐ r ∂poissonSeq μ, ∑' n, (r n).elim 0 (fun p => G (p, r)) = ∫⁻ x, G' (x, pointMeasure r) ∂pointMeasure r := by
    filter_upwards [hf] with r hr
    rw [S04J0.lintegral_pointMeasure r (f := fun x => G' (x, pointMeasure r)) (hG'.comp (measurable_id.prodMk measurable_const))]
    simp only [h _ r hr]
  rw [lintegral_congr_ae h1]
  refine (POIA.mecke hP S04J0.measurable_pointMeasure.aemeasurable (F := fun x m => G' (x, m)) hG').trans ?_
  refine lintegral_congr fun p => lintegral_congr_ae ?_
  filter_upwards [hf] with r hr
  have hr' : ∀ i, pointMeasure (cons p r) (spanningSets μ i) < ⊤ := fun i => by
    rw [pointMeasure_cons, Measure.add_apply]
    exact ENNReal.add_lt_top.2 ⟨hr i, measure_lt_top _ _⟩
  show G' (p, pointMeasure r + Measure.dirac p) = _
  rw [← pointMeasure_cons, ← h p _ hr', hins]

end CriticalFK.P430
