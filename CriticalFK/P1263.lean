import CriticalFK.P1263Product
import CriticalFK.P1263Windows
import CriticalFK.P511Plan
import CriticalFK.P161
import CriticalFK.P73Proofs

/-! P1263: exponential concentration of the fraction of noncompact annular windows. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1263
open P511 S20

/-- The two coordinates of one raw move. -/
def moveVec (x : S08.RawMove) (a : Fin 2) : ℤ :=
  if (if a = (0 : Fin 2) then x.1 = .left else x.1 = .right) then x.2 else 0

lemma raw_probability : IsProbabilityMeasure (S08.rawMoveLaw S03.cStar S03.f S03.gTilde) := by
  constructor
  rw [S08.rawMoveLaw, Measure.sum_apply _ MeasurableSet.univ]
  simpa using (P161.E5_1_of P73.E3_3_of).2.2.1

lemma prefixReference_eq (p : ℕ) :
    IsProbabilityMeasure ((S08.rawMoveLaw S03.cStar S03.f S03.gTilde).map moveVec) ∧
    prefixReference p = Measure.pi fun _ : Fin (F14.segmentBudget p) =>
      (S08.rawMoveLaw S03.cStar S03.f S03.gTilde).map moveVec := by
  have := raw_probability
  have hm : Measurable moveVec := measurable_of_countable _
  have hp : IsProbabilityMeasure
      ((S08.rawMoveLaw S03.cStar S03.f S03.gTilde).map moveVec) := by infer_instance
  exact ⟨hp, Measure.pi_map_pi fun _ => hm.aemeasurable⟩

lemma candidates_nonempty {c : ScaleParameters} {E : Experiment} (hE : RawAdmissible c E)
    (n : ℕ) : (E.candidates n).Nonempty := by
  obtain ⟨C, -, hC⟩ := hE.2.2.1
  have hpos := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le (hE.2.2.2.1 n)
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hpos.ne'
  have h1 : (0 : ℝ) < ((E.bad n x).card : ℝ) := (Real.exp_pos _).trans hx
  exact (Finset.card_pos.1 (by exact_mod_cast h1)).mono ((hC n).1 x)

lemma tuple_mem (s : Finset ℤ) (d : ℕ) : ∀ᵐ t ∂tupleUniform s d, ∀ i, t i ∈ s := by
  rw [P395.tupleUniform_eq, ae_withDensity_iff (measurable_of_countable _)]
  refine Eventually.of_forall fun t ht => ?_
  by_contra hc
  exact ht (by simp only [P395.tupleDensity, ite_eq_right hc])

/-- The bound for one fixed base point. -/
lemma fixed_base (c : ScaleParameters) (E : Experiment) (n : ℕ) (h : ℤ) (j : ℕ) (b : Bool)
    (U : ℝ≥0) (K : Set S08.VectorPath) (t : ℤ) {m : ℕ} (hm : 0 < m) {δ : ℝ≥0∞} (hδ : δ ≤ 1)
    (ε : ℝ)
    (hd : ∀ l ∈ logLevels c (E.parameters n), ∀ l' ∈ logLevels c (E.parameters n),
      l + m ≤ l' → ∀ (p : ℕ) (t : ℤ) (b : Bool), Disjoint
        (indices p t (tangentTime (E.parameters n)
          (Real.log c.shellRatio * ((l + h : ℤ) : ℝ))) j b U)
        (indices p t (tangentTime (E.parameters n)
          (Real.log c.shellRatio * ((l' + h : ℤ) : ℝ))) j b U))
    (hK : ∀ l ∈ logLevels c (E.parameters n), prefixReference (E.parameters n).p
      {v | prefixWindow c E n t (l + h) j b U v ∉ K} ≤ δ) :
    prefixReference (E.parameters n).p
      {v | ε * (logLevels c (E.parameters n)).card ≤
        (((logLevels c (E.parameters n)).filter fun l =>
          prefixWindow c E n t (l + h) j b U v ∉ K).card : ℝ)} ≤
      2 ^ (logLevels c (E.parameters n)).card *
        δ ^ ⌈ε * (logLevels c (E.parameters n)).card / m⌉₊ := by
  refine le_trans (le_of_eq ?_) (count_le (prefixReference (E.parameters n).p) (logLevels c (E.parameters n))
    (fun l => {v | prefixWindow c E n t (l + h) j b U v ∉ K}) hm hδ ε fun S hS hres => ?_)
  · congr!
  obtain ⟨hp, he⟩ := prefixReference_eq (E.parameters n).p
  simp only [he] at hK ⊢
  refine (pi_biInter_le _ S _ (fun l => indices (E.parameters n).p t
    (tangentTime (E.parameters n) (Real.log c.shellRatio * ((l + h : ℤ) : ℝ))) j b U)
    (fun l _ v w hvw => ?_) (fun l hl l' hl' hne => ?_) fun l hl => hK l (hS hl)).2
  · simp only [mem_ofPred_eq, prefixWindow_congr c E n t (l + h) j b U hvw]
  · obtain ⟨k, hk⟩ := Int.ModEq.dvd (hres l hl l' hl')
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    rcases lt_trichotomy k 0 with h0 | h0 | h0
    · exact (hd l' (hS hl') l (hS hl) (by nlinarith) _ t b).symm
    · subst h0; exact absurd (by linarith) hne
    · exact hd l (hS hl) l' (hS hl') (by nlinarith) _ t b

theorem Gap3_of : CriticalFK.P511.Gap3 := by
  intro c E hE hT h a j b U L ε hL hε
  obtain ⟨m, hm, hd⟩ := exists_stride hE.1 h j U
  have hR : (1 : ℝ) < c.shellRatio := by
    exact_mod_cast (show 1 < c.shellRatio from
      lt_of_lt_of_le (by decide) hE.1.1.2.2.2.2.2.2.2)
  set q := (c.bMinus - c.aPlus) / Real.log c.shellRatio
  have hq : 0 < q := div_pos (sub_pos.mpr hE.1.1.2.2.1) (Real.log_pos hR)
  obtain ⟨A, hA, hnum⟩ := numeric hm (half_pos hq) hL hε
  obtain ⟨K, hK, hKn⟩ := hT h j b U (Real.exp (-A)) (Real.exp_pos _)
  refine ⟨K, hK, ?_⟩
  have hN : Tendsto (fun n => ((E.parameters n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hE.1.2.2.2.1
  filter_upwards [hd, hKn, (hN.const_mul_atTop (half_pos hq)).eventually_ge_atTop (1 + q / 2)]
    with n hd hKn hNn
  have := P395.tupleUniform_prob (candidates_nonempty hE n) c.moment
  have : IsProbabilityMeasure (prefixReference (E.parameters n).p) := by
    obtain ⟨hp, he⟩ := prefixReference_eq (E.parameters n).p
    rw [he]; infer_instance
  have hcard : q / 2 * (((E.parameters n).N : ℝ) + 1) ≤
      ((logLevels c (E.parameters n)).card : ℝ) := by
    have := logLevels_card_lower c (E.parameters n)
    change q * _ - 1 ≤ _ at this
    linarith
  have hδ : ENNReal.ofReal (Real.exp (-A)) ≤ 1 := by
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]; linarith
  unfold prefixAddressReference
  rw [Measure.prod_apply_symm (Set.to_countable _).measurableSet]
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-L * ((E.parameters n).N + 1)))
        ∂tupleUniform (E.candidates n) c.moment := by
        refine lintegral_mono_ae ?_
        filter_upwards [tuple_mem (E.candidates n) c.moment] with y hy
        exact (fixed_base c E n h j b U K (y a) hm hδ ε hd (hKn (y a) (hy a))).trans
          (hnum _ _ (by positivity) hcard)
    _ = _ := by simp

end CriticalFK.P1263
