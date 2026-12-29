import CriticalFK.S08StatementsCauchy
import GMCTilings.Skorokhod.Discretize

/-! The path adapters are total measurable maps, independently of all laws.
The Borel sigma algebra is that of vector J1, identified by evaluations. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

def pairVector (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.1, z.2]

lemma continuous_pairVector : Continuous pairVector := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

lemma vectorVersion_eval (w : S07.RawPath) (t : ℝ≥0) :
    vectorEval (vectorVersion w) t = w.val t := by
  have h : ∃ p : VectorPath, ∀ t, p t 0 = (w.val t).1 ∧ p t 1 = (w.val t).2 :=
    ⟨⟨pairVector ∘ w.val, w.property.continuous_comp continuous_pairVector⟩,
      fun _ => ⟨rfl, rfl⟩⟩
  simp only [vectorVersion, dite_eq_left h, vectorEval]
  exact Prod.ext (h.choose_spec t).1 (h.choose_spec t).2

lemma vector_eq_pair (p : VectorPath) (t : ℝ≥0) :
    p t = pairVector (vectorEval p t) := by
  ext i
  fin_cases i <;> rfl

lemma measurable_vectorVersion : Measurable vectorVersion := by
  apply GMCTilings.CadlagPath.measurable_of_forall_eval
  intro t
  have he : (fun w => vectorVersion w t) = (fun w => pairVector (w.val t)) := by
    funext w
    rw [vector_eq_pair, vectorVersion_eval]
  rw [he]
  exact continuous_pairVector.measurable.comp ((measurable_pi_apply t).comp measurable_subtype_coe)

lemma cadlag_stop {E : Type*} [TopologicalSpace E] {x : ℝ≥0 → E}
    (hx : IsCadlag x) (h : ℝ≥0) : IsCadlag (fun t => x (min t h)) where
  isRightContinuous t := by
    show Tendsto _ (𝓝[>] t) (𝓝 (x (min t h)))
    rcases lt_or_ge t h with ht | ht
    · rw [min_eq_left ht.le]
      refine (hx.isRightContinuous t).tendsto.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      rw [min_eq_left hs.2.le]
    · rw [min_eq_right ht]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_right (ht.trans (le_of_lt hs))]
  tendsto_nhdsLT t := by
    rcases le_or_gt t h with ht | ht
    · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_left ((le_of_lt hs).trans ht)]
    · refine ⟨x h, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      rw [min_eq_right hs.1.le]

lemma stopVector_eval (h : ℝ≥0) (p : VectorPath) (t : ℝ≥0) :
    stopVector h p t = p (min t h) := by
  have H : ∃ q : VectorPath, ∀ t, q t = p (min t h) :=
    ⟨⟨fun t => p (min t h), cadlag_stop p.cadlag h⟩, fun _ => rfl⟩
  simpa only [stopVector, dite_eq_left H] using H.choose_spec t

lemma measurable_stopVector (h : ℝ≥0) : Measurable (stopVector h) := by
  apply GMCTilings.CadlagPath.measurable_of_forall_eval
  intro t
  simpa only [stopVector_eval] using GMCTilings.CadlagPath.measurable_eval (min t h)

lemma translateVector_eval (z : ℝ × ℝ) (p : VectorPath) (t : ℝ≥0) :
    vectorEval (translateVector z p) t = z + vectorEval p t := by
  have H : ∃ q : VectorPath, ∀ t, vectorEval q t = z + vectorEval p t := by
    refine ⟨⟨fun t => pairVector z + p t, ?_⟩, fun _ => ?_⟩
    · exact IsCadlag.const.add p.cadlag
    · rfl
  simpa only [translateVector, dite_eq_left H] using H.choose_spec t

lemma measurable_translateVector (z : ℝ × ℝ) : Measurable (translateVector z) := by
  apply GMCTilings.CadlagPath.measurable_of_forall_eval
  intro t
  have he : (fun p => translateVector z p t) = (fun p => pairVector z + p t) := by
    funext p
    rw [vector_eq_pair, translateVector_eval]
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact measurable_const.add (GMCTilings.CadlagPath.measurable_eval t)

lemma measurable_rawSequencePath (P : ℝ) (z : ℝ × ℝ) :
    Measurable (rawSequencePath P z) := by
  apply (GMCTilings.CadlagPath.measurable_stepPath _).comp
  apply measurable_pi_iff.mpr
  intro j
  have h : Measurable (fun w : RawSequence => ∑ i ∈ Finset.range j, rawVector (w i)) := by
    apply Finset.measurable_sum
    intro i hi
    exact (measurable_of_countable rawVector).comp (measurable_pi_apply i)
  exact continuous_pairVector.measurable.comp
    ((measurable_const.add (h.fst.div_const P)).prodMk
      (measurable_const.add (h.snd.div_const P)))

lemma measurable_sequenceMove : Measurable sequenceMove := by
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun w : PeelingSequence =>
    match w i with | none => (F14.Side.left, (0 : ℤ)) | some a => forgetStep a)
  exact (measurable_of_countable (fun a : Option F14.Step =>
    match a with | none => (F14.Side.left, (0 : ℤ)) | some a => forgetStep a)).comp
      (measurable_pi_apply i : Measurable (fun w : PeelingSequence => w i))

/-- No hypothesis on the clock, starting point, or sample law is needed. -/
theorem U5_10_path_adapters_of : S08.U5_10_path_adapters := by
  refine ⟨measurable_vectorVersion, vectorVersion_eval, ?_, ?_,
    measurable_rawSequencePath, ?_⟩
  · exact fun h => ⟨measurable_stopVector h, stopVector_eval h⟩
  · exact fun z => ⟨measurable_translateVector z, translateVector_eval z⟩
  · intro P b
    exact (measurable_rawSequencePath P _).comp measurable_sequenceMove

end CriticalFK.P162
