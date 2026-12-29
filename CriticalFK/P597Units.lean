import CriticalFK.I01DefsActualUnits
import GMCTilings.Skorokhod.Discretize

/-! Deterministic change of units for the actual block coordinates. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P597
open I01

lemma cadlag_mul_time (γ : S12.SidePath) (a : ℝ≥0) (ha : 0 < a) :
    IsCadlag (fun t => γ (a * t)) := by
  constructor
  · intro t
    apply (γ.cadlag.isRightContinuous (a * t)).comp
      (continuous_const.mul continuous_id).continuousWithinAt
    intro s hs
    exact mul_lt_mul_of_pos_left hs ha
  · intro t
    obtain ⟨v, hv⟩ := γ.cadlag.tendsto_nhdsLT (a * t)
    refine ⟨v, hv.comp ?_⟩
    apply (continuous_const.mul continuous_id).continuousWithinAt.tendsto_nhdsWithin
    intro s hs
    exact mul_lt_mul_of_pos_left hs ha

lemma convertPath_apply (r : ℝ) (hr : 0 < r) (γ : S12.SidePath) (t : ℝ≥0) :
    convertPath r γ t = r⁻¹ • γ (Real.toNNReal r * t) := by
  have h : ∃ η : S12.SidePath,
      ∀ t : ℝ≥0, η t = r⁻¹ • γ (Real.toNNReal r * t) :=
    ⟨⟨_, (cadlag_mul_time γ _ (Real.toNNReal_pos.mpr hr)).const_smul r⁻¹⟩,
      fun _ => rfl⟩
  exact (by simpa only [convertPath, dite_eq_left h] using h.choose_spec t)

lemma measurable_convertPath (r : ℝ) (hr : 0 < r) : Measurable (convertPath r) := by
  apply GMCTilings.CadlagPath.measurable_of_forall_eval
  intro t
  simp only [convertPath_apply r hr]
  exact (GMCTilings.CadlagPath.measurable_eval (d := 2) (Real.toNNReal r * t)).const_smul (r⁻¹ : ℝ)

lemma convertPath_inv (r : ℝ) (hr : 0 < r) (γ : S12.SidePath) :
    convertPath r⁻¹ (convertPath r γ) = γ := by
  apply GMCTilings.CadlagPath.ext
  funext t
  simp only [convertPath_apply _ (inv_pos.mpr hr), convertPath_apply r hr, inv_inv,
    smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have he : Real.toNNReal r * (Real.toNNReal r⁻¹ * t) = t := by
    rw [← mul_assoc, ← Real.toNNReal_mul hr.le]
    simp [hr.ne']
  rw [he]

lemma convertPath_one (γ : S12.SidePath) : convertPath 1 γ = γ := by
  ext t
  simp [convertPath_apply 1 zero_lt_one]

def pathEquiv (r : ℝ) (hr : 0 < r) : S12.SidePath ≃ᵐ S12.SidePath where
  toFun := convertPath r
  invFun := convertPath r⁻¹
  left_inv := convertPath_inv r hr
  right_inv := fun γ => by simpa using convertPath_inv r⁻¹ (inv_pos.mpr hr) γ
  measurable_toFun := measurable_convertPath r hr
  measurable_invFun := measurable_convertPath r⁻¹ (inv_pos.mpr hr)

lemma measurable_convertParameter (r : ℝ) (hr : 0 < r) :
    Measurable (convertParameter r) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i =>
      (show Measurable (fun s : BlockParameter => s.1 i) from
        (measurable_pi_apply i).comp measurable_fst).div_const r
  · exact Measurable.of_eval fun i => (measurable_convertPath r hr).comp
      ((measurable_pi_apply i).comp measurable_snd)

lemma convertParameter_inv (r : ℝ) (hr : 0 < r) (v : BlockParameter) :
    convertParameter r⁻¹ (convertParameter r v) = v := by
  apply Prod.ext
  · funext i
    simp [convertParameter, hr.ne']
  · funext i
    exact convertPath_inv r hr _

def parameterEquiv (r : ℝ) (hr : 0 < r) : BlockParameter ≃ᵐ BlockParameter where
  toFun := convertParameter r
  invFun := convertParameter r⁻¹
  left_inv := convertParameter_inv r hr
  right_inv := fun v => by simpa using convertParameter_inv r⁻¹ (inv_pos.mpr hr) v
  measurable_toFun := measurable_convertParameter r hr
  measurable_invFun := measurable_convertParameter r⁻¹ (inv_pos.mpr hr)

lemma ennreal_div_inv (r : ℝ) (hr : 0 < r) (a : ℝ≥0∞) :
    a / ENNReal.ofReal r / ENNReal.ofReal r⁻¹ = a := by
  rw [ENNReal.ofReal_inv_of_pos hr, div_eq_mul_inv, div_eq_mul_inv, inv_inv,
    mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]

lemma measurable_convertNode (r : ℝ) (hr : 0 < r) : Measurable (convertNode r) := by
  unfold convertNode
  apply Measurable.prodMk measurable_fst
  apply Measurable.prodMk measurable_snd.fst
  apply Measurable.prodMk measurable_snd.snd.fst
  apply Measurable.prodMk measurable_snd.snd.snd.fst
  apply Measurable.prodMk (measurable_snd.snd.snd.snd.fst.div_const _)
  apply Measurable.prodMk (measurable_snd.snd.snd.snd.snd.fst.div_const _)
  exact ((measurable_convertPath r hr).comp measurable_snd.snd.snd.snd.snd.snd.fst).prodMk
    measurable_snd.snd.snd.snd.snd.snd.snd

lemma convertNode_inv (r : ℝ) (hr : 0 < r) (v : S12.PrimaryNode) :
    convertNode r⁻¹ (convertNode r v) = v := by
  simp only [convertNode, convertPath_inv r hr, inv_pow,
    ennreal_div_inv r hr, ennreal_div_inv (r ^ 2) (sq_pos_of_pos hr)]

lemma measurable_convertTree (r : ℝ) (hr : 0 < r) : Measurable (convertTree r) := by
  apply Measurable.of_eval
  intro a
  have h : Measurable (Sum.map (id : Unit → Unit) (convertNode r)) :=
    measurable_id.sumMap (measurable_convertNode r hr)
  exact h.comp (measurable_pi_apply a)

lemma convertTree_inv (r : ℝ) (hr : 0 < r) (v : S12.PrimaryInput) :
    convertTree r⁻¹ (convertTree r v) = v := by
  funext a
  cases h : v a <;> simp [convertTree, h, convertNode_inv r hr]

lemma measurable_convertReadout (r : ℝ) (hr : 0 < r) : Measurable (convertReadout r) := by
  apply Measurable.prodMk ((measurable_convertPath r hr).comp measurable_fst)
  apply Measurable.prodMk (measurable_snd.fst.div_const _)
  apply Measurable.prodMk _ measurable_snd.snd.snd
  apply Measurable.of_eval
  intro i
  by_cases h : i = 2 ∨ i = 3
  · simpa only [convertReadout, ite_eq_left h] using
      (show Measurable (fun v : BlockReadout => v.2.2.1 i) from
        (measurable_pi_apply i).comp measurable_snd.snd.fst).div_const r
  · simpa only [convertReadout, ite_eq_right h] using
      (show Measurable (fun v : BlockReadout => v.2.2.1 i) from
        (measurable_pi_apply i).comp measurable_snd.snd.fst)

lemma convertReadout_inv (r : ℝ) (hr : 0 < r) (v : BlockReadout) :
    convertReadout r⁻¹ (convertReadout r v) = v := by
  simp only [convertReadout, convertPath_inv r hr, inv_pow,
    ennreal_div_inv (r ^ 2) (sq_pos_of_pos hr)]
  congr 2
  apply Prod.ext
  swap
  · rfl
  funext i
  dsimp only
  split_ifs <;> simp [hr.ne']

lemma measurable_convertPayload (r : ℝ) (hr : 0 < r) : Measurable (convertPayload r) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => (measurable_convertReadout r hr).comp
      ((measurable_pi_apply i).comp measurable_fst)
  · exact Measurable.of_eval fun i => (measurable_convertTree r hr).comp
      ((measurable_pi_apply i).comp measurable_snd)

lemma convertPayload_inv (r : ℝ) (hr : 0 < r) (v : BlockPayload) :
    convertPayload r⁻¹ (convertPayload r v) = v := by
  apply Prod.ext
  · funext i
    exact convertReadout_inv r hr _
  · funext i
    exact convertTree_inv r hr _

def payloadEquiv (r : ℝ) (hr : 0 < r) : BlockPayload ≃ᵐ BlockPayload where
  toFun := convertPayload r
  invFun := convertPayload r⁻¹
  left_inv := convertPayload_inv r hr
  right_inv := fun v => by simpa using convertPayload_inv r⁻¹ (inv_pos.mpr hr) v
  measurable_toFun := measurable_convertPayload r hr
  measurable_invFun := measurable_convertPayload r⁻¹ (inv_pos.mpr hr)

lemma measurable_convertEntry (r : ℝ) (hr : 0 < r) : Measurable (convertEntry r) := by
  apply Measurable.prodMk ((measurable_convertParameter r hr).comp measurable_fst)
  apply Measurable.prodMk measurable_snd.fst
  exact Measurable.of_eval fun i => (measurable_convertTree r hr).comp
    ((measurable_pi_apply i).comp measurable_snd.snd)

lemma convertEntry_inv (r : ℝ) (hr : 0 < r) (v : EntryData) :
    convertEntry r⁻¹ (convertEntry r v) = v := by
  simp only [convertEntry, convertParameter_inv r hr, convertTree_inv r hr]

lemma measurable_convertSignature (r : ℝ) (hr : 0 < r) : Measurable (convertSignature r) :=
  measurable_fst.prodMk
    (((measurable_convertEntry r hr).comp measurable_snd.fst).prodMk measurable_snd.snd)

lemma convertSignature_inv (r : ℝ) (hr : 0 < r) (v : LocalSignature) :
    convertSignature r⁻¹ (convertSignature r v) = v := by
  simp only [convertSignature, convertEntry_inv r hr]

def signatureEquiv (r : ℝ) (hr : 0 < r) : LocalSignature ≃ᵐ LocalSignature where
  toFun := convertSignature r
  invFun := convertSignature r⁻¹
  left_inv := convertSignature_inv r hr
  right_inv := fun v => by simpa using convertSignature_inv r⁻¹ (inv_pos.mpr hr) v
  measurable_toFun := measurable_convertSignature r hr
  measurable_invFun := measurable_convertSignature r⁻¹ (inv_pos.mpr hr)

end CriticalFK.P597
