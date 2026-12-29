import CriticalFK.P1295Plan
import CriticalFK.P887Twins

/-! P1783: the facts of P1295 on areas and perimeters, stated for ONE record of a block (payload, entry modes,
continuations) in its own units and with the labels numbered inside the entries. Two surfaces are compared in `P1783Plan`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1783
open I01 P559 P1295 P887

/-! ### Areas and perimeters under change of units and renumbering -/

theorem area_convert (r : ℝ) (T : S12.PrimaryInput) (a : S12.Address) :
    nodeArea (convertTree r T a) = nodeArea (T a) / ENNReal.ofReal (r ^ 2) := by
  unfold convertTree
  cases T a with
  | inl u => simp [nodeArea]
  | inr v => rfl

theorem perim_convert {r : ℝ} (hr : 0 < r) (T : S12.PrimaryInput) (a : S12.Address) :
    nodePerim (convertTree r T a) = r⁻¹ * nodePerim (T a) := by
  unfold convertTree
  cases T a with
  | inl u => simp [nodePerim]
  | inr v =>
    simp only [Sum.map_inr, nodePerim, convertNode, P597.convertPath_apply r hr, mul_zero, PiLp.smul_apply, smul_eq_mul]
    ring

theorem area_normal (e : EntryMode) (T : S12.PrimaryInput) (a : S12.Address) :
    nodeArea (normalTree e T a) = nodeArea (T a) := by
  unfold normalTree
  cases T a with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

theorem perim_normal (e : EntryMode) (T : S12.PrimaryInput) (a : S12.Address) :
    nodePerim (normalTree e T a) = nodePerim (T a) := by
  unfold normalTree
  cases T a with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

theorem mode_normal (e : EntryMode) : (normalMode e).1 = e.1 := by
  unfold normalMode; split_ifs <;> rfl

/-! ### The facts on one record -/

/-- Fresh entry or not. -/
def flag (w : BlockRecord) (i : ℕ) : Bool := (w.1.2 i).1

def payArea (w : BlockRecord) (i q : ℕ) (a : S12.Address) : ℝ≥0∞ := nodeArea (payloadTree w.1.1 i q a)
def payPerim (w : BlockRecord) (i q : ℕ) (a : S12.Address) : ℝ := nodePerim (payloadTree w.1.1 i q a)

/-- What decides all areas of the continuations: root, fresh entries, matching of the nodes of positive perimeter of an
inherited entry with nodes of source-zero queries of the payload, no ties there, no area at perimeter zero. -/
def Facts (w : BlockRecord) : Prop :=
  (∀ i, nodeArea (w.2 i []) = (w.1.1.1 i).2.1) ∧
  (∀ i, flag w i = true → ∀ a, a ≠ [] → payArea w i 0 a = nodeArea (w.2 i a)) ∧
  (∀ i, flag w i = false → ∀ a, a ≠ [] → 0 < nodePerim (w.2 i a) → ∃ s : ℕ × S12.Address,
    s.2 ≠ [] ∧ (diskEntryQuery s.1).1 = 0 ∧ payArea w i (s.1+1) s.2 = nodeArea (w.2 i a) ∧
      payPerim w i (s.1+1) s.2 = nodePerim (w.2 i a)) ∧
  (∀ i, flag w i = false → ∀ s s' : ℕ × S12.Address, s.2 ≠ [] → s'.2 ≠ [] → (diskEntryQuery s.1).1 = 0 →
    (diskEntryQuery s'.1).1 = 0 → 0 < payPerim w i (s.1+1) s.2 →
    payPerim w i (s.1+1) s.2 = payPerim w i (s'.1+1) s'.2 →
    payArea w i (s.1+1) s.2 = payArea w i (s'.1+1) s'.2) ∧
  (∀ i, flag w i = false → ∀ a, a ≠ [] → nodePerim (w.2 i a) ≤ 0 → nodeArea (w.2 i a) = 0)

theorem measurable_flag (i : ℕ) : Measurable fun w : BlockRecord => flag w i := by
  unfold flag; fun_prop
theorem measurable_area (i : ℕ) (a : S12.Address) : Measurable fun w : BlockRecord => nodeArea (w.2 i a) :=
  continuous_nodeArea.measurable.comp (by fun_prop)
theorem measurable_perim (i : ℕ) (a : S12.Address) : Measurable fun w : BlockRecord => nodePerim (w.2 i a) :=
  continuous_nodePerim.measurable.comp (by fun_prop)
theorem measurable_payArea (i q : ℕ) (a : S12.Address) : Measurable fun w : BlockRecord => payArea w i q a :=
  continuous_nodeArea.measurable.comp (by unfold payloadTree; fun_prop)
theorem measurable_payPerim (i q : ℕ) (a : S12.Address) : Measurable fun w : BlockRecord => payPerim w i q a :=
  continuous_nodePerim.measurable.comp (by unfold payloadTree; fun_prop)

theorem measurable_facts : Measurable Facts := by
  have f (i : ℕ) (v : Bool) : Measurable fun w : BlockRecord => flag w i = v :=
    measurableSet_setOfPred.1 (measurable_flag i (measurableSet_singleton v))
  have hv (i : ℕ) : Measurable fun w : BlockRecord => (w.1.1.1 i).2.1 := by fun_prop
  have eA {g h : BlockRecord → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h) : Measurable fun w => g w = h w :=
    measurableSet_setOfPred.1 (measurableSet_eq_fun hg hh)
  have eP {g h : BlockRecord → ℝ} (hg : Measurable g) (hh : Measurable h) : Measurable fun w => g w = h w :=
    measurableSet_setOfPred.1 (measurableSet_eq_fun hg hh)
  have pos {g : BlockRecord → ℝ} (hg : Measurable g) : Measurable fun w => 0 < g w :=
    measurableSet_setOfPred.1 (measurableSet_lt measurable_const hg)
  unfold Facts
  refine .and (.forall fun i => eA (measurable_area i []) (hv i)) (.and ?_ (.and ?_ (.and ?_ ?_)))
  · exact .forall fun i => (f i true).imp (.forall fun a => measurable_const.imp
      (eA (measurable_payArea i 0 a) (measurable_area i a)))
  · exact .forall fun i => (f i false).imp (.forall fun a => measurable_const.imp ((pos (measurable_perim i a)).imp
      (.exists fun s => measurable_const.and (measurable_const.and
        ((eA (measurable_payArea i (s.1+1) s.2) (measurable_area i a)).and
          (eP (measurable_payPerim i (s.1+1) s.2) (measurable_perim i a)))))))
  · exact .forall fun i => (f i false).imp (.forall fun s => .forall fun s' => measurable_const.imp
      (measurable_const.imp (measurable_const.imp (measurable_const.imp
        ((pos (measurable_payPerim i (s.1+1) s.2)).imp
          ((eP (measurable_payPerim i (s.1+1) s.2) (measurable_payPerim i (s'.1+1) s'.2)).imp
            (eA (measurable_payArea i (s.1+1) s.2) (measurable_payArea i (s'.1+1) s'.2))))))))
  · exact .forall fun i => (f i false).imp (.forall fun a => measurable_const.imp
      ((measurableSet_setOfPred.1 (measurableSet_le (measurable_perim i a) measurable_const)).imp
        (eA (measurable_area i a) measurable_const)))

/-- Two records which satisfy the facts, with equal observations and equal perimeters, have equal areas. -/
theorem areas_equal {v w : BlockRecord} (hv : Facts v) (hw : Facts w) (ho : v.1 = w.1)
    (hp : ∀ i a, a ≠ [] → nodePerim (v.2 i a) = nodePerim (w.2 i a)) (i : ℕ) (a : S12.Address) :
    nodeArea (v.2 i a) = nodeArea (w.2 i a) := by
  obtain ⟨o, T⟩ := v
  obtain ⟨o', U⟩ := w
  obtain rfl : o = o' := ho
  obtain ⟨r1, f1, m1, t1, z1⟩ := hv
  obtain ⟨r2, f2, m2, -, z2⟩ := hw
  by_cases ha : a = []
  · rw [ha]; exact (r1 i).trans (r2 i).symm
  cases hf : flag (o,T) i with
  | true => exact (f1 i hf a ha).symm.trans (f2 i hf a ha)
  | false =>
    have hpa := hp i a ha
    rcases le_or_gt (nodePerim (T i a)) 0 with hle | hpos
    · exact (z1 i hf a ha hle).trans (z2 i hf a ha (hpa ▸ hle)).symm
    · obtain ⟨s, h1, h2, h3, h4⟩ := m1 i hf a ha hpos
      obtain ⟨s', h1', h2', h3', h4'⟩ := m2 i hf a ha (hpa ▸ hpos)
      have e : payPerim (o,T) i (s.1+1) s.2 = payPerim (o,T) i (s'.1+1) s'.2 := h4.trans (hpa.trans h4'.symm)
      exact h3.symm.trans ((t1 i hf s s' h1 h1' h2 h2' (h4 ▸ hpos) e).trans h3')

/-! ### From the joint record of a chart to the record of one block -/

section Transfer
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
  {c : FiniteChartCode} {b : Fin c.blocks}

/-- The facts in the units and with the labels of the joint record imply those of the converted record. -/
theorem facts_recordAt {r : ℝ} (hr : 0 < r) {z : Ω × MosaicMarks}
    (h1 : ∀ i, nodeArea (continuation c b i (limitJointAt p L c z) []) =
      (((limitJointAt p L c z).2.1 b).2.1 i).2.1)
    (h2 : ∀ i, ((limitJointAt p L c z).2.2.2.1 (some b) i).1 = true → ∀ a, a ≠ [] →
      payloadTree ((limitJointAt p L c z).2.1 b).2 i 0 a = continuation c b i (limitJointAt p L c z) a)
    (h3 : ∀ i, ((limitJointAt p L c z).2.2.2.1 (some b) i).1 = false → ∀ a, a ≠ [] →
      0 < nodePerim (continuation c b i (limitJointAt p L c z) a) → ∃ s : ℕ × S12.Address,
        s.2 ≠ [] ∧ (diskEntryQuery s.1).1 = 0 ∧ Near 0 c b i a s (limitJointAt p L c z))
    (h4 : ∀ i, ((limitJointAt p L c z).2.2.2.1 (some b) i).1 = false →
      ∀ s s' : ℕ × S12.Address, s.2 ≠ [] → s'.2 ≠ [] → (diskEntryQuery s.1).1 = 0 →
        (diskEntryQuery s'.1).1 = 0 →
        0 < nodePerim (payloadTree ((limitJointAt p L c z).2.1 b).2 i (s.1+1) s.2) →
        nodePerim (payloadTree ((limitJointAt p L c z).2.1 b).2 i (s.1+1) s.2) =
          nodePerim (payloadTree ((limitJointAt p L c z).2.1 b).2 i (s'.1+1) s'.2) →
        nodeArea (payloadTree ((limitJointAt p L c z).2.1 b).2 i (s.1+1) s.2) =
          nodeArea (payloadTree ((limitJointAt p L c z).2.1 b).2 i (s'.1+1) s'.2))
    (h5 : ∀ i, ((limitJointAt p L c z).2.2.2.1 (some b) i).1 = false → ∀ a, a ≠ [] →
      nodePerim (continuation c b i (limitJointAt p L c z) a) ≤ 0 →
        nodeArea (continuation c b i (limitJointAt p L c z) a) = 0) :
    Facts (recordAt L c b r z) := by
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  have fl (i : ℕ) : flag (recordAt L c b r z) i = ((limitJointAt p L c z).2.2.2.1 (some b) i).1 := mode_normal _
  have ar (i : ℕ) (a : S12.Address) : nodeArea ((recordAt L c b r z).2 i a) =
      nodeArea (continuation c b i (limitJointAt p L c z) a) / ENNReal.ofReal (r ^ 2) :=
    (area_convert r _ a).trans (by rw [area_normal]; rfl)
  have pe (i : ℕ) (a : S12.Address) : nodePerim ((recordAt L c b r z).2 i a) =
      r⁻¹ * nodePerim (continuation c b i (limitJointAt p L c z) a) :=
    (perim_convert hr _ a).trans (by rw [perim_normal]; rfl)
  have pa (i q : ℕ) (a : S12.Address) : payArea (recordAt L c b r z) i q a =
      nodeArea (payloadTree ((limitJointAt p L c z).2.1 b).2 i q a) / ENNReal.ofReal (r ^ 2) := area_convert r _ a
  have pp (i q : ℕ) (a : S12.Address) : payPerim (recordAt L c b r z) i q a =
      r⁻¹ * nodePerim (payloadTree ((limitJointAt p L c z).2.1 b).2 i q a) := perim_convert hr _ a
  refine ⟨fun i => ?_, fun i hf a ha => ?_, fun i hf a ha hpos => ?_, fun i hf s s' e1 e2 e3 e4 hpos he => ?_,
    fun i hf a ha hle => ?_⟩
  · rw [ar, h1 i]; rfl
  · rw [pa, ar, h2 i ((fl i).symm.trans hf) a ha]
  · rw [pe] at hpos
    obtain ⟨s, k1, k2, k3, k4⟩ := h3 i ((fl i).symm.trans hf) a ha ((mul_pos_iff_of_pos_left hr').1 hpos)
    refine ⟨s, k1, k2, by rw [pa, ar, k3], ?_⟩
    rw [pp, pe, sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm k4 (abs_nonneg _)))]
  · rw [pp] at hpos he
    rw [pp] at he
    rw [pa, pa, h4 i ((fl i).symm.trans hf) s s' e1 e2 e3 e4 ((mul_pos_iff_of_pos_left hr').1 hpos)
      (mul_left_cancel₀ hr'.ne' he)]
  · rw [pe] at hle
    rw [ar, h5 i ((fl i).symm.trans hf) a ha (nonpos_of_mul_nonpos_right hle hr'), ENNReal.zero_div]

end Transfer
end CriticalFK.P1783
