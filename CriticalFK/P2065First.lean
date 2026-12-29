import CriticalFK.P1829Law
import CriticalFK.P505Discrete
import CriticalFK.P2065Coins

/-! P2065: the source slot is uniform, the first entry of the list at another slot is uniform on the other slots, both are independent of the signs. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2065
open I01 P1829

/-- The slot read from a number. -/
def sl (p : ℕ) (v : ℝ) : ℕ := ((cyclicSlot p v).map Fin.val).getD 0

theorem sl_eq {p : ℕ} (hp : 0 < p) (v : ℝ) : sl p v = ⌊v * p⌋₊ % p := by simp [sl, cyclicSlot, hp]

theorem sl_measurable (p : ℕ) : Measurable (sl p) := (measurable_from_top (f := fun o : Option (Fin p) => (o.map Fin.val).getD 0)).comp (P505.cyclicSlot_measurable p)

theorem slot_prob {p i : ℕ} (hi : i < p) : (p : ℝ≥0∞)⁻¹ ≤ seedLaw {v | sl p v = i} := by
  have hp : 0 < p := by omega
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hs : Ico ((i:ℝ)/p) ((i+1:ℝ)/p) ⊆ Ico 0 1 := by
    refine Ico_subset_Ico (by positivity) ?_
    rw [div_le_one hp']; exact_mod_cast hi
  have h1 : Ico ((i:ℝ)/p) ((i+1:ℝ)/p) ⊆ {v | sl p v = i} := by
    rintro v ⟨h1, h2⟩
    rw [div_le_iff₀ hp'] at h1
    rw [lt_div_iff₀ hp'] at h2
    change sl p v = i
    rw [sl_eq hp, (Nat.floor_eq_iff (le_trans (by positivity) h1)).2 ⟨h1, h2⟩, Nat.mod_eq_of_lt hi]
  refine le_trans ?_ (measure_mono h1)
  rw [seedLaw, Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 hs, Real.volume_Ico, ← sub_div, add_sub_cancel_left,
    ENNReal.ofReal_div_of_pos hp', ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]

/-- The first entry which is not the slot 0 is the slot `x`. -/
def Fst (p x : ℕ) (v : ℕ → ℝ) : Prop := ∃ j, sl p (v j) = x ∧ ∀ i < j, sl p (v i) = 0

theorem fst_measurable (p x : ℕ) : MeasurableSet {v | Fst p x v} := by
  have h : ∀ j i, MeasurableSet {v : ℕ → ℝ | sl p (v j) = i} := fun j i => (sl_measurable p).comp (measurable_pi_apply j) (measurableSet_singleton i)
  have : {v | Fst p x v} = ⋃ j, {v | sl p (v j) = x} ∩ ⋂ i, ⋂ (_ : i < j), {v | sl p (v i) = 0} := by ext v; simp [Fst]
  rw [this]
  exact .iUnion fun j => (h j x).inter (.iInter fun i => .iInter fun _ => h i 0)

theorem fst_unique {p x x' : ℕ} (hx : 1 ≤ x) (hx' : 1 ≤ x') {v} (h : Fst p x v) (h' : Fst p x' v) : x = x' := by
  obtain ⟨j, h1, h2⟩ := h
  obtain ⟨j', h1', h2'⟩ := h'
  rcases lt_trichotomy j j' with h | h | h
  · have := h2' j h; omega
  · subst h; omega
  · have := h2 j' h; omega

theorem first_prob {p x : ℕ} (h1 : 1 ≤ x) (h2 : x < p) : ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (Measure.infinitePi fun _ : ℕ => seedLaw) {v | Fst p x v} := by
  have hp : 0 < p := by omega
  have hm : ∀ i, MeasurableSet {v | sl p v = i} := fun i => sl_measurable p (measurableSet_singleton i)
  let A : ℕ → Set (ℕ → ℝ) := fun j => Set.pi (↑(Finset.range (j+1))) fun i => {v | sl p v = if i = j then x else 0}
  have hA : ∀ j, (p : ℝ≥0∞)⁻¹ ^ (j+1) ≤ (Measure.infinitePi fun _ : ℕ => seedLaw) (A j) := by
    intro j
    have e : (p : ℝ≥0∞)⁻¹ ^ (j+1) = ∏ _i ∈ Finset.range (j+1), (p : ℝ≥0∞)⁻¹ := by rw [Finset.prod_const, Finset.card_range]
    rw [Measure.infinitePi_pi _ fun i _ => hm _, e]
    exact Finset.prod_le_prod fun i _ => slot_prob (by split_ifs <;> omega)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    have : ∀ i j, i < j → Disjoint (A i) (A j) := by
      intro i j hij
      refine Set.disjoint_left.2 fun v h3 h4 => ?_
      have h5 := h3 i (by simp)
      have h6 := h4 i (by simp; omega)
      simp only [mem_ofPred_eq, ite_true] at h5 h6
      rw [ite_eq_right (by omega)] at h6
      omega
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact this i j h
    · exact (this j i h).symm
  have hs : ⋃ j, A j ⊆ {v | Fst p x v} := by
    refine iUnion_subset fun j v hv => ⟨j, ?_, fun i hi => ?_⟩
    · have := hv j (by simp); simpa using this
    · have := hv i (by simp; omega)
      simp only [mem_ofPred_eq] at this
      rwa [ite_eq_right (by omega)] at this
  refine le_trans ?_ (measure_mono hs)
  rw [measure_iUnion hd fun j => .pi (Finset.countable_toSet _) fun i _ => hm _]
  refine le_trans ?_ (ENNReal.tsum_le_tsum hA)
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top p)) (.inr hp0)]
  refine ENNReal.inv_le_inv.2 ?_
  rw [ENNReal.sub_mul fun _ _ => ENNReal.natCast_ne_top p, one_mul, ENNReal.inv_mul_cancel hp0 (ENNReal.natCast_ne_top p), ENNReal.natCast_sub, Nat.cast_one]

/-- Signs, source and list of one key are independent. -/
theorem key_law (K : List ℕ) {W : Set (ℕ → Bool)} (hW : MeasurableSet W) {C : Set Slot} (hC : MeasurableSet C) :
    seedsLaw {u | signs u ∈ W ∧ slot K u ∈ C} = signLaw W * slotLaw C := by
  have hm : MeasurableSet {u | signs u ∈ W ∧ slot K u ∈ C} := (signs_measurable hW).inter (slot_measurable K hC)
  conv_lhs => rw [← put_law K, Measure.map_apply (put_measurable K) hm]
  have : (fun p : Seeds × Slot => put K p.1 p.2) ⁻¹' {u | signs u ∈ W ∧ slot K u ∈ C} = (signs ⁻¹' W) ×ˢ C := by
    ext ⟨u, s⟩
    simp only [mem_preimage, mem_ofPred_eq, mem_prod, slot_put]
    rw [show signs (put K u s) = signs u from signs_put K u s]
  rw [this, Measure.prod_prod, ← Measure.map_apply signs_measurable hW, signs_law]; rfl

theorem choice_prob (K : List ℕ) {p s x : ℕ} (hs : s < p) (h1 : 1 ≤ x) (h2 : x < p) {W : Set (ℕ → Bool)} (hW : MeasurableSet W) :
    (p : ℝ≥0∞)⁻¹ * (((p - 1 : ℕ) : ℝ≥0∞)⁻¹ * signLaw W) ≤
      seedsLaw {u | signs u ∈ W ∧ sl p (sourceSeed u K) = s ∧ Fst p x (targetSeed u K)} := by
  have h := key_law K hW (C := {v | sl p v = s} ×ˢ {v | Fst p x v}) ((sl_measurable p (measurableSet_singleton s)).prod (fst_measurable p x))
  have e : {u : Seeds | signs u ∈ W ∧ sl p (sourceSeed u K) = s ∧ Fst p x (targetSeed u K)} =
    {u | signs u ∈ W ∧ slot K u ∈ {v | sl p v = s} ×ˢ {v | Fst p x v}} := rfl
  rw [e, h, slotLaw, Measure.prod_prod, ← mul_assoc, mul_comm]
  gcongr
  · exact slot_prob hs
  · exact first_prob h1 h2

end CriticalFK.P2065
