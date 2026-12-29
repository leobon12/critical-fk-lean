import CriticalFK.S15DefsExtremal
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! P30: the counting function of a curve is the increasing limit of the number of dyadic cells of
time whose image meets the point; measurability; the counting measure of a piece of a curve. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

/-- Half-open pieces of the time interval. -/
def cell (a b : ℝ) : Set Time := {t | a ≤ (t : ℝ) ∧ (t : ℝ) < b}

theorem cell_univ : cell 0 2 = univ := by
  ext t; have := t.2; simp only [cell, mem_ofPred_eq, mem_univ, iff_true]
  exact ⟨this.1, by linarith [this.2]⟩

theorem cell_inter (a b c d : ℝ) : cell a b ∩ cell c d = cell (max a c) (min b d) := by
  ext t; simp only [cell, mem_inter_iff, mem_ofPred_eq, max_le_iff, lt_min_iff]; tauto

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem measurableSet_image_cell (γ : Curve X) (a b : ℝ) : MeasurableSet (γ '' cell a b) := by
  have h : cell a b = ⋃ m : ℕ, {t : Time | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b - 1 / ((m : ℝ) + 1)} := by
    ext t
    simp only [cell, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h2)
      exact ⟨m, h1, by linarith⟩
    · rintro ⟨m, h1, h2⟩
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨h1, by linarith⟩
  rw [h, image_iUnion]
  refine MeasurableSet.iUnion fun m => ?_
  refine IsClosed.measurableSet (IsCompact.isClosed (IsCompact.image ?_ γ.continuous))
  exact IsClosed.isCompact ((isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const))

/-- Number of the dyadic cell of level `n` which contains `t`. -/
def idx (n : ℕ) (t : Time) : ℕ := ⌊(t : ℝ) * 2 ^ n⌋₊

theorem idx_eq_iff (n k : ℕ) (t : Time) :
    idx n t = k ↔ t ∈ cell (k / 2 ^ n) ((k + 1) / 2 ^ n) := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [idx, Nat.floor_eq_iff (mul_nonneg t.2.1 hp.le)]
  simp only [cell, mem_ofPred_eq, div_le_iff₀ hp, lt_div_iff₀ hp]

theorem idx_lt (n : ℕ) (t : Time) : idx n t < 2 ^ n + 1 := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [idx, Nat.floor_lt (mul_nonneg t.2.1 hp.le)]
  push_cast
  nlinarith [t.2.2]

theorem idx_mono (n : ℕ) : Monotone (idx n) := fun s t h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity))

theorem idx_succ (n : ℕ) (t : Time) : idx n t = idx (n + 1) t / 2 := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h := (Nat.floor_eq_iff (n := idx (n + 1) t)
    (mul_nonneg t.2.1 (by positivity : (0 : ℝ) ≤ 2 ^ (n + 1)))).1 rfl
  rw [idx, Nat.floor_eq_iff (mul_nonneg t.2.1 hp.le)]
  rw [pow_succ] at h
  have h1 : 2 * ((idx (n + 1) t / 2 : ℕ) : ℝ) ≤ idx (n + 1) t := by
    exact_mod_cast (by omega : 2 * (idx (n + 1) t / 2) ≤ idx (n + 1) t)
  have h2 : (idx (n + 1) t : ℝ) + 1 ≤ 2 * ((idx (n + 1) t / 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (by omega : idx (n + 1) t + 1 ≤ 2 * (idx (n + 1) t / 2) + 2)
  constructor <;> nlinarith [h.1, h.2]

theorem idx_eventually_ne {s t : Time} (h : s ≠ t) : ∃ N, ∀ n, N ≤ n → idx n s ≠ idx n t := by
  wlog hlt : s < t generalizing s t
  · obtain ⟨N, hN⟩ := this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)
    exact ⟨N, fun n hn e => hN n hn e.symm⟩
  have hd : 0 < (t : ℝ) - s := sub_pos.2 hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ((t : ℝ) - s))
  refine ⟨N, fun n hn e => ?_⟩
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := (idx_eq_iff n (idx n t) s).1 e
  have h2 := (idx_eq_iff n (idx n t) t).1 rfl
  have h3 : (t : ℝ) - s < 1 / 2 ^ n := by
    have := h1.1; have := h2.2
    have e2 : ((idx n t : ℝ) + 1) / 2 ^ n = (idx n t : ℝ) / 2 ^ n + 1 / 2 ^ n := by ring
    linarith
  have h4 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h5 : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [lt_div_iff₀ hp] at h3
  rw [div_lt_iff₀ hd] at hN
  nlinarith

/-- Number of visits during the times `S`. -/
def multOn (γ : Curve X) (S : Set Time) (x : X) : ℝ≥0∞ := (S ∩ γ ⁻¹' {x}).encard

/-- Number of cells of level `n` in which there is a visit. -/
def multN (γ : Curve X) (S : Set Time) (n : ℕ) (x : X) : ℝ≥0∞ :=
  (idx n '' (S ∩ γ ⁻¹' {x})).encard

omit [MeasurableSpace X] [BorelSpace X] in
theorem multOn_univ (γ : Curve X) : multOn γ univ = S15.multiplicity γ := by
  ext x; simp [multOn, S15.multiplicity]

omit [MeasurableSpace X] [BorelSpace X] in
theorem multN_mono (γ : Curve X) (S : Set Time) : Monotone (multN γ S) := by
  refine monotone_nat_of_le_succ fun n x => ?_
  have : idx n '' (S ∩ γ ⁻¹' {x}) = (fun k => k / 2) '' (idx (n + 1) '' (S ∩ γ ⁻¹' {x})) := by
    rw [image_image]; exact image_congr fun t _ => idx_succ n t
  simp only [multN]
  rw [this]
  exact_mod_cast encard_image_le _ _

omit [MeasurableSpace X] [BorelSpace X] in
theorem iSup_multN (γ : Curve X) (S : Set Time) (x : X) : ⨆ n, multN γ S n x = multOn γ S x := by
  apply le_antisymm
  · exact iSup_le fun n => by
      simp only [multN, multOn]; exact_mod_cast encard_image_le _ _
  · have key : ∀ F : Finset Time, (F : Set Time) ⊆ S ∩ γ ⁻¹' {x} →
        (F.card : ℝ≥0∞) ≤ ⨆ n, multN γ S n x := by
      intro F hF
      have : ∃ N, ∀ n, N ≤ n → InjOn (idx n) (F : Set Time) := by
        have h1 : ∀ p : Time × Time, ∃ N, p.1 ≠ p.2 → ∀ n, N ≤ n → idx n p.1 ≠ idx n p.2 := by
          intro p
          by_cases hp : p.1 = p.2
          · exact ⟨0, fun h => absurd hp h⟩
          · obtain ⟨N, hN⟩ := idx_eventually_ne hp
            exact ⟨N, fun _ => hN⟩
        choose M hM using h1
        refine ⟨(F ×ˢ F).sup M, fun n hn s hs t ht e => ?_⟩
        by_contra hne
        have hmem : (s, t) ∈ F ×ˢ F := Finset.mem_product.2 ⟨hs, ht⟩
        exact hM (s, t) hne n ((Finset.le_sup hmem).trans hn) e
      obtain ⟨N, hN⟩ := this
      refine le_trans ?_ (le_iSup _ N)
      have h2 : ((idx N '' (F : Set Time)).encard : ℝ≥0∞) = F.card := by
        rw [(hN N le_rfl).encard_image, encard_coe_eq_coe_finsetCard]; simp
      rw [← h2]
      exact ENat.toENNReal_le.2 (encard_le_encard (image_mono hF))
    by_cases hfin : (S ∩ γ ⁻¹' {x}).Finite
    · have := key hfin.toFinset (by simp)
      simp only [multOn]
      rw [hfin.encard_eq_coe_toFinset_card]
      simpa using this
    · have hinf : (S ∩ γ ⁻¹' {x}).Infinite := hfin
      have : multOn γ S x = ∞ := by simp [multOn, hinf.encard_eq]
      rw [this, top_le_iff]
      refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge r
      obtain ⟨F, hF, hc⟩ := hinf.exists_subset_card_eq n
      calc (r : ℝ≥0∞) ≤ n := by exact_mod_cast hn
        _ = F.card := by rw [hc]
        _ ≤ _ := key F hF

omit [MeasurableSpace X] [BorelSpace X] in
theorem multN_eq_sum (γ : Curve X) (S : Set Time) (n : ℕ) (x : X) :
    multN γ S n x = ∑ k ∈ Finset.range (2 ^ n + 1),
      (γ '' (S ∩ cell (k / 2 ^ n) ((k + 1) / 2 ^ n))).indicator (fun _ => (1 : ℝ≥0∞)) x := by
  classical
  have h1 : idx n '' (S ∩ γ ⁻¹' {x}) =
      ((Finset.range (2 ^ n + 1)).filter
        (fun k : ℕ => x ∈ γ '' (S ∩ cell (k / 2 ^ n) ((k + 1) / 2 ^ n))) : Finset ℕ) := by
    ext k
    simp only [mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff, Finset.coe_filter,
      Finset.mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      exact ⟨idx_lt n t, t, ⟨h1, (idx_eq_iff n _ t).1 rfl⟩, h2⟩
    · rintro ⟨-, t, ⟨h1, h2⟩, h3⟩
      exact ⟨t, ⟨h1, h3⟩, (idx_eq_iff n _ t).2 h2⟩
  simp only [multN]
  rw [h1, encard_coe_eq_coe_finsetCard, Finset.card_filter]
  simp only [indicator_apply]
  rw [ENat.toENNReal_coe, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

theorem measurable_multN (γ : Curve X) (a b : ℝ) (n : ℕ) :
    Measurable (multN γ (cell a b) n) := by
  have : multN γ (cell a b) n = fun x => ∑ k ∈ Finset.range (2 ^ n + 1),
      (γ '' (cell a b ∩ cell (k / 2 ^ n) ((k + 1) / 2 ^ n))).indicator
        (fun _ => (1 : ℝ≥0∞)) x := funext fun x => multN_eq_sum γ _ n x
  rw [this]
  refine Finset.measurable_sum _ fun k _ => measurable_const.indicator ?_
  rw [cell_inter]; exact measurableSet_image_cell γ _ _

theorem measurable_multOn (γ : Curve X) (a b : ℝ) : Measurable (multOn γ (cell a b)) := by
  have : multOn γ (cell a b) = fun x => ⨆ n, multN γ (cell a b) n x :=
    funext fun x => (iSup_multN γ _ x).symm
  rw [this]; exact Measurable.iSup fun n => measurable_multN γ a b n

theorem measurable_multiplicity (γ : Curve X) : Measurable (S15.multiplicity γ) := by
  rw [← multOn_univ, ← cell_univ]; exact measurable_multOn γ 0 2

theorem lineIntegral_eq (γ : Curve X) {ρ : X → ℝ≥0∞} (hρ : Measurable ρ) :
    lineIntegral ρ γ = ∫⁻ x, ρ x * S15.multiplicity γ x ∂Measure.hausdorffMeasure 1 := by
  rw [lineIntegral, arcMeasure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_multiplicity γ) hρ]
  exact lintegral_congr fun x => mul_comm _ _

/-- The arclength of the piece of the curve during the times `[a,b)`. -/
def arcOn (γ : Curve X) (a b : ℝ) : Measure X :=
  (Measure.hausdorffMeasure 1).withDensity (multOn γ (cell a b))

theorem arcOn_full (γ : Curve X) : arcOn γ 0 2 = arcMeasure γ := by
  rw [arcOn, cell_univ, multOn_univ]; rfl

theorem arcOn_univ (γ : Curve X) (a b : ℝ) :
    arcOn γ a b univ = ⨆ n, ∑ k ∈ Finset.range (2 ^ n + 1),
      Measure.hausdorffMeasure 1 (γ '' (cell a b ∩ cell (k / 2 ^ n) ((k + 1) / 2 ^ n))) := by
  rw [arcOn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have : multOn γ (cell a b) = fun x => ⨆ n, multN γ (cell a b) n x :=
    funext fun x => (iSup_multN γ _ x).symm
  rw [this, lintegral_iSup (fun n => measurable_multN γ a b n) (multN_mono γ _)]
  congr 1; ext n
  simp_rw [multN_eq_sum]
  have hm : ∀ k : ℕ, MeasurableSet
      (γ '' (cell a b ∩ cell (k / 2 ^ n) ((k + 1) / 2 ^ n))) := fun k => by
    rw [cell_inter]; exact measurableSet_image_cell γ _ _
  rw [lintegral_finsetSum _ fun k _ => measurable_const.indicator (hm k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_indicator (hm k)]; simp

end CriticalFK.P30
