import CriticalFK.P798Interfaces

/-! P954: first hits of independent uniform numbers, and the law of one slot. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P954
open I01 S48 P798

instance seed_probability : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

/-- The first entrance into `S` happens in `B`. -/
def hitIn (S B : Set ℝ) : Set (ℕ → ℝ) := {u | ∃ n, u n ∈ B ∧ ∀ m < n, u m ∉ S}

theorem hitIn_law {S B : Set ℝ} (hS : MeasurableSet S) (hB : MeasurableSet B) (hBS : B ⊆ S) :
    Measure.infinitePi (fun _ : ℕ => seedLaw) (hitIn S B) = (seedLaw S)⁻¹ * seedLaw B := by
  let c : ℕ → ℕ → Set ℝ := fun n m => if m = n then B else Sᶜ
  let C : ℕ → Set (ℕ → ℝ) := fun n => Set.pi (Finset.range (n+1) : Set ℕ) (c n)
  have hc (n m) : MeasurableSet (c n m) := by
    by_cases h : m = n
    · simpa [c,h] using hB
    · simpa [c,h] using hS.compl
  have hC (n u) : u ∈ C n ↔ u n ∈ B ∧ ∀ m < n, u m ∉ S := by
    simp only [C,Set.mem_pi,Finset.coe_range,Set.mem_Iio]
    constructor
    · intro h
      refine ⟨by simpa [c] using h n (by omega), fun m hm => ?_⟩
      simpa [c,hm.ne] using h m (by omega)
    · rintro ⟨h,h'⟩ m hm
      by_cases he : m = n
      · subst he; simpa [c] using h
      · simpa [c,he] using h' m (by omega)
  have hU : hitIn S B = ⋃ n, C n := by
    ext u
    simp only [Set.mem_iUnion,hC]
    rfl
  have hd : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    refine Set.disjoint_left.2 fun u hi hj => ?_
    rw [hC] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2 i h (hBS hi.1)
    · exact hi.2 j h (hBS hj.1)
  have hm (n) : MeasurableSet (C n) :=
    MeasurableSet.pi (Finset.countable_toSet _) fun m _ => hc n m
  have hv (n) : Measure.infinitePi (fun _ : ℕ => seedLaw) (C n) =
      (1 - seedLaw S) ^ n * seedLaw B := by
    rw [Measure.infinitePi_pi _ (fun m _ => hc n m),Finset.prod_range_succ]
    congr 1
    · rw [Finset.prod_congr rfl (g := fun _ => 1 - seedLaw S)]
      · simp
      · intro m hm
        have : m ≠ n := (Finset.mem_range.1 hm).ne
        simp only [c,ite_eq_right this]
        exact prob_compl_eq_one_sub hS
    · simp [c]
  rw [hU,measure_iUnion hd hm]
  simp_rw [hv]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- Each slot has the same mass. -/
theorem slot_law {k t : ℕ} (ht : t < k) :
    seedLaw {r | slot k r = t} = ENNReal.ofReal (1/k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have ht' : (t : ℝ) + 1 ≤ k := by exact_mod_cast ht
  have hs : MeasurableSet {r | slot k r = t} := slot_measurable k (measurableSet_singleton t)
  have he : {r | slot k r = t} ∩ Ico 0 1 = Ico ((t : ℝ)/k) ((t+1)/k) := by
    ext r
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_Ico,div_le_iff₀ hk,lt_div_iff₀ hk,slot]
    constructor
    · rintro ⟨h,h0,h1⟩
      have hr : 0 ≤ r * k := by positivity
      have hl : ⌊r * k⌋₊ < k := (Nat.floor_lt hr).2 (by nlinarith)
      rw [Nat.mod_eq_of_lt hl] at h
      exact (Nat.floor_eq_iff hr).1 h
    · rintro ⟨h,h'⟩
      have hr : 0 ≤ r * k := le_trans (Nat.cast_nonneg t) h
      have hf : ⌊r * k⌋₊ = t := (Nat.floor_eq_iff hr).2 ⟨h,h'⟩
      refine ⟨by rw [hf,Nat.mod_eq_of_lt ht],?_,?_⟩
      · exact nonneg_of_mul_nonneg_left hr hk
      · by_contra h1
        nlinarith
  rw [seedLaw,Measure.restrict_apply hs,he,Real.volume_Ico]
  congr 1
  ring

theorem splitOf_measurable (k : ℕ) : Measurable (splitOf k) :=
  (measurable_of_countable (fun n : ℕ =>
    (⟨min n (k-2),k-2-min n (k-2)⟩ : S08.SideLengths))).comp
    ((measurable_subtype_coe.mul_const _).nat_floor)

/-- Each target has the same mass under the direct split. -/
theorem split_law {k t : ℕ} (h0 : 0 < t) (ht : t < k) :
    (volume : Measure unitInterval) {u | splitOf k u = relativeSplit k t} =
      ENNReal.ofReal (1/(k-1 : ℕ)) := by
  obtain ⟨m,rfl⟩ : ∃ m, t = m+1 := ⟨t-1,by omega⟩
  have hk : (0 : ℝ) < (k-1 : ℕ) := by exact_mod_cast (by omega : 0 < k-1)
  have hm' : (m : ℝ) + 1 ≤ (k-1 : ℕ) := by exact_mod_cast (by omega : m+1 ≤ k-1)
  have hs : MeasurableSet (Ico ((m : ℝ)/(k-1 : ℕ)) ((m+1)/(k-1 : ℕ))) := measurableSet_Ico
  have h1 : ∀ᵐ u : unitInterval, (u : ℝ) ≠ 1 := by
    have : (volume : Measure unitInterval) {1} = 0 := measure_singleton _
    filter_upwards [compl_mem_ae_iff.2 this] with u hu he
    exact hu (Subtype.ext he)
  have he : {u : unitInterval | splitOf k u = relativeSplit k (m+1)} =ᵐ[volume]
      ((↑) : unitInterval → ℝ) ⁻¹' Ico ((m : ℝ)/(k-1 : ℕ)) ((m+1)/(k-1 : ℕ)) := by
    filter_upwards [h1] with u hu
    refine propext ?_
    change splitOf k u = _ ↔ (u : ℝ) ∈ Ico _ _
    have hr : 0 ≤ (u : ℝ) * (k-1 : ℕ) := mul_nonneg u.2.1 hk.le
    have hl : ⌊(u : ℝ) * (k-1 : ℕ)⌋₊ < k-1 :=
      (Nat.floor_lt hr).2 (by nlinarith [lt_of_le_of_ne u.2.2 hu])
    simp only [Set.mem_Ico,div_le_iff₀ hk,lt_div_iff₀ hk]
    rw [← Nat.floor_eq_iff hr]
    simp only [splitOf,relativeSplit,S08.SideLengths.mk.injEq]
    omega
  rw [measure_congr he,Measure.Subtype.volume_def,
    comap_subtype_coe_apply measurableSet_Icc,Subtype.image_preimage_coe,
    Set.inter_eq_self_of_subset_right,Real.volume_Ico]
  · congr 1; ring
  · intro r hr
    simp only [Set.mem_Ico,div_le_iff₀ hk,lt_div_iff₀ hk] at hr
    exact ⟨nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg m) hr.1) hk,
      by by_contra h; nlinarith⟩

end CriticalFK.P954
