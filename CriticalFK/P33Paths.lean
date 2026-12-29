import CriticalFK.P33PrefixLaw
import GMCTilings.Skorokhod.Discretize

/-! Evaluation of the conditioned paths, prefixes and reversal of a word, and
measurability of the oscillation at the ends. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Classical
namespace CriticalFK.P33

variable {w : ℤ → ℝ}

lemma measurable_vectorEval (t : ℝ≥0) :
    Measurable (fun p : S12.SidePath => S08.vectorEval p t) := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) := by fun_prop
  exact hc.measurable.comp (GMCTilings.CadlagPath.measurable_eval t)

lemma right_continuous (p : S12.SidePath) (t : ℝ≥0) :
    ContinuousWithinAt (fun u => S08.vectorEval p u) (Ioi t) t := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) := by fun_prop
  exact hc.continuousAt.comp_continuousWithinAt (p.cadlag.1 t)

/-- An open condition on a closed time interval is tested on countably many times. -/
lemma measurableSet_exists {G : Set (ℝ × ℝ)} (hG : IsOpen G) (a b : ℝ≥0) :
    MeasurableSet {p : S12.SidePath | ∃ u, a ≤ u ∧ u ≤ b ∧ S08.vectorEval p u ∈ G} := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have e : {p : S12.SidePath | ∃ u, a ≤ u ∧ u ≤ b ∧ S08.vectorEval p u ∈ G} =
      ⋃ u ∈ (insert b D) ∩ Icc a b, {p | S08.vectorEval p u ∈ G} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, h1, h2, h3⟩
      rcases h2.eq_or_lt with rfl | h2
      · exact ⟨u, ⟨mem_insert _ _, h1, le_rfl⟩, h3⟩
      · have h4 : ∀ᶠ s in 𝓝[>] u, S08.vectorEval p s ∈ G :=
          (right_continuous p u).eventually (hG.mem_nhds h3)
        obtain ⟨c, hc, h5⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h2).1 h4
        obtain ⟨s, hs, hs'⟩ := hd.exists_between (lt_min hc h2)
        exact ⟨s, ⟨mem_insert_of_mem _ hs, h1.trans hs'.1.le,
          (hs'.2.trans_le (min_le_right _ _)).le⟩, h5 ⟨hs'.1, hs'.2.trans_le (min_le_left _ _)⟩⟩
    · rintro ⟨u, ⟨_, h1, h2⟩, h3⟩; exact ⟨u, h1, h2, h3⟩
  rw [e]
  exact MeasurableSet.biUnion ((hD.insert b).mono inter_subset_left)
    fun u _ => measurable_vectorEval u hG.measurableSet

lemma measurableSet_oscillation {ε δ : ℝ} (h0 : 0 ≤ δ) (z : ℝ × ℝ) :
    MeasurableSet {p : S12.SidePath | S12.bridgeEndOscillation ε δ z p} := by
  have m1 := measurableSet_exists (G := {x | ε < ‖x‖})
    (isOpen_lt continuous_const continuous_norm) 0 δ.toNNReal
  have m2 := measurableSet_exists (G := {x | ε < ‖x - z‖})
    (isOpen_lt continuous_const (by fun_prop)) (1 - δ).toNNReal 1
  refine (m1.union m2).congr ?_
  ext p
  simp only [mem_union, mem_ofPred_eq, S12.bridgeEndOscillation]
  refine or_congr (exists_congr fun u => ?_) (exists_congr fun u => ?_)
  · rw [Real.le_toNNReal_iff_coe_le h0]; simp
  · rw [Real.toNNReal_le_iff_le_coe]; simp

lemma stepPath_eval {t₀ : ℝ≥0} (h : 0 < t₀) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (u : ℝ≥0) :
    (GMCTilings.stepPath t₀ x : S12.SidePath) u = x ⌊u / t₀⌋₊ := by
  unfold GMCTilings.stepPath
  rw [dite_eq_left h]; rfl

lemma eval_unit {n : ℕ} (hn : 0 < n) (P : ℝ) (v : Fin n → S08.RawMove) (u : ℝ≥0) :
    S08.vectorEval (S12.unitWordPath P v) u = P⁻¹ • S08.wordVector v ⌊(u : ℝ) * n⌋₊ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < Real.toNNReal (1 / (n : ℝ)) := Real.toNNReal_pos.2 (by positivity)
  have hf : ⌊u / Real.toNNReal (1 / (n : ℝ))⌋₊ = ⌊(u : ℝ) * n⌋₊ := by
    have e : ((u / Real.toNNReal (1 / (n : ℝ)) : ℝ≥0) : ℝ) = (u : ℝ) * n := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity)]; field_simp
    refine (Nat.floor_eq_iff zero_le).2 ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, e]; exact Nat.floor_le (by positivity)
    · rw [← NNReal.coe_lt_coe, e]; exact Nat.lt_floor_add_one _
  unfold S08.vectorEval S12.unitWordPath
  rw [stepPath_eval h0, hf]
  ext <;> simp [div_eq_inv_mul]

/-- The increments continued by zero. -/
def incr {n : ℕ} (v : Fin n → S08.RawMove) (i : ℕ) : ℝ × ℝ :=
  if h : i < n then S08.rawVector (v ⟨i, h⟩) else 0

lemma wordVector_range {n : ℕ} (v : Fin n → S08.RawMove) {j : ℕ} (hj : j ≤ n) :
    S08.wordVector v j = ∑ i ∈ Finset.range j, incr v i := by
  unfold S08.wordVector
  have e : ∀ i : Fin n, (if i.val < j then S08.rawVector (v i) else 0) =
      (fun k : ℕ => if k < j then incr v k else 0) i := fun i => by
    simp only [incr, i.isLt, dite_true]
  rw [Finset.sum_congr rfl fun i _ => e i,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < j then incr v k else 0) n, ← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

lemma wordVector_prefix {m n : ℕ} (hmn : m ≤ n) (v : Fin n → S08.RawMove) {j : ℕ} (hj : j ≤ m) :
    S08.wordVector (takePrefix hmn v) j = S08.wordVector v j := by
  rw [wordVector_range _ hj, wordVector_range _ (hj.trans hmn)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  unfold incr
  rw [dite_eq_left (by omega : i < m), dite_eq_left (by omega : i < n)]; rfl

lemma wordVector_rev {n : ℕ} (v : Fin n → S08.RawMove) {j : ℕ} (hj : j ≤ n) :
    S08.wordVector (v ∘ Fin.rev) (n - j) = S08.wordVector v n - S08.wordVector v j := by
  unfold S08.wordVector
  rw [← Finset.sum_sub_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  have h1 := i.isLt
  have h2 : (Fin.revPerm i).val = n - 1 - i.val := by simp [Fin.rev]; omega
  rw [h2, ite_eq_left (by omega : n - 1 - i.val < n)]
  change (if i.val < n - j then S08.rawVector (v (Fin.rev i)) else 0) = S08.rawVector (v (Fin.rev i)) - _
  by_cases h3 : i.val < n - j
  · rw [ite_eq_left h3, ite_eq_right (by omega), sub_zero]
  · rw [ite_eq_right h3, ite_eq_left (by omega)]; exact (sub_self _).symm

lemma wordVector_end {n : ℕ} (v : Fin n → S08.RawMove) :
    S08.wordVector v n = (((S12.integerEndpoint v).1 : ℝ), ((S12.integerEndpoint v).2 : ℝ)) := by
  rw [integerEndpoint_fst, integerEndpoint_snd]
  unfold S08.wordVector
  simp only [Fin.is_lt, ite_true]
  ext
  · rw [Prod.fst_sum]
  · rw [Prod.snd_sum]

/-- The prefixes which leave the ball of radius `r`. -/
def escape (m : ℕ) (r : ℝ) : Set (Fin m → S08.RawMove) :=
  {u | ∃ j ≤ m, r < ‖S08.wordVector u j‖}

lemma norm_scaled {P : ℝ} (hP : 0 < P) {ε : ℝ} {x : ℝ × ℝ} (h : ε < ‖P⁻¹ • x‖) : ε * P < ‖x‖ := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hP.le, ← div_eq_inv_mul, lt_div_iff₀ hP] at h
  exact h

/-- Oscillation at one of the ends is an escape of a prefix, of the word or of
the reversed word. -/
lemma oscillation_subset {n : ℕ} (hn : 0 < n) {P ε δ : ℝ} (hP : 0 < P)
    (hm : ⌊δ * n⌋₊ + 1 ≤ n) {v : Fin n → S08.RawMove} {z : S12.IntegerEndpoint}
    (hv : S12.integerEndpoint v = z)
    (ho : S12.bridgeEndOscillation ε δ (S12.scaledEndpoint P z) (S12.unitWordPath P v)) :
    takePrefix hm v ∈ escape (⌊δ * n⌋₊ + 1) (ε * P) ∨
      takePrefix hm (v ∘ Fin.rev) ∈ escape (⌊δ * n⌋₊ + 1) (ε * P) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases ho with ⟨u, h1, h2⟩ | ⟨u, h1, h3, h2⟩
  · left
    rw [eval_unit hn] at h2
    have hj : ⌊(u : ℝ) * n⌋₊ ≤ ⌊δ * n⌋₊ + 1 :=
      (Nat.floor_mono (by gcongr)).trans (Nat.le_succ _)
    exact ⟨_, hj, by rw [wordVector_prefix hm v hj]; exact norm_scaled hP h2⟩
  · right
    rw [eval_unit hn] at h2
    have hj : ⌊(u : ℝ) * n⌋₊ ≤ n := by
      refine Nat.floor_le_of_le ?_
      nlinarith
    have hj2 : n - ⌊(u : ℝ) * n⌋₊ ≤ ⌊δ * n⌋₊ + 1 := by
      have a1 := Nat.lt_floor_add_one ((u : ℝ) * n)
      have a2 := Nat.lt_floor_add_one (δ * n)
      have a3 : (n : ℝ) < ⌊(u : ℝ) * n⌋₊ + ⌊δ * n⌋₊ + 2 := by nlinarith
      have a4 : n < ⌊(u : ℝ) * n⌋₊ + ⌊δ * n⌋₊ + 2 := by exact_mod_cast a3
      omega
    refine ⟨_, hj2, ?_⟩
    rw [wordVector_prefix hm _ hj2, wordVector_rev v hj, norm_sub_rev, wordVector_end, hv]
    refine norm_scaled hP ?_
    have e : S12.scaledEndpoint P z = P⁻¹ • ((z.1 : ℝ), (z.2 : ℝ)) := by
      unfold S12.scaledEndpoint; ext <;> simp [div_eq_inv_mul]
    rw [smul_sub, ← e]; exact h2

end CriticalFK.P33
