import CriticalFK.P75DiskRecursion
import CriticalFK.S03StatementsVolume

/-! U3.peelingKernel from the exact recursion E3.3 alone. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.P74
open CriticalFK.S03

lemma F_pos (hr : E3_3) (p : ℕ) : 0 < F p X :=
  ENNReal.toReal_pos (P75.critical_finite_positive_of_recursion hr p).1.ne'
    (P75.critical_finite_positive_of_recursion hr p).2.1

lemma scale_eq (a b d : ℕ) (h : a + b + 2 = d) (u w z : ℝ) :
    cStar ^ (-2 : ℤ) * (cStar ^ (-(a:ℤ)) * u) * (cStar ^ (-(b:ℤ)) * w) /
      (cStar ^ (-(d:ℤ)) * z) = u * w / z := by
  have hc := P75.cStar_pos.ne'
  subst h
  have : cStar ^ (-((a+b+2 : ℕ):ℤ)) =
      cStar ^ (-2 : ℤ) * cStar ^ (-(a:ℤ)) * cStar ^ (-(b:ℤ)) := by
    rw [← zpow_add₀ hc, ← zpow_add₀ hc]; congr 1; push_cast; ring
  rw [this, show cStar ^ (-2 : ℤ) * (cStar ^ (-(a:ℤ)) * u) * (cStar ^ (-(b:ℤ)) * w) =
    (cStar ^ (-2 : ℤ) * cStar ^ (-(a:ℤ)) * cStar ^ (-(b:ℤ))) * (u*w) by ring]
  exact mul_div_mul_left _ _ (by positivity)

lemma bridge_formula (m i : ℕ) (h : 2*i+2 ≤ m) :
    peelProbability m (.bridge i) =
      (if 2*i+2=m then 1 else 2)*F i X*F (m-i-2) X/F m X := by
  have e := scale_eq i (m-i-2) m (by omega) (F i X) (F (m-i-2) X) (F m X)
  simp only [peelProbability, h, ↓reduceIte, f]
  rw [show ∀ t : ℝ, cStar ^ (-2 : ℤ) * t * (cStar ^ (-(i:ℤ)) * F i X) *
      (cStar ^ (-((m-i-2 : ℕ):ℤ)) * F (m-i-2) X) / (cStar ^ (-(m:ℤ)) * F m X) =
      t * (cStar ^ (-2 : ℤ) * (cStar ^ (-(i:ℤ)) * F i X) *
      (cStar ^ (-((m-i-2 : ℕ):ℤ)) * F (m-i-2) X) / (cStar ^ (-(m:ℤ)) * F m X)) by
      intro t; ring, e]
  ring

lemma face_formula (m k : ℕ) (h : 1 ≤ m) :
    peelProbability m (.face k) = g (k+1) X*F (m+k-1) X/F m X := by
  have hc := P75.cStar_pos.ne'
  simp only [peelProbability, f, gTilde]
  have : cStar ^ (-(m:ℤ)) =
      cStar ^ (-2 : ℤ) * cStar ^ (k+1) * cStar ^ (-((m+k-1 : ℕ):ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ hc, ← zpow_add₀ hc]; congr 1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [this, show cStar ^ (-2 : ℤ) * (cStar ^ (k+1) * g (k+1) X) *
      (cStar ^ (-((m+k-1 : ℕ):ℤ)) * F (m+k-1) X) =
    (cStar ^ (-2 : ℤ) * cStar ^ (k+1) * cStar ^ (-((m+k-1 : ℕ):ℤ))) *
      (g (k+1) X * F (m+k-1) X) by ring]
  exact mul_div_mul_left _ _ (by positivity)

lemma f_nonneg (p : ℕ) : 0 ≤ f p :=
  mul_nonneg (zpow_nonneg P75.cStar_pos.le _) (P75.F_nonneg _ _)
lemma gTilde_nonneg (p : ℕ) : 0 ≤ gTilde p :=
  mul_nonneg (pow_nonneg P75.cStar_pos.le _) (P75.g_nonneg _ _)

lemma peel_nonneg (m : ℕ) (e : PeelCase) : 0 ≤ peelProbability m e := by
  have hc : (0:ℝ) ≤ cStar ^ (-2 : ℤ) := zpow_nonneg P75.cStar_pos.le _
  cases e with
  | bridge i =>
    simp only [peelProbability]
    split_ifs
    · have := f_nonneg i; have := f_nonneg (m-i-2); have := f_nonneg m; positivity
    · have := f_nonneg i; have := f_nonneg (m-i-2); have := f_nonneg m; positivity
    · exact le_rfl
  | face k =>
    have := gTilde_nonneg (k+1); have := f_nonneg (m+k-1); have := f_nonneg m
    simp only [peelProbability]; positivity

/-- Cases are two copies of the naturals. -/
def caseEquiv : ℕ ⊕ ℕ ≃ PeelCase where
  toFun := Sum.elim .bridge .face
  invFun e := match e with | .bridge i => .inl i | .face k => .inr k
  left_inv := by rintro (i | k) <;> rfl
  right_inv := by rintro (i | k) <;> rfl

/-- Folding the ordered pair of children onto the smaller first child. -/
lemma fold_sum (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), a i * a (n-i) =
      ∑ i ∈ (Finset.range (n+1)).filter (fun i => 2*i ≤ n),
        (if 2*i = n then 1 else 2) * a i * a (n-i) := by
  have h1 := Finset.sum_filter_add_sum_filter_not (Finset.range (n+1))
    (fun i => 2*i ≤ n) (fun i => a i * a (n-i))
  have h2 : ∑ i ∈ (Finset.range (n+1)).filter (fun i => ¬ 2*i ≤ n), a i * a (n-i) =
      ∑ i ∈ (Finset.range (n+1)).filter (fun i => 2*i < n), a i * a (n-i) := by
    apply Finset.sum_nbij' (fun i => n-i) (fun i => n-i)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at *; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at *; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at *; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at *; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [show n-(n-i) = i by omega, mul_comm]
  have h3 : ∑ i ∈ (Finset.range (n+1)).filter (fun i => 2*i < n), a i * a (n-i) =
      ∑ i ∈ (Finset.range (n+1)).filter (fun i => 2*i ≤ n),
        if 2*i < n then a i * a (n-i) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_filter]
    apply Finset.sum_congr _ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← h1, h2, h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  by_cases h : 2*i = n
  · simp [h]
  · rw [ite_eq_left (by omega), ite_eq_right h]; ring

lemma face_hasSum (hr : E3_3) (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun k : ℕ => g (k+1) X * F (m+k-1) X)
      (∑' k : ℕ, g (k+1) X * F (m+k-1) X) := by
  apply Summable.hasSum
  have he := hr.1 m hm X P75.X_pos.le
  have ht : (∑' k : ℕ, gasketWeight (k+1) X * diskPartition (m+k-1) X) ≠ ⊤ :=
    ne_top_of_le_ne_top (P75.critical_finite_positive_of_recursion hr m).2.1
      (he ▸ le_add_self)
  simpa [g, F, ENNReal.toReal_mul] using ENNReal.summable_toReal ht

lemma bridge_hasSum (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun i => peelProbability m (.bridge i))
      ((∑ i ∈ Finset.range (m-1), F i X * F (m-2-i) X) / F m X) := by
  by_cases h1 : m = 1
  · subst h1
    have : (fun i => peelProbability 1 (.bridge i)) = fun _ => 0 := by
      funext i; simp [peelProbability]
    rw [this]; simp
  obtain ⟨n, rfl⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
  have hs := fold_sum (fun i => F i X) n
  simp only [show n+2-1 = n+1 by omega, show n+2-2 = n by omega]
  rw [hs, Finset.sum_div]
  have hz : ∀ i ∉ (Finset.range (n+1)).filter (fun i => 2*i ≤ n),
      peelProbability (n+2) (.bridge i) = 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hi
    have : ¬ 2*i+2 ≤ n+2 := by intro h; exact hi (by omega) (by omega)
    simp [peelProbability, this]
  have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) hz
  convert this using 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  rw [bridge_formula (n+2) i (by omega), show n+2-i-2 = n-i by omega]
  simp only [show (2*i+2 = n+2) = (2*i = n) from propext (by omega)]

theorem peel_hasSum (hr : E3_3) (m : ℕ) (hm : 1 ≤ m) :
    HasSum (peelProbability m) 1 := by
  rw [← caseEquiv.hasSum_iff]
  have hf : HasSum (fun k => peelProbability m (.face k))
      ((∑' k : ℕ, g (k+1) X * F (m+k-1) X) / F m X) := by
    have := (face_hasSum hr m hm).div_const (F m X)
    simpa only [face_formula m _ hm] using this
  have := HasSum.sum (f := peelProbability m ∘ caseEquiv) (bridge_hasSum m hm) hf
  convert this using 1
  rw [← add_div, ← hr.2 m hm X P75.X_pos.le le_rfl, div_self (F_pos hr m).ne']

/-- Sums over retained perimeters are sums over cases. -/
theorem kernel_tsum (m : ℕ) (H : ℕ → ℝ≥0∞) :
    (∑' j, perimeterKernel m j * H j) =
      ∑' e, ENNReal.ofReal (peelProbability m e) * H (retainedPerimeter m e) := by
  simp only [perimeterKernel, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro e
  rw [tsum_eq_single (retainedPerimeter m e)]
  · simp
  · intro j hj; simp [hj.symm]

/-- U3.peelingKernel from E3.3. -/
theorem U3_peelingKernel_of (hr : CriticalFK.S03.E3_3) :
    CriticalFK.S03.U3_peelingKernel := by
  refine ⟨fun m hm => ⟨peel_nonneg m, peel_hasSum hr m hm, ?_⟩, bridge_formula,
    face_formula⟩
  have h := kernel_tsum m (fun _ => 1)
  simp only [mul_one] at h
  rw [h, ← ENNReal.ofReal_tsum_of_nonneg (peel_nonneg m) (peel_hasSum hr m hm).summable,
    (peel_hasSum hr m hm).tsum_eq, ENNReal.ofReal_one]

end CriticalFK.P74
#print axioms CriticalFK.P74.U3_peelingKernel_of
