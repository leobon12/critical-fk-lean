import CriticalFK.P83Series

/-! One peeling step for the moduli of the characteristic functions, with the residual
filling factor kept, and its iteration up to a stopping level. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace CriticalFK.P83
open CriticalFK.S03

lemma cStar_pos : 0 < cStar := by
  change 0 < Real.sqrt 8
  positivity

/-- Folding the ordered bridge children onto the larger child. -/
lemma fold_bridge (a : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range (m-1), a i * a (m-2-i) =
      ∑ i ∈ Finset.range m,
        if 2*i+2 ≤ m then (if 2*i+2 = m then (1:ℝ) else 2) * a i * a (m-i-2) else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
  rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
  simp only [Nat.add_sub_cancel]
  have hA : ∑ i ∈ Finset.range n, (if n+1 < 2*i+2 then a i * a (n+1-2-i) else 0) =
      ∑ i ∈ Finset.range n, (if 2*i+2 < n+1 then a i * a (n+1-2-i) else 0) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    have e1 : n+1-2-(n-1-i) = i := by omega
    have e2 : n+1-2-i = n-1-i := by omega
    rw [e1, e2]
    by_cases h : 2*i+2 < n+1
    · rw [ite_eq_left (by omega), ite_eq_left h, mul_comm]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  have h1 : ∑ i ∈ Finset.range n, a i * a (n+1-2-i) =
      ∑ i ∈ Finset.range n, ((if 2*i+2 < n+1 then a i * a (n+1-2-i) else 0) +
        (if 2*i+2 = n+1 then a i * a (n+1-2-i) else 0) +
        (if n+1 < 2*i+2 then a i * a (n+1-2-i) else 0)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (2*i+2) (n+1) with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, hA, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : n+1-i-2 = n+1-2-i := by omega
  rw [e]
  rcases lt_trichotomy (2*i+2) (n+1) with h | h | h
  · simp [h, h.ne, h.le]; ring
  · simp [h]
  · simp [h.ne', h.not_gt, h.not_ge]

lemma peel_bridge (m i : ℕ) : peelProbability m (.bridge i) =
    if 2*i+2 ≤ m then (if 2*i+2 = m then (1:ℝ) else 2) * F i X * F (m-i-2) X / F m X else 0 := by
  simp only [peelProbability]
  by_cases h : 2*i+2 ≤ m
  swap
  · simp [h]
  · rw [ite_eq_left h, ite_eq_left h]
    have hc := cStar_pos.ne'
    have e : cStar^(-((m-i-2:ℕ):ℤ)) = cStar^(-(m:ℤ)) * cStar^(i:ℤ) * cStar^(2:ℤ) := by
      rw [← zpow_add₀ hc, ← zpow_add₀ hc]; congr 1; omega
    unfold f
    rw [e, zpow_neg, zpow_neg, zpow_neg]
    have h1 := zpow_ne_zero (m:ℤ) hc
    have h2 := zpow_ne_zero (i:ℤ) hc
    have h3 := zpow_ne_zero (2:ℤ) hc
    field_simp

lemma peel_face {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : peelProbability m (.face k) =
    g (k+1) X * F (m+k-1) X / F m X := by
  have hc := cStar_pos.ne'
  have e : cStar^(-((m+k-1:ℕ):ℤ)) = cStar^(-(m:ℤ)) * (cStar^(k+1))⁻¹ * cStar^(2:ℤ) := by
    rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hc, ← zpow_add₀ hc]; congr 1; omega
  simp only [peelProbability, gTilde, f]
  rw [e, zpow_neg, zpow_neg]
  have h1 := zpow_ne_zero (m:ℤ) hc
  have h2 := pow_ne_zero (k+1) hc
  have h3 := zpow_ne_zero (2:ℤ) hc
  field_simp

def caseEquiv : ℕ ⊕ ℕ ≃ PeelCase where
  toFun := Sum.elim .bridge .face
  invFun e := match e with | .bridge i => .inl i | .face k => .inr k
  left_inv := by rintro (a | a) <;> rfl
  right_inv := by rintro (a | a) <;> rfl

lemma hasSum_case {φ : PeelCase → ℝ} {a b : ℝ} (ha : HasSum (fun i => φ (.bridge i)) a)
    (hb : HasSum (fun k => φ (.face k)) b) : HasSum φ (a+b) := by
  rw [← caseEquiv.hasSum_iff]
  exact HasSum.sum (f := φ ∘ caseEquiv) ha hb

/-- Factor of the case itself: the swallowed filling, and one at a face. -/
def caseFactor (u : ℕ → ℝ) : PeelCase → ℝ
  | .bridge i => u i
  | .face _ => 1

variable (hfin : ∀ p : ℕ, 0 < diskPartition p X ∧ diskPartition p X ≠ ⊤)
include hfin

omit hfin in
lemma F_nonneg (p : ℕ) (x : ℝ) : 0 ≤ F p x := ENNReal.toReal_nonneg

omit hfin in
lemma g_nonneg (p : ℕ) (x : ℝ) : 0 ≤ g p x := ENNReal.toReal_nonneg

omit hfin in
lemma peel_nonneg (m : ℕ) (hm : 1 ≤ m) (e : PeelCase) : 0 ≤ peelProbability m e := by
  cases e with
  | bridge i =>
    rw [peel_bridge]
    have := F_nonneg i X; have := F_nonneg (m-i-2) X; have := F_nonneg m X
    split_ifs <;> positivity
  | face k =>
    rw [peel_face hm]
    exact div_nonneg (mul_nonneg (g_nonneg _ _) (F_nonneg _ _)) (F_nonneg _ _)

/-- The case sum, with weights, in terms of the recursion (3.3). -/
lemma case_hasSum (h33 : E3_3) {m : ℕ} (hm : 1 ≤ m) (u : ℕ → ℝ) (h0 : ∀ i, 0 ≤ u i)
    (h1 : ∀ i, u i ≤ 1) :
    HasSum (fun e => peelProbability m e * (caseFactor u e * u (retainedPerimeter m e)))
      ((∑ i ∈ Finset.range (m-1), (F i X * u i) * (F (m-2-i) X * u (m-2-i))) / F m X +
        (∑' j : ℕ, g (j+1) X * F (m+j-1) X * u (m+j-1)) / F m X) := by
  apply hasSum_case
  · rw [fold_bridge (fun i => F i X * u i) hm, Finset.sum_div]
    have key : ∀ s : ℝ, ∀ φ : ℕ → ℝ, s = ∑ i ∈ Finset.range m, φ i →
        (∀ i ∉ Finset.range m, φ i = 0) → HasSum φ s := fun s φ h h' =>
      h ▸ hasSum_sum_of_ne_finset_zero h'
    apply key
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [peel_bridge, caseFactor, retainedPerimeter]
      split_ifs <;> ring
    · intro i hi
      have : ¬ (2*i+2 ≤ m) := by simp at hi; omega
      simp [peel_bridge, this]
  · have hs : Summable (fun j : ℕ => g (j+1) X * F (m+j-1) X * u (m+j-1)) :=
      (face_summable hfin h33 hm).of_nonneg_of_le
        (fun j => mul_nonneg (mul_nonneg (g_nonneg _ _) (F_nonneg _ _)) (h0 _))
        (fun j => mul_le_of_le_one_right (mul_nonneg (g_nonneg _ _) (F_nonneg _ _)) (h1 _))
    refine (hs.hasSum.div_const (F m X)).congr_fun fun k => ?_
    simp only [peel_face hm, caseFactor, retainedPerimeter]
    ring

lemma peel_hasSum (h33 : E3_3) {m : ℕ} (hm : 1 ≤ m) : HasSum (peelProbability m) 1 := by
  have h := case_hasSum hfin h33 hm (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  have e : ∀ e, caseFactor (fun _ => 1) e = 1 := by rintro (i | i) <;> rfl
  simp only [e, mul_one] at h
  rwa [← add_div, ← h33.2 m hm X X_pos.le le_rfl, div_self (F_pos hfin m).ne'] at h

/-- The recursion for normalized moduli. -/
lemma modulus_step (h33 : E3_3) {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ X) (u : ℕ → ℝ)
    (hu : ∀ p, u p = ‖cdisk p z‖ / F p X) :
    u m ≤ ∑' e, peelProbability m e * (caseFactor u e * u (retainedPerimeter m e)) := by
  have hz' : z ∈ Metric.closedBall (0:ℂ) X := by simpa using hz
  have h0 : ∀ i, 0 ≤ u i := fun i => by
    rw [hu]; exact div_nonneg (norm_nonneg _) (F_nonneg _ _)
  have h1 : ∀ i, u i ≤ 1 := fun i => by
    rw [hu]; exact div_le_one_of_le₀ ((good_cdisk hfin i).bound z hz') (F_nonneg _ _)
  have hn : ∀ i, ‖cdisk i z‖ = F i X * u i := fun i => by
    rw [hu]; field_simp [(F_pos hfin i).ne']
  rw [(case_hasSum hfin h33 hm u h0 h1).tsum_eq, ← add_div, hu m]
  apply div_le_div_of_nonneg_right _ (F_nonneg _ _)
  rw [complex_recursion hfin h33 hm hz]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, hn, hn]
  · have hs : Summable (fun j : ℕ => g (j+1) X * F (m+j-1) X * u (m+j-1)) :=
      (face_summable hfin h33 hm).of_nonneg_of_le
        (fun j => mul_nonneg (mul_nonneg (g_nonneg _ _) (F_nonneg _ _)) (h0 _))
        (fun j => mul_le_of_le_one_right (mul_nonneg (g_nonneg _ _) (F_nonneg _ _)) (h1 _))
    refine tsum_of_norm_bounded hs.hasSum fun j => ?_
    rw [norm_mul, hn, mul_assoc]
    exact mul_le_mul_of_nonneg_right ((good_cring hfin h33 j).bound z hz')
      (mul_nonneg (F_nonneg _ _) (h0 _))

/-- The mean case factor is at most one minus the mass of contracting bridges. -/
lemma case_factor_sum (h33 : E3_3) {m : ℕ} (hm : 1 ≤ m) (u : ℕ → ℝ) (h0 : ∀ i, 0 ≤ u i)
    (h1 : ∀ i, u i ≤ 1) (S : Finset ℕ) {b : ℝ} (hb : ∀ i ∈ S, u i ≤ 1-b) :
    Summable (fun e => peelProbability m e * caseFactor u e) ∧
    ∑' e, peelProbability m e * caseFactor u e ≤
      1 - b * ∑ i ∈ S, peelProbability m (.bridge i) := by
  have hQ := peel_hasSum hfin h33 hm
  have hf0 : ∀ e, 0 ≤ caseFactor u e := by rintro (i | i) <;> simp [caseFactor, h0]
  have hf1 : ∀ e, caseFactor u e ≤ 1 := by rintro (i | i) <;> simp [caseFactor, h1]
  have hs : Summable (fun e => peelProbability m e * caseFactor u e) :=
    hQ.summable.of_nonneg_of_le (fun e => mul_nonneg (peel_nonneg m hm e) (hf0 e))
      (fun e => mul_le_of_le_one_right (peel_nonneg m hm e) (hf1 e))
  refine ⟨hs, ?_⟩
  have hd := hQ.sub hs.hasSum
  have hinj : Function.Injective PeelCase.bridge := fun a b h => by injection h
  have hle := sum_le_hasSum (S.map ⟨PeelCase.bridge, hinj⟩) (fun e _ => by
    have := mul_le_of_le_one_right (peel_nonneg m hm e) (hf1 e)
    exact sub_nonneg.mpr this) hd
  rw [Finset.sum_map] at hle
  have : b * ∑ i ∈ S, peelProbability m (.bridge i) ≤ ∑ i ∈ S,
      (peelProbability m (.bridge i) - peelProbability m (.bridge i) * caseFactor u (.bridge i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have := mul_le_mul_of_nonneg_left (hb i hi) (peel_nonneg m hm (.bridge i))
    simp only [caseFactor]
    linarith
  simp only [Function.Embedding.coeFn_mk] at hle
  linarith

/-- Stopped contraction: at most `T` steps above level `s`, each with mean factor `κ`. -/
theorem stopped_bound (h33 : E3_3) {z : ℂ} (hz : ‖z‖ ≤ X) (u : ℕ → ℝ)
    (hu : ∀ p, u p = ‖cdisk p z‖ / F p X) {s κ : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ)
    (h : ∀ m : ℕ, s ≤ m → Summable (fun e => peelProbability m e * caseFactor u e) ∧
      ∑' e, peelProbability m e * caseFactor u e ≤ κ) :
    ∀ (T m : ℕ), ENNReal.ofReal (u m) ≤ hittingMass s T m + ENNReal.ofReal (κ^T) := by
  have hz' : z ∈ Metric.closedBall (0:ℂ) X := by simpa using hz
  have h0 : ∀ i, 0 ≤ u i := fun i => by
    rw [hu]; exact div_nonneg (norm_nonneg _) (F_nonneg _ _)
  have h1 : ∀ i, u i ≤ 1 := fun i => by
    rw [hu]; exact div_le_one_of_le₀ ((good_cdisk hfin i).bound z hz') (F_nonneg _ _)
  have hf0 : ∀ e, 0 ≤ caseFactor u e := by rintro (i | i) <;> simp [caseFactor, h0]
  have hf1 : ∀ e, caseFactor u e ≤ 1 := by rintro (i | i) <;> simp [caseFactor, h1]
  have hu1 : ∀ m, ENNReal.ofReal (u m) ≤ 1 := fun m => by simpa using h1 m
  intro T
  induction T with
  | zero => intro m; simpa using (hu1 m).trans le_add_self
  | succ T ih =>
    intro m
    unfold hittingMass
    split_ifs with hm
    · exact (hu1 m).trans le_self_add
    · push Not at hm
      have hm1 : 1 ≤ m := by
        have : (0:ℝ) < m := hs.trans_le hm
        exact_mod_cast this
      have hq := peel_nonneg m hm1
      have hstep := modulus_step hfin h33 hm1 hz u hu
      calc ENNReal.ofReal (u m)
          ≤ ENNReal.ofReal (∑' e, peelProbability m e *
              (caseFactor u e * u (retainedPerimeter m e))) := ENNReal.ofReal_le_ofReal hstep
        _ = ∑' e, ENNReal.ofReal (peelProbability m e *
              (caseFactor u e * u (retainedPerimeter m e))) :=
            ENNReal.ofReal_tsum_of_nonneg
              (fun e => mul_nonneg (hq e) (mul_nonneg (hf0 e) (h0 _)))
              (case_hasSum hfin h33 hm1 u h0 h1).summable
        _ ≤ ∑' e, (ENNReal.ofReal (peelProbability m e) *
              hittingMass s T (retainedPerimeter m e) +
              ENNReal.ofReal (peelProbability m e * caseFactor u e) * ENNReal.ofReal (κ^T)) := by
            refine ENNReal.tsum_le_tsum fun e => ?_
            rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (hq e) (hf0 e))]
            refine (mul_le_mul_right (ih (retainedPerimeter m e)) _).trans ?_
            rw [mul_add]
            gcongr
            exact mul_le_of_le_one_right (hq e) (hf1 e)
        _ = ∑' j : ℕ, perimeterKernel m j * hittingMass s T j +
              ENNReal.ofReal (∑' e, peelProbability m e * caseFactor u e) *
                ENNReal.ofReal (κ^T) := by
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right,
              ENNReal.ofReal_tsum_of_nonneg (fun e => mul_nonneg (hq e) (hf0 e)) (h m hm).1]
            congr 1
            simp only [perimeterKernel, ← ENNReal.tsum_mul_right]
            rw [ENNReal.tsum_comm]
            refine tsum_congr fun e => ?_
            rw [tsum_eq_single (retainedPerimeter m e)]
            · simp
            · intro j hj; simp [hj.symm]
        _ ≤ _ := by
            gcongr
            rw [← ENNReal.ofReal_mul' (pow_nonneg hκ T), pow_succ']
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (h m hm).2 (pow_nonneg hκ T))

end CriticalFK.P83
