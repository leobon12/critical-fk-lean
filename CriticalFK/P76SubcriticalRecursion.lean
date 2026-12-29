import CriticalFK.F10DiskFixedPoint

/-! Subcritical finite-depth recursion and uniqueness below total mass two. -/
noncomputable section
open scoped ENNReal BigOperators

namespace CriticalFK.P76
open F10

/-- The perimeter scale is `1 / (2*x)` and the activity parameter is `(x/X)^2`. -/
def parameterStep (t : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (p : ℕ) : ℝ≥0∞ :=
  if p = 0 then 1 else t * diskStep f p

def parameterApprox (t : ℝ≥0∞) : ℕ → ℕ → ℝ≥0∞
  | 0, p => if p = 0 then 1 else 0
  | n + 1, p => parameterStep t (parameterApprox t n) p

def parameterCoeff (t : ℝ≥0∞) (p : ℕ) : ℝ≥0∞ :=
  ⨆ n, parameterApprox t n p

lemma parameterStep_mono (t : ℝ≥0∞) {f g : ℕ → ℝ≥0∞} (h : f ≤ g) :
    parameterStep t f ≤ parameterStep t g := by
  intro p
  simp only [parameterStep]
  split_ifs
  · rfl
  · exact mul_le_mul le_rfl (diskStep_mono h p) zero_le zero_le

lemma parameterApprox_zero (t : ℝ≥0∞) (n : ℕ) : parameterApprox t n 0 = 1 := by
  cases n <;> simp [parameterApprox, parameterStep]

lemma parameterApprox_mono (t : ℝ≥0∞) : Monotone (parameterApprox t) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    intro p
    by_cases hp : p = 0
    · subst p; simp [parameterApprox_zero]
    · simp [parameterApprox, hp]
  | succ n ih => exact parameterStep_mono t ih

lemma parameterStep_iSup (t : ℝ≥0∞) (f : ℕ → ℕ → ℝ≥0∞)
    (hf : Monotone f) (p : ℕ) :
    parameterStep t (fun j => ⨆ n, f n j) p = ⨆ n, parameterStep t (f n) p := by
  by_cases hp : p = 0
  · subst p; simp [parameterStep]
  simp only [parameterStep, hp, ↓reduceIte]
  rw [diskStep_iSup f hf p, ENNReal.mul_iSup]

theorem parameterCoeff_fixed (t : ℝ≥0∞) :
    parameterStep t (parameterCoeff t) = parameterCoeff t := by
  funext p
  change parameterStep t (fun j => ⨆ n, parameterApprox t n j) p =
    ⨆ n, parameterApprox t n p
  rw [parameterStep_iSup t _ (parameterApprox_mono t)]
  change (⨆ n, parameterApprox t (n + 1) p) = ⨆ n, parameterApprox t n p
  apply le_antisymm
  · exact iSup_le fun n => le_iSup (fun n => parameterApprox t n p) (n + 1)
  · exact iSup_le fun n => (parameterApprox_mono t (Nat.le_succ n) p).trans
      (le_iSup (fun n => parameterApprox t (n + 1) p) n)

theorem parameterCoeff_le_prefixed {t : ℝ≥0∞} {f : ℕ → ℝ≥0∞}
    (hf : parameterStep t f ≤ f) : parameterCoeff t ≤ f := by
  have h (n : ℕ) : parameterApprox t n ≤ f := by
    induction n with
    | zero =>
      intro p
      by_cases hp : p = 0
      · subst p
        simpa [parameterApprox, parameterStep] using hf 0
      · simp [parameterApprox, hp]
    | succ n ih => exact (parameterStep_mono t ih).trans hf
  exact fun p => iSup_le fun n => h n p

theorem parameterCoeff_le_critical {t : ℝ≥0∞} (ht : t ≤ 1) :
    parameterCoeff t ≤ diskCoeff := by
  apply parameterCoeff_le_prefixed
  intro p
  by_cases hp : p = 0
  · subst p; simp [parameterStep, diskCoeff_zero]
  simp only [parameterStep, hp, ↓reduceIte, diskCoeff_fixed]
  simpa using mul_le_mul ht (le_refl (diskCoeff p)) zero_le zero_le

theorem parameterCoeff_mass_le_two {t : ℝ≥0∞} (ht : t ≤ 1) :
    (∑' p, parameterCoeff t p) ≤ 2 := by
  rw [← diskCoeff_sum]
  exact ENNReal.tsum_le_tsum (parameterCoeff_le_critical ht)

lemma diskStep_tail_sum (f : ℕ → ℝ≥0∞) :
    (∑' p, diskStep f (p+1)) = (1/4) * ((∑' p, f p) * (∑' p, f p)) := by
  have h := diskStep_sum f
  rw [tsum_eq_zero_add' ENNReal.summable] at h
  rw [show diskStep f 0 = 1 by simp [diskStep]] at h
  exact (ENNReal.add_left_inj (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).mp
    (by simpa only [add_comm] using h)

theorem parameterStep_sum (t : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    (∑' p, parameterStep t f p) =
      1 + (t/4) * ((∑' p, f p) * (∑' p, f p)) := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [parameterStep, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, ENNReal.tsum_mul_left, diskStep_tail_sum]
  simp only [div_eq_mul_inv]
  ring

lemma parameter_fixed_mass {t : ℝ≥0∞} {f : ℕ → ℝ≥0∞}
    (hf : parameterStep t f = f) :
    (∑' p, f p) = 1 + (t/4) * ((∑' p, f p) * (∑' p, f p)) := by
  rw [← parameterStep_sum, hf]

/-- The small root of the total-mass equation is unique on `[0,2]`. -/
lemma subcritical_mass_unique {t a b : ℝ≥0∞} (ht : t < 1) (ha : a ≤ 2) (hb : b ≤ 2)
    (hae : a = 1 + (t/4) * (a*a)) (hbe : b = 1 + (t/4) * (b*b)) : a = b := by
  have ht' : t ≠ ⊤ := ne_top_of_lt ht
  have ha' : a ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) ha
  have hb' : b ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hb
  have hta : t.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal ht' (by norm_num)).mpr ht
  have har : a.toReal ≤ 2 := by
    simpa using (ENNReal.toReal_le_toReal ha' (by norm_num)).mpr ha
  have hbr : b.toReal ≤ 2 := by
    simpa using (ENNReal.toReal_le_toReal hb' (by norm_num)).mpr hb
  have hae' := congrArg ENNReal.toReal hae
  have hbe' := congrArg ENNReal.toReal hbe
  have hma : t/4*(a*a) ≠ ⊤ := by finiteness
  have hmb : t/4*(b*b) ≠ ⊤ := by finiteness
  rw [ENNReal.toReal_add (by norm_num) hma] at hae'
  rw [ENNReal.toReal_add (by norm_num) hmb] at hbe'
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_ofNat] at hae' hbe'
  have hf : (a.toReal - b.toReal) *
      (1 - t.toReal/4*(a.toReal+b.toReal)) = 0 := by nlinarith [hae', hbe']
  have hpos : 0 < 1 - t.toReal/4*(a.toReal+b.toReal) := by
    have ht0 := ENNReal.toReal_nonneg (a := t)
    nlinarith
  have he : a.toReal = b.toReal := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hpos.ne')
  exact le_antisymm ((ENNReal.toReal_le_toReal ha' hb').mp he.le)
    ((ENNReal.toReal_le_toReal hb' ha').mp he.ge)

/-- No map-minimality assumption is needed once the total mass is at most two. -/
theorem parameterCoeff_unique {t : ℝ≥0∞} (ht : t < 1) {f : ℕ → ℝ≥0∞}
    (hf : parameterStep t f = f) (hmass : (∑' p, f p) ≤ 2) : f = parameterCoeff t := by
  have hle := parameterCoeff_le_prefixed (le_of_eq hf)
  have hmass' := parameterCoeff_mass_le_two ht.le
  have he := subcritical_mass_unique ht hmass hmass'
    (parameter_fixed_mass hf) (parameter_fixed_mass (parameterCoeff_fixed t))
  funext p
  apply le_antisymm _ (hle p)
  by_contra h
  have hlt : parameterCoeff t p < f p := lt_of_not_ge h
  have hs := ENNReal.tsum_lt_tsum (ne_top_of_le_ne_top (by norm_num) hmass') hle hlt
  rw [he] at hs
  exact lt_irrefl _ hs

end CriticalFK.P76
