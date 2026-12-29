import CriticalFK.P76KernelIntegral

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators

namespace CriticalFK.P76

def normalizedMoment (a b q : ℝ) (ρ : ℝ → ℝ) (p : ℕ) : ℝ :=
  ∫ y in Icc a b, (y/q)^p*ρ y

lemma normalizedMoment_eq (a b q : ℝ) (ρ : ℝ → ℝ) (p : ℕ) :
    normalizedMoment a b q ρ p = (∫ y in Icc a b, y^p*ρ y)/q^p := by
  unfold normalizedMoment
  simp only [div_pow, div_mul_eq_mul_div, integral_div]

lemma normalizedMoment_clamp {a b : ℝ} (hab : a ≤ b) (q : ℝ) (ρ : ℝ → ℝ) (p : ℕ) :
    weightedMoment (volume.restrict (Icc a b)) (fun y => clampInterval a b y/q) ρ p =
      normalizedMoment a b q ρ p := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  dsimp
  rw [clampInterval_eq hy]

lemma normalized_coordinate_bound {a b q : ℝ} (hab : a ≤ b) (ha : |a| ≤ b)
    (hq : 0 < q) (y : ℝ) : |clampInterval a b y/q| ≤ b/q := by
  have hy := clampInterval_mem hab y
  rw [abs_div, abs_of_pos hq]
  apply div_le_div_of_nonneg_right _ hq.le
  apply abs_le.mpr
  exact ⟨(abs_le.mp ha).1.trans hy.1, hy.2⟩

lemma reflectedMoment_scale {a b q : ℝ} (hab : a ≤ b) (hbq : b < q) (hq : 0 < q)
    (ρ : ℝ → ℝ) (p : ℕ) :
    (∫ z : ℝ × ℝ, z.1^p*ρ z.1*(ρ z.2/(2*q-z.1-z.2))
      ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))/q^(p+1) =
    (∫ z : ℝ × ℝ,
      ((clampInterval a b z.1/q)^p*ρ z.1*ρ z.2)/
        (2-clampInterval a b z.1/q-clampInterval a b z.2/q)
      ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)))/q^2 := by
  rw [← integral_div, ← integral_div, Measure.prod_restrict]
  apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro z hz
  dsimp
  rw [clampInterval_eq hz.1, clampInterval_eq hz.2]
  have hd : 2*q-z.1-z.2 ≠ 0 := ne_of_gt (by linarith [hz.1.2, hz.2.2])
  have hd' : 2-z.1/q-z.2/q ≠ 0 := by
    have he : 2-z.1/q-z.2/q = (2*q-z.1-z.2)/q := by field_simp
    rw [he]
    exact div_ne_zero hd hq.ne'
  rw [div_pow, pow_succ]
  field_simp [hq.ne', hd, hd']
  <;> ring

theorem reflectedMoment_series {a b q M : ℝ} {ρ : ℝ → ℝ}
    (hab : a ≤ b) (ha : |a| ≤ b) (hbq : b < q) (hq : 0 < q)
    (hρ : Measurable ρ) (hM : ∀ y, ‖ρ y‖ ≤ M) (p : ℕ) :
    HasSum (fun z : ℕ × ℕ => (F10.nbKernel z.1 z.2 : ℝ)*
      normalizedMoment a b q ρ (p+z.1)*normalizedMoment a b q ρ z.2)
      (∫ z : ℝ × ℝ,
        ((clampInterval a b z.1/q)^p*ρ z.1*ρ z.2)/
          (2-clampInterval a b z.1/q-clampInterval a b z.2/q)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
  have hb : 0 ≤ b := (abs_nonneg a).trans ha
  have hu : Measurable (fun y => clampInterval a b y/q) := by
    unfold clampInterval
    fun_prop
  have h := hasSum_reflected_moments (volume.restrict (Icc a b)) hu hρ
    (div_nonneg hb hq.le) ((div_lt_one hq).mpr hbq)
    (normalized_coordinate_bound hab ha hq) hM p
  simpa only [normalizedMoment_clamp hab] using h

lemma normalized_bridge_scale {q : ℝ} (hq : q ≠ 0) (f : ℕ → ℝ) {p i : ℕ}
    (hi : i < p) :
    (f i*f (p-1-i))/q^(p+1) = (1/q^2)*((f i/q^i)*(f (p-1-i)/q^(p-1-i))) := by
  have he : q^(p+1) = q^2*(q^i*q^(p-1-i)) := by
    simp only [← pow_add]
    congr 1
    omega
  rw [he]
  field_simp

/-- The normalized analytic moments satisfy the same numerical recursion as disks. -/
theorem normalized_resolvent_recursion {a b q C M : ℝ} {ρ : ℝ → ℝ}
    (hab : a < b) (ha : |a| ≤ b) (hbq : b < q) (hq : 0 < q)
    (hρ : Continuous ρ) (hs : Function.support ρ ⊆ Ioo a b)
    (hM : ∀ w, ‖ρ w‖ ≤ M) (hC : 0 ≤ C)
    (hh : ∀ v w, |ρ v-ρ w| ≤ C*sqrt |v-w|)
    (hPV : ∀ y ∈ Ioo a b, Tendsto (splitResolvent a b q ρ y) (𝓝[>] 0) (𝓝 (y/2)))
    (p : ℕ) :
    normalizedMoment a b q ρ (p+1) =
      (1/q^2)*(∑ i ∈ Finset.range p, normalizedMoment a b q ρ i*
        normalizedMoment a b q ρ (p-1-i)) +
      (2/q^2)*(∑' k, ∑' l, (F10.nbKernel k l : ℝ)*
        normalizedMoment a b q ρ (p+k)*normalizedMoment a b q ρ l) := by
  have h := congrArg (fun z : ℝ => z/q^(p+1))
    (resolvent_moment_integral hab hbq hρ hs hM hC hh hPV p)
  have hseries := reflectedMoment_series hab.le ha hbq hq hρ.measurable hM p
  have hb : (∑ i ∈ Finset.range p, (∫ y in Icc a b, y^i*ρ y)*
      (∫ y in Icc a b, y^(p-1-i)*ρ y))/q^(p+1) =
      (1/q^2)*∑ i ∈ Finset.range p, normalizedMoment a b q ρ i*
        normalizedMoment a b q ρ (p-1-i) := by
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simpa only [normalizedMoment_eq] using normalized_bridge_scale hq.ne'
      (fun i => ∫ y in Icc a b, y^i*ρ y) (Finset.mem_range.mp hi)
  rw [add_div, hb, ← normalizedMoment_eq] at h
  rw [integral_integral (reflectedPair_integrable (a := a) hρ hbq p)] at h
  have hr := reflectedMoment_scale hab.le hbq hq ρ p
  rw [← hseries.tsum_eq, hseries.summable.tsum_prod] at hr
  rw [mul_div_assoc, hr] at h
  convert h using 1 <;> ring

end CriticalFK.P76
