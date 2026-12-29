import CriticalFK.P1906Tree
import CriticalFK.P445
import CriticalFK.P85Density

/-! P1906: the volume law of a macroscopic disk is flat: total sizes n and m near n give nearly the same mass, uniformly in the perimeter and in the number of triangles outside. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open I01 S03 P594

theorem d_flat {c C : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ s y h : ℝ, c ≤ s → s ≤ C → y ≤ 1 → 0 ≤ h → h ≤ δ → |d s (y + h) - d s y| ≤ ε := by
  have hK : IsCompact (Icc c C ×ˢ Icc (-1 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  have hu := hK.uniformContinuousOn_of_continuous (P85.d_continuousOn.mono (prod_mono (fun s hs => hc.trans_le hs.1) (subset_univ _)))
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨min (δ / 2) 1, by positivity, fun s y h a1 a2 a3 a4 a5 => ?_⟩
  have b1 : h ≤ δ / 2 := a5.trans (min_le_left _ _)
  have b2 : h ≤ 1 := a5.trans (min_le_right _ _)
  by_cases hy : y < -1
  · rw [P85.d_of_nonpos s (by linarith), P85.d_of_nonpos s (by linarith), sub_self, abs_zero]; exact hε.le
  · push Not at hy
    have := h1 (s, y + h) ⟨⟨a1, a2⟩, by constructor <;> simp only <;> linarith⟩ (s, y) ⟨⟨a1, a2⟩, by constructor <;> simp only <;> linarith⟩
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq]; simp only [add_sub_cancel_left]; rw [abs_of_nonneg a4, max_eq_right a4]; linarith)
    exact this.le

theorem mass_flat {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → (m : ℝ) ≤ (1 + δ) * n → ∀ p V : ℕ, c * unitScale n ≤ p → (p : ℝ) ≤ C * unitScale n →
      ((n + 1 : ℕ) : ℝ) * |volumeMass p (((2 * (m + 1) : ℕ) : ℤ) - V) - volumeMass p (((2 * (n + 1) : ℕ) : ℤ) - V)| ≤ ε := by
  obtain ⟨δ, hδ, hd⟩ := d_flat (C := C) hc (show 0 < ε / 3 by positivity)
  obtain ⟨r1, r2, -⟩ := P445.U7_4_reservoir_of
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (r1 c C hc hcC (ε / 3) (by positivity)), hB.eventually_ge_atTop 2] with n h1 h2 m hm hm' p V hp hp'
  have hP : unitScale n = B (n+1) := max_eq_right h2
  have hP0 : 0 < unitScale n := unitScale_pos n
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hs1 : c ≤ (p : ℝ) / B (n+1) := by rw [← hP, le_div_iff₀ hP0]; exact hp
  have hs2 : (p : ℝ) / B (n+1) ≤ C := by rw [← hP, div_le_iff₀ hP0]; exact hp'
  by_cases hpar : Even ((V : ℤ) + p)
  · have e1 : ((2 * (n + 1) : ℕ) : ℤ) - V = 2 * ((n + 1 : ℕ) : ℤ) - V := by push_cast; ring
    have e2 : ((2 * (m + 1) : ℕ) : ℤ) - V = 2 * ((n + 1 : ℕ) : ℤ) - ((V : ℤ) - 2 * ((m : ℤ) - n)) := by push_cast; ring
    have k1 := h1 p hs1 hs2 V hpar
    have k2 := h1 p hs1 hs2 ((V : ℤ) - 2 * ((m : ℤ) - n)) (by
      have : (V : ℤ) - 2 * ((m : ℤ) - n) + p = (V + p) - 2 * ((m : ℤ) - n) := by ring
      rw [this]; exact hpar.sub (even_two_mul _))
    rw [← e1] at k1
    rw [← e2] at k2
    set y : ℝ := 1 - ((V : ℤ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) with hy
    have e3 : 1 - (((V : ℤ) - 2 * ((m : ℤ) - n) : ℤ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) = y + ((m : ℝ) - n) / ((n + 1 : ℕ) : ℝ) := by
      rw [hy]; push_cast; field_simp; ring
    rw [e3] at k2
    have k3 := hd ((p : ℝ) / B (n+1)) y (((m : ℝ) - n) / ((n + 1 : ℕ) : ℝ)) hs1 hs2 (by
        rw [hy]; have : (0:ℝ) ≤ ((V : ℤ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) := by positivity
        linarith) (div_nonneg (sub_nonneg.2 (by exact_mod_cast hm)) hN.le) (by
        rw [div_le_iff₀ hN]; push_cast; nlinarith)
    rw [← abs_of_pos hN, ← abs_mul, mul_sub]
    rw [abs_lt] at k1 k2
    rw [abs_le] at k3 ⊢
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
  · rw [r2 p _ (fun h => hpar ?_), r2 p _ (fun h => hpar ?_)]
    · simp only [sub_self, abs_zero, mul_zero]; exact hε.le
    all_goals rw [Int.even_iff] at h ⊢; push_cast at h; omega

/-- The mass of one size, on the event that the disk at l was cut off: the volume is integrated out. -/
theorem size_hole {P : ℝ} (hP : 1 < P) (l : S12.Address) (m : ℕ) {H : Rest → ℝ≥0∞} (hH : Measurable H) (h0 : ∀ o, o.2.2.1 = 0 → H o = 0) :
    ∫⁻ x in sizeSet m, {x | P1158.Cut x l}.indicator (fun x => H (restRead P l x)) x ∂pairLaw P =
      ∫⁻ x, {x | P1158.Cut x l}.indicator (fun x => H (restRead P l x) *
        ENNReal.ofReal (volumeMass (diskPerimeter l x) (((2 * (m + 1) : ℕ) : ℤ) - (sphereSize x - diskSize l x : ℕ)))) x ∂pairLaw P := by
  have hE : MeasurableSet {x : PalmSample | P1158.Cut x l ∧ diskPerimeter l x ≠ 0} :=
    measurableSet_setOfPred.2 ((P1158.cut_measurable l).and
      (measurableSet_setOfPred.1 ((P1157.diskPerimeter_measurable l) (measurableSet_singleton 0).compl)))
  have key := hole_law (f := fun o v => if o.2.2.2 + v = 2 * (m + 1) then H o else 0) hP l fun v =>
    Measurable.ite ((measurable_snd.snd.snd.add_const v) (measurableSet_singleton _)) hH measurable_const
  rw [← lintegral_indicator (measurableSet_size m)]
  rw [← lintegral_indicator hE, ← lintegral_indicator hE] at key
  refine Eq.trans (lintegral_congr fun x => ?_) (key.trans (lintegral_congr fun x => ?_))
  · have hs := P1158.diskSize_le l x
    have hi : x ∈ sizeSet m ↔ (restRead P l x).2.2.2 + diskSize l x = 2 * (m + 1) := by
      change x.1 = m ↔ sphereSize x - diskSize l x + diskSize l x = _
      rw [Nat.sub_add_cancel hs, sphereSize]
      exact ⟨fun h => by rw [h], fun h => by omega⟩
    simp only [indicator_apply, hi, mem_ofPred_eq]
    by_cases h1 : (restRead P l x).2.2.2 + diskSize l x = 2 * (m + 1) <;> by_cases h2 : P1158.Cut x l <;> by_cases h3 : diskPerimeter l x = 0
    all_goals simp only [h1, h2, h3, ite_true, ite_false, true_and, false_and, ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_false]
    exact h0 _ h3
  · simp only [indicator_apply, mem_ofPred_eq]
    by_cases h2 : P1158.Cut x l <;> by_cases h3 : diskPerimeter l x = 0
    all_goals simp only [h2, h3, ite_true, ite_false, true_and, false_and, ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_false]
    · rw [h0 _ h3, zero_mul]
    · exact sum_volume (fun _ => H (restRead P l x)) _ _ _

end CriticalFK.P1906
#print axioms CriticalFK.P1906.size_hole
#print axioms CriticalFK.P1906.mass_flat
