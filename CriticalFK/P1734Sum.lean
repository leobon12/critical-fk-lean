import CriticalFK.P1158Sum
import CriticalFK.P480Halt

/-! P1734: the exchange of fillings as an inequality. Points z carry a filling; R relates points with the same outside. The filling is a critical
disk conditioned on a set `H`; if a set `E` of points takes at most the part `θ` of `H` in every class of R, then it takes at most the part `θ` of the sum. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1734
open S03 P480

theorem swap_bound {Z : Type*} (W : Z → ℝ≥0∞) (fill : Z → S08.Filling) (R : Z → Z → Prop) (I : Z → ℝ≥0∞) (H : Set S08.Filling) (E : Set Z)
    (θ : ℝ≥0∞) (hr : ∀ a, R a a) (hs : ∀ {a b}, R a b → R b a) (ht : ∀ {a b c}, R a b → R b c → R a c)
    (hu : ∀ {a b}, R a b → fill a = fill b → a = b) (hI : ∀ {a b}, R a b → fill a ∈ H → fill b ∈ H → I a = I b)
    (hH : ∀ z, I z ≠ 0 → fill z ∈ H)
    (hf : ∀ z, I z ≠ 0 → ∀ F ∈ H, F.1 = (fill z).1 → ∃ z', R z z' ∧ fill z' = F ∧ W z' * fWeight (fill z) = W z * fWeight F)
    (hp : ∀ {a b}, R a b → (fill a).1 = (fill b).1)
    (hE : ∀ z, I z ≠ 0 → crit (fill z).1 {F | F ∈ H ∧ ∃ z' ∈ E, R z z' ∧ fill z' = F} ≤ θ * crit (fill z).1 H) :
    ∑' z, E.indicator (fun z => W z * I z) z ≤ θ * ∑' z, W z * I z := by
  let S : Setoid Z := ⟨R, hr, hs, ht⟩
  have hw0 : ∀ D : S08.Filling, fWeight D ≠ 0 := fun D h => crit_pos (D := D) rfl (by rw [crit_atom rfl, h, ENNReal.zero_div])
  have hwt : ∀ D : S08.Filling, fWeight D ≠ ⊤ := fun D h => by
    have := measure_ne_top (crit D.1) {D}
    rw [crit_atom rfl, h, ENNReal.top_div_of_ne_top (Z_ne_top _)] at this
    exact this rfl
  -- one class
  have one : ∀ o : Quotient S, ∑' z : {z // (Quotient.mk S z) = o}, E.indicator (fun z => W z * I z) z.1 ≤
      θ * ∑' z : {z // (Quotient.mk S z) = o}, W z.1 * I z.1 := by
    intro o
    by_cases h0 : ∀ z : {z // (Quotient.mk S z) = o}, I z.1 = 0
    · refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun z => ?_)) zero_le
      by_cases hz : z.1 ∈ E
      · rw [indicator_of_mem hz, h0, mul_zero]
      · rw [indicator_of_notMem hz]
    push Not at h0
    obtain ⟨⟨a, rfl⟩, ha⟩ := h0
    dsimp only at ha
    set p := (fill a).1 with hpd
    have hR : ∀ z : {z // (Quotient.mk S z) = Quotient.mk S a}, R a z.1 := fun z => hs (Quotient.exact z.2)
    -- the value of a point is its critical weight, up to a constant
    set K : ℝ≥0∞ := W a * (fWeight (fill a))⁻¹ * diskPartition p X * I a
    have val : ∀ z, R a z → I z ≠ 0 → W z * I z = K * crit p {fill z} := by
      intro z hz hi
      have h1 := hH z hi
      obtain ⟨z', b1, b2, b3⟩ := hf a ha (fill z) h1 (hp (hs hz))
      obtain rfl : z' = z := hu (ht (hs b1) hz) b2
      rw [← hI hz (hH a ha) h1, crit_atom (hp (hs hz))]
      have h2 : W z' = W a * fWeight (fill z') * (fWeight (fill a))⁻¹ := by
        rw [← b3, mul_assoc, ENNReal.mul_inv_cancel (hw0 _) (hwt _), mul_one]
      have h3 := ENNReal.mul_inv_cancel (Z_ne_zero p) (Z_ne_top p)
      rw [h2]
      simp only [K, div_eq_mul_inv]
      calc _ = W a * (fWeight (fill a))⁻¹ * I a * fWeight (fill z') * 1 := by ring
        _ = W a * (fWeight (fill a))⁻¹ * I a * fWeight (fill z') * (diskPartition p X * (diskPartition p X)⁻¹) := by rw [h3]
        _ = _ := by ring
    have up : ∑' z : {z // (Quotient.mk S z) = Quotient.mk S a}, E.indicator (fun z => W z * I z) z.1 ≤
        K * crit p {F | F ∈ H ∧ ∃ z' ∈ E, R a z' ∧ fill z' = F} := by
      let T : Set S08.Filling := {F | F ∈ H ∧ ∃ z' ∈ E, R a z' ∧ fill z' = F}
      have hT : crit p T = ∑' F, T.indicator (fun F => crit p {F}) F := (Measure.tsum_indicator_apply_singleton _ _ .of_discrete).symm
      change _ ≤ K * crit p T
      rw [hT, ← ENNReal.tsum_mul_left]
      have hinj : Function.Injective fun z : {z // (Quotient.mk S z) = Quotient.mk S a} => fill z.1 := fun z z' h =>
        Subtype.ext (hu (ht (hs (hR z)) (hR z')) h)
      refine le_trans (ENNReal.tsum_le_tsum fun z => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
      by_cases hz : z.1 ∈ E
      swap
      · rw [indicator_of_notMem hz]; exact zero_le
      rw [indicator_of_mem hz]
      by_cases hi : I z.1 = 0
      · rw [hi, mul_zero]; exact zero_le
      rw [val z.1 (hR z) hi, indicator_of_mem (show fill z.1 ∈ T from ⟨hH _ hi, z.1, hz, hR z, rfl⟩)]
    have low : K * crit p H ≤ ∑' z : {z // (Quotient.mk S z) = Quotient.mk S a}, W z.1 * I z.1 := by
      have hT : crit p H = ∑' F, H.indicator (fun F => crit p {F}) F := (Measure.tsum_indicator_apply_singleton _ _ .of_discrete).symm
      rw [hT, ← ENNReal.tsum_mul_left]
      have pick : ∀ F : {F // F ∈ H ∧ F.1 = p}, ∃ z', R a z' ∧ fill z' = F.1 ∧ W z' * fWeight (fill a) = W a * fWeight F.1 :=
        fun F => hf a ha F.1 F.2.1 F.2.2
      choose g g1 g2 g3 using pick
      have hg : Function.Injective fun F : {F // F ∈ H ∧ F.1 = p} =>
          (⟨g F, (Quotient.sound (hs (g1 F)) : Quotient.mk S (g F) = Quotient.mk S a)⟩ : {z // (Quotient.mk S z) = Quotient.mk S a}) := fun F F' h =>
        Subtype.ext ((g2 F).symm.trans ((congrArg fill (congrArg Subtype.val h)).trans (g2 F')))
      refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective hg _)
      have hsup : Function.support (fun F => K * H.indicator (fun F => crit p {F}) F) ⊆ {F | F ∈ H ∧ F.1 = p} := by
        intro F hF
        have h1 := right_ne_zero_of_mul hF
        have h2 : F ∈ H := by by_contra hn; exact h1 (indicator_of_notMem hn _)
        refine ⟨h2, ?_⟩
        by_contra hn
        rw [indicator_of_mem h2] at h1
        exact h1 (crit_other hn)
      rw [← tsum_subtype_eq_of_support_subset hsup]
      refine tsum_congr fun F => ?_
      have hF : F.1 ∈ H := F.2.1
      have hi : I (g F) ≠ 0 := by rw [← hI (g1 F) (hH a ha) (by rw [g2]; exact hF)]; exact ha
      dsimp only
      rw [indicator_of_mem hF, val _ (g1 F) hi, g2]
    calc _ ≤ K * crit p {F | F ∈ H ∧ ∃ z' ∈ E, R a z' ∧ fill z' = F} := up
      _ ≤ K * (θ * crit p H) := mul_le_mul_right (hE a ha) _
      _ = θ * (K * crit p H) := by ring
      _ ≤ _ := mul_le_mul_right low _
  have fib : ∀ f : Z → ℝ≥0∞, ∑' z, f z = ∑' o : Quotient S, ∑' z : {z // (Quotient.mk S z) = o}, f z.1 := fun f => by
    rw [← (Equiv.sigmaFiberEquiv (Quotient.mk S)).tsum_eq]
    exact ENNReal.tsum_sigma' _
  rw [fib, fib (fun z => W z * I z), ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum one

end CriticalFK.P1734
