import CriticalFK.P467CI

/-! P610: retain all but one member of a conditionally independent family. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P610
open P467

variable {Ω L Y ι : Type} [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSpace Y]

/-- Revealing every sibling leaves the selected conditional law unchanged. -/
theorem freeze {μ : Measure Ω} [IsFiniteMeasure μ] {Λ : Ω → L}
    {R : ι → Ω → Y} {κ : ι → L → Measure Y}
    (hΛ : Measurable Λ) (hR : ∀ j, Measurable (R j)) (hκ : ∀ j, Measurable (κ j))
    (hp : ∀ j l, κ j l univ ≤ 1) (h : CI μ Λ R κ) (i : ι) :
    CI μ (fun ω => (Λ ω, fun j : {j : ι // j ≠ i} => R j.1 ω))
      (fun _ : Unit => R i) (fun _ l => κ i l.1) := by
  let D : Ω → L × ({j : ι // j ≠ i} → Y) :=
    fun ω => (Λ ω, fun j => R j.1 ω)
  have mD : Measurable D := hΛ.prodMk (measurable_pi_iff.2 fun j => hR j.1)
  intro S F g mg mF
  refine test_of_le mD (fun _ => hR i) (fun _ => (hκ i).comp measurable_fst) mg
    (fun F mF bF => ?_) mF
  by_cases hS : () ∈ S
  · have eS : S = {()} := Finset.ext fun j => by cases j; simp [hS]
    subst S
    let u : Ω → ℝ≥0∞ := fun ω => F () (R i ω)
    let v : Ω → ℝ≥0∞ := fun ω => ∫⁻ y, F () y ∂κ i (Λ ω)
    have mu : Measurable u := (mF ()).comp (hR i)
    have mv : Measurable v := (meas_int (hκ i) (mF ())).comp hΛ
    have u1 : ∀ ω, u ω ≤ 1 := fun ω => bF () _
    have v1 : ∀ ω, v ω ≤ 1 := fun ω => (lintegral_mono (bF ())).trans (by
      rw [lintegral_const, one_mul]; exact hp i _)
    have fin : ∀ w : Ω → ℝ≥0∞, (∀ ω, w ω ≤ 1) → IsFiniteMeasure (μ.withDensity w) :=
      fun w hw => isFiniteMeasure_withDensity
        ((lintegral_mono hw).trans_lt (by simp only [lintegral_const, one_mul]; exact measure_lt_top μ univ)).ne
    have := fin u u1
    have := fin v v1
    have eqm : (μ.withDensity u).map D = (μ.withDensity v).map D := by
      refine ext_box fun A I B mA mB => ?_
      have mb : MeasurableSet (A ×ˢ (I : Set {j : ι // j ≠ i}).pi B) :=
        mA.prod (MeasurableSet.pi I.countable_toSet fun j _ => mB j)
      let H : ι → Y → ℝ≥0∞ := fun j => if hj : j ≠ i then (B ⟨j, hj⟩).indicator 1 else 1
      have mH : ∀ j, Measurable (H j) := fun j => by
        dsimp only [H]; split_ifs with hj
        · exact measurable_one.indicator (mB _)
        · exact measurable_const
      let J : Finset ι := I.map ⟨Subtype.val, Subtype.val_injective⟩
      have ni : i ∉ J := by
        simp only [J, Finset.mem_map, Function.Embedding.coeFn_mk]
        rintro ⟨j, _, e⟩; exact j.2 e
      have prodJ : ∀ ω, ∏ j ∈ J, H j (R j ω) = ∏ j ∈ I, (B j).indicator 1 (R j.1 ω) := by
        intro ω
        simp only [J, Finset.prod_map, Function.Embedding.coeFn_mk]
        exact Finset.prod_congr rfl fun j _ => by simp only [H, dite_eq_left j.2]
      have ind : ∀ ω, (A ×ˢ (I : Set {j : ι // j ≠ i}).pi B).indicator
          (1 : L × ({j : ι // j ≠ i} → Y) → ℝ≥0∞) (D ω) =
          A.indicator 1 (Λ ω) * ∏ j ∈ J, H j (R j ω) := by
        intro ω; rw [prodJ]
        by_cases ha : Λ ω ∈ A
        · by_cases hb : ∀ j ∈ I, R j.1 ω ∈ B j
          · simp only [indicator_of_mem (show D ω ∈ A ×ˢ (I : Set {j : ι // j ≠ i}).pi B from ⟨ha, hb⟩),
              indicator_of_mem ha, Pi.one_apply, one_mul]
            rw [Finset.prod_eq_one fun j hj => indicator_of_mem (hb j hj) _]
          · push Not at hb
            obtain ⟨j, hj, hn⟩ := hb
            rw [indicator_of_notMem (fun ht => hn (ht.2 j hj)),
              Finset.prod_eq_zero hj (indicator_of_notMem hn _), mul_zero]
        · rw [indicator_of_notMem (fun ht => ha ht.1), indicator_of_notMem ha, zero_mul]
      have val : ∀ w : Ω → ℝ≥0∞, Measurable w →
          (μ.withDensity w).map D (A ×ˢ (I : Set {j : ι // j ≠ i}).pi B) =
          ∫⁻ ω, A.indicator 1 (Λ ω) * (∏ j ∈ J, H j (R j ω)) * w ω ∂μ := by
        intro w mw
        rw [← lintegral_indicator_one mb, lintegral_map (measurable_one.indicator mb) mD]
        refine (wd (f := fun ω => (A ×ˢ (I : Set {j : ι // j ≠ i}).pi B).indicator 1 (D ω)) mw ((measurable_one.indicator mb).comp mD)).trans ?_
        exact lintegral_congr fun ω => by rw [ind, mul_comm]
      rw [val u mu, val v mv]
      let H' : ι → Y → ℝ≥0∞ := Function.update H i (F ())
      have mH' : ∀ j, Measurable (H' j) := fun j => by
        by_cases hj : j = i
        · subst hj; simpa [H'] using mF ()
        · simpa [H', hj] using mH j
      have h1 := h (insert i J) H' (A.indicator 1) (measurable_one.indicator mA) mH'
      have e : ∀ j ∈ J, H' j = H j := fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj ni) _ _
      unfold Test at h1
      have ei : H' i = F () := by simp [H']
      simp only [Finset.prod_insert ni, ei] at h1
      have h2 := h J H (fun l => A.indicator 1 l * ∫⁻ y, F () y ∂κ i l)
        ((measurable_one.indicator mA).mul (meas_int (hκ i) (mF ()))) mH
      unfold Test at h2
      have p1 : ∀ ω, ∏ j ∈ J, H' j (R j ω) = ∏ j ∈ J, H j (R j ω) :=
        fun ω => Finset.prod_congr rfl fun j hj => congrFun (e j hj) _
      have p2 : ∀ ω, ∏ j ∈ J, ∫⁻ y, H' j y ∂κ j (Λ ω) = ∏ j ∈ J, ∫⁻ y, H j y ∂κ j (Λ ω) :=
        fun ω => Finset.prod_congr rfl fun j hj => by rw [e j hj]
      change _ = _ at h1
      simp only [show Function.update H i (F ()) = H' from rfl, p1, p2] at h1
      calc
        _ = ∫⁻ ω, A.indicator 1 (Λ ω) * (F () (R i ω) * ∏ j ∈ J, H j (R j ω)) ∂μ :=
          lintegral_congr fun ω => by dsimp [u]; ring
        _ = _ := h1
        _ = ∫⁻ ω, (A.indicator 1 (Λ ω) * ∫⁻ y, F () y ∂κ i (Λ ω)) * ∏ j ∈ J, ∫⁻ y, H j y ∂κ j (Λ ω) ∂μ :=
          lintegral_congr fun ω => by ring
        _ = _ := h2.symm
        _ = _ := lintegral_congr fun ω => by dsimp [v]; ring
    have val : ∀ w : Ω → ℝ≥0∞, Measurable w →
        ∫⁻ z, g z ∂(μ.withDensity w).map D = ∫⁻ ω, g (D ω) * w ω ∂μ := by
      intro w mw
      rw [lintegral_map mg mD]
      refine (wd (f := fun ω => g (D ω)) mw (mg.comp mD)).trans ?_
      exact lintegral_congr fun ω => mul_comm _ _
    have key := congrArg (fun ν => ∫⁻ z, g z ∂ν) eqm
    rw [val u mu, val v mv] at key
    simpa only [Test, Finset.prod_singleton, u, v, D, Function.comp_apply] using key
  · have eS : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun j hj => by cases j; exact hS hj
    subst S
    simp only [Test, Finset.prod_empty]

end CriticalFK.P610

#print axioms CriticalFK.P610.freeze
