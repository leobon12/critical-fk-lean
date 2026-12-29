import CriticalFK.P1003Outline
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1003
open S49 ST3 P719 P467 P610 S44

theorem finite_joint {Ω L Y ι : Type} [MeasurableSpace Ω] [MeasurableSpace L]
    [MeasurableSpace Y] {μ : Measure Ω} [IsFiniteMeasure μ]
    {D : Ω → L} {R : ι → Ω → Y} {κ : ι → L → Measure Y}
    (mD : Measurable D) (mR : ∀ i, Measurable (R i))
    (mκ : ∀ i, Measurable (κ i)) (h : CI μ D R κ)
    (i : ι) [∀ l, IsProbabilityMeasure (κ i l)]
    {F : L × Y → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ x, F (D x, R i x) ∂μ = ∫⁻ x, ∫⁻ y, F (D x, y) ∂κ i (D x) ∂μ := by
  let K : Kernel L Y := ⟨κ i, mκ i⟩
  have : IsMarkovKernel K := ⟨fun l => inferInstance⟩
  have eqm : μ.map (fun x => (D x, R i x)) = (μ.map D) ⊗ₘ K := by
    apply Measure.ext_prod_iff.2
    intro A B mA mB
    have hAB : MeasurableSet (A ×ˢ B) := mA.prod mB
    rw [← lintegral_indicator_one hAB,
      lintegral_map (measurable_one.indicator hAB) (mD.prodMk (mR i)),
      Measure.compProd_apply_prod mA mB, ← lintegral_indicator mA,
      lintegral_map ((K.measurable_coe mB).indicator mA) mD]
    have H := h {i} (fun _ => B.indicator 1) (A.indicator 1)
      (measurable_one.indicator mA) (fun _ => measurable_one.indicator mB)
    simp only [P467.Test, Finset.prod_singleton, lintegral_indicator_one mB] at H
    convert H using 1 <;> apply lintegral_congr <;> intro x
    · by_cases ha : D x ∈ A <;> by_cases hb : R i x ∈ B <;> simp [ha, hb]
    · by_cases ha : D x ∈ A <;> simp [ha, K]
  rw [← lintegral_map mF (mD.prodMk (mR i)), eqm, Measure.lintegral_compProd mF]
  exact lintegral_map (Measurable.lintegral_kernel_prod_right' (κ := K) mF) mD

/-- The positive integrable perimeter gauge already constructed for the tree
turns its sigma-finite conditioning law into a finite law. -/
theorem level_joint (c1 : S41.C1) (c2 : S41.C2) {n : ℕ} (hn : n ≠ 0)
    (j : {j // Act n j}) {F : (Ix → LP) × Option S44.Duo → ℝ≥0∞}
    (mF : Measurable F) :
    ∫⁻ x, F (DD n x, RR j.1 x) ∂S44.duoLaw =
      ∫⁻ x, ∫⁻ y, F (DD n x, y) ∂ks j.1 (DD n x) ∂S44.duoLaw := by
  obtain ⟨w, mw, hw, hf⟩ := exists_w
  let W := wl w
  have mW : Measurable W := measurable_wl mw
  let μ := S44.duoLaw.withDensity (fun x => W (DD n x))
  have : IsFiniteMeasure μ := by
    apply isFiniteMeasure_withDensity
    simpa only [W, wl_DD] using hf.ne
  have h := CI.weight mW (measurable_DD n)
    (fun i : {i // Act n i} => measurable_RR i.1)
    (fun i => measurable_ks i.1) (levs c1 c2 hn).ci
  let G : (Ix → LP) × Option S44.Duo → ℝ≥0∞ := fun p => (W p.1)⁻¹ * F p
  have mG : Measurable G := (mW.comp measurable_fst).inv.mul mF
  have hp : ∀ d, IsProbabilityMeasure (ks j.1 d) := fun d => by
    unfold ks
    infer_instance
  have e := finite_joint (μ := μ) (measurable_DD n)
    (fun i : {i // Act n i} => measurable_RR i.1)
    (fun i => measurable_ks i.1) h j mG
  let K : Kernel (Ix → LP) (Option S44.Duo) := ⟨ks j.1, measurable_ks j.1⟩
  have : IsMarkovKernel K := ⟨hp⟩
  have mI : Measurable (fun d => ∫⁻ y, G (d, y) ∂ks j.1 d) :=
    Measurable.lintegral_kernel_prod_right' (κ := K) mG
  have e1 := wd (μ := duoLaw) (w := fun x => W (DD n x))
    (f := fun x => G (DD n x, RR j.1 x)) (mW.comp (measurable_DD n))
    (mG.comp ((measurable_DD n).prodMk (measurable_RR j.1)))
  have e2 := wd (μ := duoLaw) (w := fun x => W (DD n x))
    (f := fun x => ∫⁻ y, G (DD n x, y) ∂ks j.1 (DD n x))
    (mW.comp (measurable_DD n)) (mI.comp (measurable_DD n))
  have e' := e1.symm.trans (e.trans e2)
  have cancel (x : S44.Duo) (a : ℝ≥0∞) : W (DD n x) * ((W (DD n x))⁻¹ * a) = a := by
    rw [← mul_assoc, show W (DD n x) = w (S41.sideLens 2 x.1) from wl_DD w n x,
      ENNReal.mul_inv_cancel (hw _).1 (hw _).2, one_mul]
  calc
    _ = ∫⁻ x, W (DD n x) * G (DD n x, RR j.1 x) ∂S44.duoLaw :=
      lintegral_congr fun x => (cancel x _).symm
    _ = _ := e'.trans (lintegral_congr fun x => by
      change W (DD n x) * (∫⁻ y, (W (DD n x))⁻¹ * F (DD n x, y)
        ∂ks j.1 (DD n x)) = _
      rw [lintegral_const_mul (μ := ks j.1 (DD n x))
        (f := fun y => F (DD n x, y)) (W (DD n x))⁻¹
        (mF.comp (measurable_const.prodMk measurable_id)), cancel])

def totalData (d : Ix → LP) : ℝ :=
  (d (.left, true, [])).elim 0 (fun q => q.2.1 + q.2.2)

theorem measurable_totalData : Measurable totalData :=
  (S04J0.measurable_elim 0 (measurable_snd.fst.add measurable_snd.snd)).comp
    (measurable_pi_apply _)

theorem totalData_DD (n : ℕ) (x : Duo) : totalData (DD n x) = total x.1 := by
  have hv : Vis n (.left, true, []) := by simp [Vis]
  unfold totalData DD
  rw [ite_eq_left hv]
  rfl

theorem conditional : Conditional := by
  intro c1 c2 s σ hσ Ψ mΨ
  have ha : Act (σ.length + 1) (s, false, σ) := by simp [Act, hσ]
  let j : {j // Act (σ.length + 1) j} := ⟨(s, false, σ), ha⟩
  let F : (Ix → LP) × Option Duo → ℝ≥0∞ := fun p =>
    p.2.elim 0 (fun y => Ψ (totalData p.1, y))
  have mF : Measurable F := meas_elim (o := Prod.snd) (c := fun _ => 0)
    (f := fun p => Ψ (totalData p.2.1, p.1)) measurable_snd measurable_const
    (mΨ.comp ((measurable_totalData.comp measurable_snd.fst).prodMk measurable_fst))
  have H := level_joint c1 c2 (Nat.succ_ne_zero σ.length) j mF
  calc
    _ = ∫⁻ x, F (DD (σ.length + 1) x, RR j.1 x) ∂duoLaw := by
      apply lintegral_congr
      intro x
      simp only [F, totalData_DD, j, RR, mv0, Bool.false_eq_true, ite_false]
      cases mc s σ x <;> rfl
    _ = _ := H.trans (lintegral_congr fun x => by
      change (∫⁻ y, F (DD (σ.length + 1) x, y)
        ∂ko 2 (S41.heights (cellValue s σ.length) (cellValue s σ.length))
          (DD (σ.length + 1) x (s, false, σ))) = _
      rw [DD_act ha]
      have mf : Measurable (fun y => F (DD (σ.length + 1) x, y)) :=
        mF.comp (measurable_const.prodMk measurable_id)
      simp only [lo, mv0, Bool.false_eq_true, ite_false]
      cases he : mc s σ x with
      | none => rw [Option.map_none, Option.map_none, ko_none _ _ mf]; rfl
      | some z =>
        rw [Option.map_some, Option.map_some, ko_some _ _ mf]
        simp only [F, Option.elim_some, totalData_DD])

end CriticalFK.P1003
#print axioms CriticalFK.P1003.level_joint
