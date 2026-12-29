import CriticalFK.P766JP857Key
import CriticalFK.P766JPlan

/-! Copy of `P857Gap6` for the path `jumpReadout` (P766).
P857: **one more letter** (`P470.Gap6`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.P857
open CriticalFK.P470
open S05 S07 S11 S44 P470
open P104 (ctest jInt)
open F04 (positiveQuadrant)
open LQGMetric (CoordJ)

variable {a : Bool} {ρ : Frac} {w : P470.Word} {z : ℝ × ℝ} {n m₀ m₁ : ℕ}

/-- Almost surely the passage happens, at a time with positive lengths. -/
theorem ae_hit (hF : Finite1 z a (ρ.1 : ℝ)) :
    ∀ᵐ x ∂sL z, hit a (ρ.1 : ℝ) (Ln x) = eT a (ρ.1 : ℝ) x ∧ (Ln x).val (eT a (ρ.1 : ℝ) x) ∈ positiveSplits := by
  filter_upwards [hF] with x ⟨e, h1, _, h2⟩
  have : eT a (ρ.1 : ℝ) x = e := by unfold eT; rw [h1, ENNReal.toNNReal_coe]
  rw [this]; exact ⟨h1, h2⟩

/-- **The Markov property for one test**: `h` is a function of the readouts behind the passage. -/
theorem half (H : Hyp) (T : Typ z) (hF : Finite1 z a (ρ.1 : ℝ)) (hM : Markov z a (ρ.1 : ℝ)) (hT : ∀ᵐ x ∂sL z, Typ (vE a (ρ.1 : ℝ) x))
    {τ : Tst n} {c : Fin n → Option ℕ} (hs : ∀ v, τ.θ v ≠ 0 → Sel a (ρ.1 : ℝ) τ c v) (hO : τ.Ok (wt ((a, ρ) :: w)))
    {g₀ : Fin m₀ → Fin n} {g₁ : Fin m₁ → Fin n} {k : Fin m₀ → ℕ} (i₀ : Function.Injective g₀) (c₀ : ∀ j, c (g₀ j) = some (k j))
    (hl : ∀ v, τ.θ v ≠ 0 → ∀ j, hit a (ρ.1 : ℝ) v < (τ.p v (g₁ j)).1)
    (hP : ∀ F : Fin n → ℝ≥0∞, ∏ i, F i = (∏ j, F (g₀ j)) * ∏ j, F (g₁ j)) (h : Rd → ℝ≥0∞)
    (h1 : AEMeasurable (fun x => h (rd (ex x) (eT a (ρ.1 : ℝ) x))) (sL z)) (h2 : ∀ z', Typ z' → AEMeasurable (fun x => h (rd (ex x) 0)) (sL z')) :
    ∫⁻ x, τ.W (ex x) * h (rd (ex x) (eT a (ρ.1 : ℝ) x)) ∂sL z =
      ∫⁻ x, (early a (ρ.1 : ℝ) τ g₀ k).W (ex x) *
        ∫⁻ y, (late τ g₁ (fr a (ρ.1 : ℝ) (Ln x)) (eT a (ρ.1 : ℝ) x)).W (ex y) * h (rd (ex y) 0) ∂sL (vE a (ρ.1 : ℝ) x) ∂sL z := by
  have hh := ae_hit hF
  have hst : ∀ x : MarkedD × Fld dWin, hit a (ρ.1 : ℝ) (Ln x) = eT a (ρ.1 : ℝ) x → ∀ y : MarkedD × Fld dWin,
      ups a (ρ.1 : ℝ) τ g₁ h (fr a (ρ.1 : ℝ) (Ln x)) (rd (ex y) 0) = (late τ g₁ (fr a (ρ.1 : ℝ) (Ln x)) (eT a (ρ.1 : ℝ) x)).W (ex y) * h (rd (ex y) 0) :=
    fun x hx y => ups_start (hit_fr hx) hl h (ex y)
  have hθ : AEMeasurable (fun x => τ.θ (Ln x)) (sL z) := τ.mθ.comp_aemeasurable (H.aem_ln T)
  have hpay : AEMeasurable (fun x => ∏ j, jumpPayload (ex x) (τ.p (Ln x) (g₁ j)) (τ.G (g₁ j))) (sL z) :=
    Finset.aemeasurable_fun_prod _ fun j _ => aem_payload T.meas ((measurable_pi_apply (g₁ j)).comp τ.mp) (τ.mG (g₁ j))
  have m1 : AEMeasurable (fun x => ups a (ρ.1 : ℝ) τ g₁ h (fr a (ρ.1 : ℝ) (Ln x)) (rd (ex x) (eT a (ρ.1 : ℝ) x))) (sL z) := by
    refine ((hθ.mul hpay).mul h1).congr ?_
    filter_upwards [hh] with x hx
    exact (ups_pass (E := ex x) hx.1 hl h).symm
  have m2 : ∀ᵐ x ∂sL z, AEMeasurable (fun y => ups a (ρ.1 : ℝ) τ g₁ h (fr a (ρ.1 : ℝ) (Ln x)) (rd (ex y) 0)) (sL (vE a (ρ.1 : ℝ) x)) := by
    filter_upwards [hh, hT] with x hx T'
    simp only [hst x hx.1]
    exact (Tst.aemW _ T'.meas).mul (h2 _ T')
  refine Eq.trans (lintegral_congr_ae ?_) ((hM _ _ (early_closed τ g₀ k) (early_ok τ g₀ k) (ups a (ρ.1 : ℝ) τ g₁ h) m1 m2).trans (lintegral_congr_ae ?_))
  · filter_upwards [hh] with x hx
    exact W_split hs hO i₀ c₀ hl hP hx.1 hx.2 h
  · filter_upwards [hh] with x hx
    simp only [hst x hx.1]

/-- The law for a test with a known selection. -/
theorem law_sel (H : Hyp) (T : Typ z) (hF : Finite1 z a (ρ.1 : ℝ)) (hM : Markov z a (ρ.1 : ℝ))
    (hx : ∀ᵐ x ∂sL z, Typ (vE a (ρ.1 : ℝ) x) ∧ StrictLaw (vE a (ρ.1 : ℝ) x) (wt w))
    {τ : Tst n} (c : Fin n → Option ℕ) (hs : ∀ v, τ.θ v ≠ 0 → Sel a (ρ.1 : ℝ) τ c v)
    (hC : τ.Closed (wt ((a, ρ) :: w))) (hO : τ.Ok (wt ((a, ρ) :: w))) (hB : τ.Before (wt ((a, ρ) :: w))) : LawAt z (wt ((a, ρ) :: w)) τ := fun Φ => by
  obtain ⟨m₀, m₁, g₀, g₁, k, i₀, i₁, c₀, c₁, hP⟩ := exists_split c
  have hl : ∀ v, τ.θ v ≠ 0 → ∀ j, hit a (ρ.1 : ℝ) v < (τ.p v (g₁ j)).1 := fun v hv j => by
    have h1 := hs v hv (g₁ j)
    rw [c₁ j] at h1; exact h1
  have hT := hx.mono fun x h => h.1
  have hw := (measurable_wt w).ennreal_toNNReal
  have a1 : AEMeasurable (fun x => postH w Φ (rd (ex x) (eT a (ρ.1 : ℝ) x))) (sL z) := H.aem_post T (measurable_tm a ρ w) Φ
  have b1 : AEMeasurable (fun x => intH w Φ (rd (ex x) (eT a (ρ.1 : ℝ) x))) (sL z) := aem_jInt H T (measurable_tm a ρ w) Φ
  have a2 : ∀ z', Typ z' → AEMeasurable (fun x => postH w Φ (rd (ex x) 0)) (sL z') := fun z' T' => by
    simp only [postH_start]; exact H.aem_post T' hw Φ
  have b2 : ∀ z', Typ z' → AEMeasurable (fun x => intH w Φ (rd (ex x) 0)) (sL z') := fun z' T' => by
    simp only [intH_start]; exact aem_jInt H T' hw Φ
  have key := fun h h1 h2 => half H T hF hM hT hs hO i₀ c₀ hl hP h h1 h2
  have hW : ∀ x : MarkedD × Fld dWin, τ.W (ex x) ≠ 0 → (wt ((a, ρ) :: w) (Ln x)).toNNReal = tm a ρ w (Ln x) := fun x hx => by
    obtain ⟨t, h1, -⟩ := hO _ (left_ne_zero_of_mul hx)
    rw [h1, tm_eq h1, ENNReal.toNNReal_coe]
  have L : ∫⁻ x, τ.W (ex x) * postValue (ex x) (wt ((a, ρ) :: w) (Ln x)).toNNReal (ctest 2 Φ) ∂sL z =
      ∫⁻ x, τ.W (ex x) * postH w Φ (rd (ex x) (eT a (ρ.1 : ℝ) x)) ∂sL z := lintegral_congr fun x => by
    by_cases h0 : τ.W (ex x) = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [hW x h0]; rfl
  have R : ∫⁻ x, τ.W (ex x) * jInt 2 (ctest 2 Φ) ((Ln x).val (wt ((a, ρ) :: w) (Ln x)).toNNReal) ∂sL z =
      ∫⁻ x, τ.W (ex x) * intH w Φ (rd (ex x) (eT a (ρ.1 : ℝ) x)) ∂sL z := lintegral_congr fun x => by
    by_cases h0 : τ.W (ex x) = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [hW x h0]; rfl
  rw [L, R, key _ a1 a2, key _ b1 b2]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_hit hF, hx] with x h1 h2
  have hf := hit_fr h1.1
  have h3 := h2.2 _ (late τ g₁ (fr a (ρ.1 : ℝ) (Ln x)) (eT a (ρ.1 : ℝ) x)) (late_closed hf hC) (late_ok hf i₁ hl hO) (late_before hf hl hO hB) Φ
  simp only [postH_start, intH_start]
  rw [h3]

/-- The longer word happens. -/
theorem finite_cons (H : Hyp) (T : Typ z) (hF : Finite1 z a (ρ.1 : ℝ)) (hM : Markov z a (ρ.1 : ℝ))
    (hx : ∀ᵐ x ∂sL z, ∀ᵐ y ∂sL (vE a (ρ.1 : ℝ) x), wt w (Ln y) < ⊤) (hT : ∀ᵐ x ∂sL z, Typ (vE a (ρ.1 : ℝ) x)) :
    ∀ᵐ x ∂sL z, wt ((a, ρ) :: w) (Ln x) < ⊤ := by
  let τ : Tst 0 := ⟨fun _ => 0, fun _ => Fin.elim0, fun i => i.elim0, measurable_const, Measurable.of_eval fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun _ => zero_le, fun i => i.elim0⟩
  let ε : Tst 0 := early a (ρ.1 : ℝ) τ Fin.elim0 Fin.elim0
  let Υ : LengthPath → Rd → ℝ≥0∞ := fun _ x => if wt w x.1 = ⊤ then 1 else 0
  have hm : Measurable fun v : LengthPath => if wt w v = ⊤ then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurable_wt w (measurableSet_singleton ⊤)) measurable_const measurable_const
  have h0 : ∀ y : MarkedD × Fld dWin, (rd (ex y) 0).1 = Ln y := fun y => shift_zero _
  have m1 : AEMeasurable (fun x => Υ (fr a (ρ.1 : ℝ) (Ln x)) (rd (ex x) (eT a (ρ.1 : ℝ) x))) (sL z) :=
    (hm.comp (measurable_shiftL measurable_id (measurable_hit a (ρ.1 : ℝ)).ennreal_toNNReal)).comp_aemeasurable (H.aem_ln T)
  have m2 : ∀ᵐ x ∂sL z, AEMeasurable (fun y => Υ (fr a (ρ.1 : ℝ) (Ln x)) (rd (ex y) 0)) (sL (vE a (ρ.1 : ℝ) x)) := by
    filter_upwards [hT] with x T'
    simp only [Υ, h0]
    exact hm.comp_aemeasurable (H.aem_ln T')
  have h1 := hM 0 ε (early_closed _ _ _) (early_ok _ _ _) Υ m1 m2
  have h2 : ∫⁻ x, ε.W (ex x) * ∫⁻ y, Υ (fr a (ρ.1 : ℝ) (Ln x)) (rd (ex y) 0) ∂sL (vE a (ρ.1 : ℝ) x) ∂sL z = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hx] with x h
    have : ∫⁻ y, Υ (fr a (ρ.1 : ℝ) (Ln x)) (rd (ex y) 0) ∂sL (vE a (ρ.1 : ℝ) x) = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [h] with y hy
      simp only [Υ, h0]
      exact ite_eq_right hy.ne
    rw [this, mul_zero]
  rw [h2] at h1
  have h3 := (lintegral_eq_zero_iff' ((ε.aemW T.meas).mul m1)).1 h1
  filter_upwards [h3, ae_hit hF] with x hx' hh
  have hθ : ε.θ (Ln x) = 1 := by
    refine ite_eq_left ⟨?_, ?_, fun i => i.elim0, fun i => i.elim0⟩
    · rw [hh.1]; exact ENNReal.coe_lt_top
    · exact hh.2
  have hW : ε.W (ex x) = 1 := by
    unfold Tst.W
    rw [show ε.θ (ex x).lengths = 1 from hθ, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have h4 : ε.W (ex x) * Υ (fr a (ρ.1 : ℝ) (Ln x)) (rd (ex x) (eT a (ρ.1 : ℝ) x)) = 0 := hx'
  rw [hW, one_mul] at h4
  have h5 : wt w (shiftL (Ln x) (eT a (ρ.1 : ℝ) x)) ≠ ⊤ := fun hc => by
    have : Υ (fr a (ρ.1 : ℝ) (Ln x)) (rd (ex x) (eT a (ρ.1 : ℝ) x)) = 1 := ite_eq_left hc
    rw [this] at h4; exact one_ne_zero h4
  rw [wt_succ]
  refine ENNReal.add_lt_top.2 ⟨?_, lt_top_iff_ne_top.2 h5⟩
  rw [hh.1]; exact ENNReal.coe_lt_top

/-- **One more letter.** -/
theorem Gap6_of : CriticalFK.P766.J.Gap6 := fun H z a ρ w _ T hF hM hx =>
  ⟨fun _ _ hC hO hB => law_of_cuts H T hO fun c =>
    law_sel H T hF hM (hx.mono fun _ h => ⟨h.1, h.2.1⟩) c (fun _ hv => (cut_ne hv).1) (cut_closed c hC) (cut_ok c hO) (cut_before c hB),
    finite_cons H T hF hM (hx.mono fun _ h => h.2.2) (hx.mono fun _ h => h.1)⟩

end CriticalFK.P766.J.P857
