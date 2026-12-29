import CriticalFK.P766JP857Sel
import CriticalFK.P766JP857Inner

/-! Copy of `P857Key` for the path `jumpReadout` (P766).
P857 (`P470.Gap6`), part 4: a test with a known selection is the product of `early` and of a function of the frozen path and of the readouts behind
the passage. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.P857
open CriticalFK.P470
open S05 P470
open P104 (ctest jInt)
open LQGMetric (CoordJ)

/-- The picks before and behind the passage. -/
theorem exists_split {n : ℕ} (c : Fin n → Option ℕ) : ∃ (m₀ m₁ : ℕ) (g₀ : Fin m₀ → Fin n) (g₁ : Fin m₁ → Fin n) (k : Fin m₀ → ℕ),
    Function.Injective g₀ ∧ Function.Injective g₁ ∧ (∀ j, c (g₀ j) = some (k j)) ∧ (∀ j, c (g₁ j) = none) ∧
      ∀ F : Fin n → ℝ≥0∞, ∏ i, F i = (∏ j, F (g₀ j)) * ∏ j, F (g₁ j) := by
  let e₀ := (Fintype.equivFin {i // (c i).isSome}).symm
  let e₁ := (Fintype.equivFin {i // ¬ (c i).isSome}).symm
  refine ⟨_, _, fun j => (e₀ j).1, fun j => (e₁ j).1, fun j => (c (e₀ j).1).get (e₀ j).2, Subtype.val_injective.comp e₀.injective,
    Subtype.val_injective.comp e₁.injective, fun j => (Option.some_get _).symm, fun j => Option.not_isSome_iff_eq_none.1 (e₁ j).2, fun F => ?_⟩
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => (c i).isSome = true) F]
  exact congrArg₂ _ (e₀.prod_comp fun i => F i.1).symm (e₁.prod_comp fun i => F i.1).symm

variable {a : Bool} {r : ℝ} {m m₀ m₁ n : ℕ}

/-- The part of the test behind the passage, as a function of the frozen path and of the readouts behind the passage. -/
def ups (a : Bool) (r : ℝ) (τ : Tst n) (g : Fin m → Fin n) (h : Rd → ℝ≥0∞) (f : LengthPath) (x : Rd) : ℝ≥0∞ :=
  (late τ g f (hit a r f).toNNReal).θ x.1 *
    (∏ j, x.2.1 ((late τ g f (hit a r f).toNNReal).p x.1 j) ⟨τ.G (g j), τ.iG (g j)⟩) * h x

/-- From the start of an exploration: a test. -/
theorem ups_start {τ : Tst n} {g : Fin m → Fin n} {f : LengthPath} {e : ℝ≥0} (hf : hit a r f = e)
    (hl : ∀ v, τ.θ v ≠ 0 → ∀ j, hit a r v < (τ.p v (g j)).1) (h : Rd → ℝ≥0∞) (E : S05.E) :
    ups a r τ g h f (rd E 0) = (late τ g f e).W E * h (rd E 0) := by
  have e1 : (rd E 0).1 = E.lengths := shift_zero _
  unfold ups Tst.W
  rw [hf, ENNReal.toNNReal_coe, e1]
  by_cases h0 : (late τ g f e).θ E.lengths = 0
  · rw [h0, zero_mul, zero_mul, zero_mul, zero_mul]
  congr 2
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : 0 < ((late τ g f e).p E.lengths j).1 := by
    rw [(late_ne h0).2.2 j]; exact tsub_pos_of_lt (late_pos hf hl h0 j)
  show (if 0 < ((late τ g f e).p E.lengths j).1 then jumpPayload E (0 + ((late τ g f e).p E.lengths j).1, ((late τ g f e).p E.lengths j).2) (τ.G (g j)) else 0) = _
  rw [ite_eq_left h1, zero_add]; rfl

/-- At the passage of an exploration: the rest of the test. -/
theorem ups_pass {τ : Tst n} {g : Fin m → Fin n} {E : S05.E} {e : ℝ≥0} (hf : hit a r E.lengths = e)
    (hl : ∀ v, τ.θ v ≠ 0 → ∀ j, hit a r v < (τ.p v (g j)).1) (h : Rd → ℝ≥0∞) :
    ups a r τ g h (fr a r E.lengths) (rd E e) = τ.θ E.lengths * (∏ j, jumpPayload E (τ.p E.lengths (g j)) (τ.G (g j))) * h (rd E e) := by
  have hc : (shiftL E.lengths e).val 0 = (fr a r E.lengths).val e := by
    rw [shiftL_val, add_zero]; exact agree_fr hf e le_rfl
  have hθ : (late τ g (fr a r E.lengths) e).θ (shiftL E.lengths e) = τ.θ E.lengths := by
    show (if _ then _ else _) = _
    rw [ite_eq_left hc, glue_fr hf]
  have hp : ∀ j, (late τ g (fr a r E.lengths) e).p (shiftL E.lengths e) j = ((τ.p E.lengths (g j)).1 - e, (τ.p E.lengths (g j)).2) := fun j => by
    show (if _ then _ else _) = _
    rw [ite_eq_left hc, glue_fr hf]
  have e1 : (rd E e).1 = shiftL E.lengths e := rfl
  unfold ups
  rw [hit_fr hf, ENNReal.toNNReal_coe, e1, hθ]
  by_cases h0 : τ.θ E.lengths = 0
  · rw [h0, zero_mul, zero_mul, zero_mul, zero_mul]
  congr 2
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : e < (τ.p E.lengths (g j)).1 := by
    have := hl _ h0 j
    rwa [hf, ENNReal.coe_lt_coe] at this
  rw [hp]
  show (if 0 < (τ.p E.lengths (g j)).1 - e then jumpPayload E (e + ((τ.p E.lengths (g j)).1 - e), (τ.p E.lengths (g j)).2) (τ.G (g j)) else 0) = _
  rw [ite_eq_left (tsub_pos_of_lt h1), add_tsub_cancel_of_le h1.le]

/-- **The factorization** of a test with a known selection. -/
theorem W_split {ρ : Frac} {w : P470.Word} {τ : Tst n} {c : Fin n → Option ℕ} (hs : ∀ v, τ.θ v ≠ 0 → Sel a (ρ.1 : ℝ) τ c v) (hO : τ.Ok (wt ((a, ρ) :: w)))
    {g₀ : Fin m₀ → Fin n} {g₁ : Fin m₁ → Fin n} {k : Fin m₀ → ℕ} (i₀ : Function.Injective g₀) (c₀ : ∀ j, c (g₀ j) = some (k j))
    (hl : ∀ v, τ.θ v ≠ 0 → ∀ j, hit a (ρ.1 : ℝ) v < (τ.p v (g₁ j)).1)
    (hF : ∀ F : Fin n → ℝ≥0∞, ∏ i, F i = (∏ j, F (g₀ j)) * ∏ j, F (g₁ j))
    {E : S05.E} {e : ℝ≥0} (he : hit a (ρ.1 : ℝ) E.lengths = e) (hv : E.lengths.val e ∈ positiveSplits) (h : Rd → ℝ≥0∞) :
    τ.W E * h (rd E e) = (early a (ρ.1 : ℝ) τ g₀ k).W E * ups a (ρ.1 : ℝ) τ g₁ h (fr a (ρ.1 : ℝ) E.lengths) (rd E e) := by
  rw [ups_pass he hl]
  unfold Tst.W
  by_cases h0 : τ.θ E.lengths = 0
  · simp only [h0, zero_mul, mul_zero]
  have hS := hs _ h0
  have hn : ∀ j, nth (fr a (ρ.1 : ℝ) E.lengths) (k j) = τ.p E.lengths (g₀ j) ∧ (τ.p E.lengths (g₀ j)).1 ≤ e := fun j => by
    have h1 := hS (g₀ j)
    rw [c₀ j] at h1
    have h2 := h1.1
    rw [he, ENNReal.coe_le_coe] at h2
    exact ⟨h1.2.1, h2⟩
  obtain ⟨t, -, -, j1, j2⟩ := hO _ h0
  have hC : Cond a (ρ.1 : ℝ) k E.lengths := by
    unfold Cond
    rw [he, ENNReal.toNNReal_coe]
    refine ⟨ENNReal.coe_lt_top, hv, fun i j hij => ?_, fun j => ?_⟩
    · have hij' : nth (fr a (ρ.1 : ℝ) E.lengths) (k i) = nth (fr a (ρ.1 : ℝ) E.lengths) (k j) := hij
      rw [(hn i).1, (hn j).1] at hij'
      exact i₀ (j1 hij')
    · rw [(hn j).1]
      exact ⟨(j2 _).1, (hn j).2, (j2 _).2.2⟩
  have hθ : (early a (ρ.1 : ℝ) τ g₀ k).θ E.lengths = 1 := ite_eq_left hC
  have hP : ∏ j, jumpPayload E ((early a (ρ.1 : ℝ) τ g₀ k).p E.lengths j) ((early a (ρ.1 : ℝ) τ g₀ k).G j) =
      ∏ j, jumpPayload E (τ.p E.lengths (g₀ j)) (τ.G (g₀ j)) := Finset.prod_congr rfl fun j _ => by
    show jumpPayload E (nth (fr a (ρ.1 : ℝ) E.lengths) (k j)) (τ.G (g₀ j)) = _
    rw [(hn j).1]
  rw [hθ, hP, one_mul, hF fun i => jumpPayload E (τ.p E.lengths i) (τ.G i)]
  ring

/-! ### The two last factors -/

def postH (w : P470.Word) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (x : Rd) : ℝ≥0∞ := x.2.2.1 (wt w x.1).toNNReal Φ
def intH (w : P470.Word) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (x : Rd) : ℝ≥0∞ := jInt 2 (ctest 2 Φ) (x.1.val (wt w x.1).toNNReal)

theorem postH_start (w : P470.Word) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (E : S05.E) : postH w Φ (rd E 0) = postValue E (wt w E.lengths).toNNReal (ctest 2 Φ) := by
  show postValue E (0 + (wt w (shiftL E.lengths 0)).toNNReal) _ = _
  rw [zero_add, shift_zero]
theorem intH_start (w : P470.Word) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (E : S05.E) : intH w Φ (rd E 0) = jInt 2 (ctest 2 Φ) (E.lengths.val (wt w E.lengths).toNNReal) := by
  show jInt 2 _ ((shiftL E.lengths 0).val (wt w (shiftL E.lengths 0)).toNNReal) = _
  rw [shift_zero]

/-- The time of the longer word, always finite. -/
def tm (a : Bool) (ρ : Frac) (w : P470.Word) (v : LengthPath) : ℝ≥0 :=
  (hit a (ρ.1 : ℝ) v).toNNReal + (wt w (shiftL v (hit a (ρ.1 : ℝ) v).toNNReal)).toNNReal

theorem measurable_tm (a : Bool) (ρ : Frac) (w : P470.Word) : Measurable (tm a ρ w) :=
  (measurable_hit a _).ennreal_toNNReal.add ((measurable_wt w).comp (measurable_shiftL measurable_id (measurable_hit a _).ennreal_toNNReal)).ennreal_toNNReal

theorem tm_eq {ρ : Frac} {w : P470.Word} {v : LengthPath} {t : ℝ≥0} (h : wt ((a, ρ) :: w) v = t) : tm a ρ w v = t := by
  obtain ⟨e, s, h1, h2, h3⟩ := wt_split h
  unfold tm; rw [h1, ENNReal.toNNReal_coe, h2, ENNReal.toNNReal_coe, h3]

end CriticalFK.P766.J.P857
