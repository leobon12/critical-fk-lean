import CriticalFK.P129Compare

/-! P129. Kernels which are symmetric sums `∑ cⱼ fⱼ(z) gⱼ(w)`, and kernels `Re F(φ z + ψ w)` with `F`
a power series, have signed expansions. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P129

theorem le_one_mul {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_of_le_one_left hy0 hx).trans hy

namespace Expn

variable {V : Window} {ι κ : Type}

/-- Polarization. -/
def ofBilin (c : ι → ℝ) (f g : ι → ℂ → ℝ) (hc : Summable fun i => √|c i|)
    (hf : ∀ i, ContinuousOn (f i) (points V)) (hg : ∀ i, ContinuousOn (g i) (points V))
    (hf1 : ∀ i, ∀ z ∈ points V, |f i z| ≤ 1) (hg1 : ∀ i, ∀ z ∈ points V, |g i z| ≤ 1) :
    Expn V (ι × Bool) where
  a p := √|c p.1|
  s p := if 0 ≤ c p.1 then p.2 else !p.2
  e p z := if p.2 then (f p.1 z + g p.1 z) / 2 else (f p.1 z - g p.1 z) / 2
  nonneg _ := Real.sqrt_nonneg _
  summ := by
    refine (summable_prod_of_nonneg fun p => Real.sqrt_nonneg _).2 ⟨fun i => (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Fintype.sum_bool]
    exact hc.add hc
  cont p := by
    rcases p with ⟨i, b⟩
    cases b
    · simpa using ((hf i).sub (hg i)).div_const 2
    · simpa using ((hf i).add (hg i)).div_const 2
  bdd p z hz := by
    have h1 := abs_le.1 (hf1 p.1 z hz)
    have h2 := abs_le.1 (hg1 p.1 z hz)
    rcases p with ⟨i, b⟩
    cases b
    · simp only [Bool.false_eq_true, ite_false]; exact abs_le.2 ⟨by linarith, by linarith⟩
    · simp only [ite_true]; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem ofBilin_ker {c : ι → ℝ} {f g : ι → ℂ → ℝ} (hc : Summable fun i => √|c i|)
    (hf : ∀ i, ContinuousOn (f i) (points V)) (hg : ∀ i, ContinuousOn (g i) (points V))
    (hf1 : ∀ i, ∀ z ∈ points V, |f i z| ≤ 1) (hg1 : ∀ i, ∀ z ∈ points V, |g i z| ≤ 1)
    {D : ℂ → ℂ → ℝ} (hD : ∀ z ∈ points V, ∀ w ∈ points V, HasSum (fun i => c i * (f i z * g i w)) (D z w))
    (hs : ∀ z ∈ points V, ∀ w ∈ points V, D z w = D w z) {z w : ℂ} (hz : z ∈ points V) (hw : w ∈ points V) :
    (ofBilin c f g hc hf hg hf1 hg1).ker z w = D z w := by
  have h1 := ((hD z hz w hw).add (hD w hw z hz)).div_const 2
  have e1 : (D z w + D w z) / 2 = D z w := by rw [hs w hw z hz]; ring
  rw [e1] at h1
  set E := ofBilin c f g hc hf hg hf1 hg1 with hE
  have hS : Summable fun p : ι × Bool => E.sgn p * E.a p ^ 2 * (E.e p z * E.e p w) := by
    refine Summable.of_norm_bounded E.summ_sq fun p => ?_
    rw [norm_mul, norm_mul, norm_mul (E.e p z), Real.norm_eq_abs (E.sgn p), E.abs_sgn, one_mul,
      Real.norm_eq_abs (E.a p ^ 2), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (le_one_mul (E.bdd p z hz) (abs_nonneg _) (E.bdd p w hw))
  unfold ker
  rw [hS.tsum_prod' fun i => (hasSum_fintype _).summable, ← h1.tsum_eq]
  refine tsum_congr fun i => ?_
  rw [tsum_fintype, Fintype.sum_bool]
  have e2 : √|c i| ^ 2 = |c i| := Real.sq_sqrt (abs_nonneg _)
  rcases le_or_gt 0 (c i) with h | h
  · simp only [sgn, hE, ofBilin, h, ite_true, e2, Bool.false_eq_true, ite_false]
    rw [abs_of_nonneg h]; ring
  · simp only [sgn, hE, ofBilin, not_le.2 h, ite_true, e2, Bool.false_eq_true, ite_false,
      Bool.not_true, Bool.not_false]
    rw [abs_of_neg h]; ring

/-- The union of two expansions. -/
def add (E : Expn V ι) (F : Expn V κ) : Expn V (ι ⊕ κ) where
  a := Sum.elim E.a F.a
  s := Sum.elim E.s F.s
  e := Sum.elim E.e F.e
  nonneg := by rintro (i | i); exacts [E.nonneg i, F.nonneg i]
  summ := (E.summ.hasSum.sum (f := Sum.elim E.a F.a) F.summ.hasSum).summable
  cont := by rintro (i | i); exacts [E.cont i, F.cont i]
  bdd := by rintro (i | i); exacts [E.bdd i, F.bdd i]

theorem ker_summable (E : Expn V ι) {z w : ℂ} (hz : z ∈ points V) (hw : w ∈ points V) :
    Summable fun p => E.sgn p * E.a p ^ 2 * (E.e p z * E.e p w) := by
  refine Summable.of_norm_bounded E.summ_sq fun p => ?_
  rw [norm_mul, norm_mul, norm_mul (E.e p z), Real.norm_eq_abs (E.sgn p), E.abs_sgn, one_mul,
    Real.norm_eq_abs (E.a p ^ 2), abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (le_one_mul (E.bdd p z hz) (abs_nonneg _) (E.bdd p w hw))

theorem add_ker (E : Expn V ι) (F : Expn V κ) {z w : ℂ} (hz : z ∈ points V) (hw : w ∈ points V) :
    (E.add F).ker z w = E.ker z w + F.ker z w := by
  refine HasSum.tsum_eq ?_
  exact (E.ker_summable hz hw).hasSum.sum
    (f := fun p => (E.add F).sgn p * (E.add F).a p ^ 2 * ((E.add F).e p z * (E.add F).e p w))
    (F.ker_summable hz hw).hasSum

end Expn

/-- A kernel has a signed expansion on the window. -/
def HasExpn (V : Window) (D : ℂ → ℂ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (E : Expn V ι), ∀ z ∈ points V, ∀ w ∈ points V, E.ker z w = D z w

variable {V : Window} {D D' : ℂ → ℂ → ℝ}

theorem HasExpn.add (h : HasExpn V D) (h' : HasExpn V D') : HasExpn V fun z w => D z w + D' z w := by
  obtain ⟨ι, _, E, hE⟩ := h
  obtain ⟨κ, _, F, hF⟩ := h'
  exact ⟨ι ⊕ κ, inferInstance, E.add F, fun z hz w hw => by rw [E.add_ker F hz hw, hE z hz w hw, hF z hz w hw]⟩

theorem HasExpn.congr (h : HasExpn V D) (e : ∀ z ∈ points V, ∀ w ∈ points V, D z w = D' z w) : HasExpn V D' := by
  obtain ⟨ι, _, E, hE⟩ := h
  exact ⟨ι, ‹_›, E, fun z hz w hw => (hE z hz w hw).trans (e z hz w hw)⟩

theorem hasExpn_bilin {ι : Type} [Countable ι] {c : ι → ℝ} {f g : ι → ℂ → ℝ} (hc : Summable fun i => √|c i|)
    (hf : ∀ i, ContinuousOn (f i) (points V)) (hg : ∀ i, ContinuousOn (g i) (points V))
    (hf1 : ∀ i, ∀ z ∈ points V, |f i z| ≤ 1) (hg1 : ∀ i, ∀ z ∈ points V, |g i z| ≤ 1)
    (hD : ∀ z ∈ points V, ∀ w ∈ points V, HasSum (fun i => c i * (f i z * g i w)) (D z w))
    (hs : ∀ z ∈ points V, ∀ w ∈ points V, D z w = D w z) : HasExpn V D :=
  ⟨ι × Bool, inferInstance, _, fun _ hz _ hw => Expn.ofBilin_ker hc hf hg hf1 hg1 hD hs hz hw⟩

/-- A kernel of rank two. -/
theorem hasExpn_sum {f : ℂ → ℝ} (hf : ContinuousOn f (points V)) {M : ℝ} (hM : ∀ z ∈ points V, |f z| ≤ M) :
    HasExpn V fun z w => f z + f w := by
  have h0 : 0 < |M| + 1 := by positivity
  have hb : ∀ z ∈ points V, |f z / (|M| + 1)| ≤ 1 := fun z hz => by
    rw [abs_div, abs_of_pos h0, div_le_one h0]
    linarith [hM z hz, le_abs_self M]
  refine hasExpn_bilin (ι := Bool) (c := fun _ => |M| + 1) (f := fun b z => if b then f z / (|M| + 1) else 1)
    (g := fun b z => if b then 1 else f z / (|M| + 1)) (hasSum_fintype _).summable ?_ ?_ ?_ ?_ ?_
    fun z _ w _ => add_comm _ _
  · rintro (_ | _) <;> simp [continuousOn_const, hf.div_const]
  · rintro (_ | _) <;> simp [continuousOn_const, hf.div_const]
  · rintro (_ | _) z hz <;> simp [hb z hz]
  · rintro (_ | _) z hz <;> simp [hb z hz]
  · intro z _ w _
    have := hasSum_fintype fun b : Bool => (|M| + 1) * ((if b then f z / (|M| + 1) else 1) *
      if b then 1 else f w / (|M| + 1))
    rw [Fintype.sum_bool] at this
    simp only [ite_true, Bool.false_eq_true, ite_false, mul_one, one_mul] at this
    rwa [mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne'] at this

theorem hasExpn_const (c : ℝ) : HasExpn V fun _ _ => c :=
  (hasExpn_sum (f := fun _ => c / 2) continuousOn_const (M := |c / 2|) fun _ _ => le_rfl).congr
    fun _ _ _ _ => by ring

end CriticalFK.P129
