import CriticalFK.P587Cost
import CriticalFK.P587Tail

/-! The mass of a main event together with all charges at fixed bases. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P587
open I01 F14 S19 S21 P574

variable {d : ℕ}

/-- All charges hold and their targets are separated. -/
def allCharges (s : Scales) (t : Fin d → ℤ) (L C c α : ℝ) (Y : Finset (AuxiliaryCharge d)) :
    Set HelperSample :=
  {x | ∀ y ∈ Y, AuxiliaryTest (witness s t x) s L C c α y.base y.probe y.level y.tag ∧
    ∀ y' ∈ Y, Split s t L c y y' (reading s t x y) (reading s t x y')}

lemma card_image_factor {X Z W : Type*} [DecidableEq Z] [DecidableEq W] [Inhabited W]
    (Y : Finset X) (g : X → Z) (f : X → W) (h : ∀ y ∈ Y, ∀ y' ∈ Y, g y = g y' → f y = f y') :
    (Y.image f).card ≤ (Y.image g).card := by
  have hsub : Y.image f ⊆ (Y.image g).image fun z =>
      if he : ∃ y ∈ Y, g y = z then f he.choose else default := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hv
    have he : ∃ y' ∈ Y, g y' = g y := ⟨y,hy,rfl⟩
    refine Finset.mem_image.2 ⟨g y,Finset.mem_image_of_mem g hy,?_⟩
    simp only [he, dite_true]
    exact h _ he.choose_spec.1 _ hy he.choose_spec.2
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma prod_exp (C : ℝ≥0∞) (hC : C < ∞) (I : Finset ℕ) (b κ : ℝ) (m : ℕ → ℕ) :
    ∏ n ∈ I, (C * ENNReal.ofReal (Real.exp (b - κ * m n))) ≤
      ENNReal.ofReal (Real.exp ((b + Real.log (max 1 C.toReal)) * I.card -
        κ * (∑ n ∈ I, m n : ℕ))) := by
  have h1 : (0:ℝ) < max 1 C.toReal := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h2 : C ≤ ENNReal.ofReal (Real.exp (Real.log (max 1 C.toReal))) := by
    rw [Real.exp_log h1, ← ENNReal.ofReal_toReal hC.ne]
    exact ENNReal.ofReal_le_ofReal (by
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; exact le_max_right _ _)
  calc _ ≤ ∏ n ∈ I, ENNReal.ofReal (Real.exp (Real.log (max 1 C.toReal) + (b - κ * m n))) := by
        refine Finset.prod_le_prod' fun n _ => ?_
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul_left h2 _
    _ = ENNReal.ofReal (Real.exp (∑ n ∈ I, (Real.log (max 1 C.toReal) + (b - κ * m n)))) := by
        rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    _ = _ := by
        congr 2
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
          ← Finset.mul_sum]
        push_cast
        simp only [nsmul_eq_mul]
        ring

section Main
variable {s : Scales} {t : Fin d → ℤ} {L C c α M A b κ : ℝ} {p₀ p : ℕ}
  {Y : Finset (AuxiliaryCharge d)} {C' : ℝ≥0∞}

lemma index_congr {x x' : HelperSample} (hp : x.main.1 = x'.main.1)
    (hw : x.main.word = x'.main.word) (y : AuxiliaryCharge d) :
    runIndex s t x y = runIndex s t x' y := by
  unfold runIndex; rw [child_congr hp hw]

lemma perimeter_ae (d p : ℕ) : ∀ᵐ x ∂helperLaw d p, x.main.1 = p := by
  have h := finite_perimeter p
  rw [← helper_marginal d p] at h
  exact ae_of_ae_map (measurable_of_countable _).aemeasurable h

/-- The charges, given the main word. -/
theorem word_mass (hd : 0 < d) (hF : Fresh C' p₀) (hC' : C' < ∞)
    [IsProbabilityMeasure (finiteBalancedLaw p)] (hpp : 0 < p) (hC : 0 < C)
    (hP : Plan s t L C c α M A p₀ Y) (hb0 : 0 ≤ b)
    (hb : ∀ (q : PathRequests) (m Ko Ki : ℕ), q.Placed s d 0 Ko Ki C c L M A → Inside q s m →
      rawIntegral m (fun z => if q.Tests s C c z then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (b - κ * (Ko+Ki : ℕ)))) {N₀ : ℕ}
    (hN : (Y.image fun y => (y.probe,y.base)).card ≤ N₀)
    (htag : ∀ y ∈ Y, ∀ y' ∈ Y, y.probe = y'.probe → y.base = y'.base → y.tag = y'.tag)
    (w : Word) :
    helperLaw d p {x | x.main.word = w ∧ x ∈ allCharges s t L C c α Y} ≤
      ENNReal.ofReal (Real.exp ((b + Real.log (max 1 C'.toReal)) * N₀ - κ * Y.card)) *
        helperLaw d p {x | x.main.word = w} := by
  by_cases he : ∃ x₁ : HelperSample, x₁.main.1 = p ∧ x₁.main.word = w ∧
      x₁ ∈ allCharges s t L C c α Y
  swap
  · refine le_of_eq_of_le ?_ zero_le
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 (perimeter_ae d p))
    exact fun hc => he ⟨x,hc,hx.1,hx.2⟩
  obtain ⟨x₁,hp₁,hw₁,hx₁⟩ := he
  set I := Y.image (runIndex s t x₁) with hI
  have hread : ∀ y ∈ Y, ∃ sl q pos, Reads x₁ t (s.r y.probe) y.base y.tag sl q pos := fun y hy =>
    reads_of_available (test_margin (hx₁ y hy).1).1
  have hcard : I.card ≤ N₀ := by
    refine (card_image_factor Y (fun y => (y.probe,y.base)) _ fun y hy y' hy' h => ?_).trans hN
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    unfold runIndex
    rw [htag y hy y' hy' h1 h2, h1, h2]
  have hsum : ∑ n ∈ I, (Y.filter fun y => runIndex s t x₁ y = n).card = Y.card :=
    (Finset.card_eq_sum_card_image _ _).symm
  have h1 := product_bound hF hpp hd t w (runEvent s t L C c α Y)
    (fun n => ENNReal.ofReal (Real.exp
      (b - κ * (Y.filter fun y => runIndex s t x₁ y = n).card))) I ?_ ?_ ?_
  · have h0 : {x : HelperSample | x.main.word = w ∧ x ∈ allCharges s t L C c α Y} ⊆
        {x | x.main.word = w ∧ ∀ n ∈ I, x ∈ runEvent s t L C c α Y n} := fun x hx =>
      ⟨hx.1,fun n _ y hy _ => ⟨(hx.2 y hy).1,fun y' hy' _ => (hx.2 y hy).2 y' hy'⟩⟩
    refine le_trans (measure_mono h0) (h1.trans (mul_le_mul_left ?_ _))
    refine (prod_exp C' hC' I b κ _).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    rw [hsum]
    have h2 : 0 ≤ b + Real.log (max 1 C'.toReal) :=
      add_nonneg hb0 (Real.log_nonneg (le_max_left _ _))
    have h3 : (I.card : ℝ) ≤ N₀ := by exact_mod_cast hcard
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left h3 h2) _
  · intro n hn
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨sl,q,pos,h⟩ := hread y hy
    exact index_lt h.path (hw₁ ▸ child_le h)
  · exact fun n _ => runEvent_shared w p n
  · intro n hn x₀ hx₀ hp₀ hw₀
    obtain ⟨y,hy,hyn⟩ := Finset.mem_image.1 hn
    have hidx : ∀ y, runIndex s t x₀ y = runIndex s t x₁ y :=
      index_congr (hp₀.trans hp₁.symm) (hw₀.trans hw₁.symm)
    have := run_cost hC hP hb hx₀ hp₀ hw₀ ⟨y,hy,(hidx y).trans hyn⟩
    simp only [hidx] at this
    exact this

/-- The charges together with an event of the main increments. -/
theorem charged_mass (hd : 0 < d) (hF : Fresh C' p₀) (hC' : C' < ∞)
    [IsProbabilityMeasure (finiteBalancedLaw p)] (hpp : 0 < p) (hC : 0 < C)
    (hP : Plan s t L C c α M A p₀ Y) (hb0 : 0 ≤ b)
    (hb : ∀ (q : PathRequests) (m Ko Ki : ℕ), q.Placed s d 0 Ko Ki C c L M A → Inside q s m →
      rawIntegral m (fun z => if q.Tests s C c z then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (b - κ * (Ko+Ki : ℕ)))) {N₀ : ℕ}
    (hN : (Y.image fun y => (y.probe,y.base)).card ≤ N₀)
    (htag : ∀ y ∈ Y, ∀ y' ∈ Y, y.probe = y'.probe → y.base = y'.base → y.tag = y'.tag)
    (E : Set (Fin (F14.segmentBudget p) → S08.RawMove)) :
    helperLaw d p {x | (fun i : Fin (F14.segmentBudget p) => x.main.increment i) ∈ E ∧
        x ∈ allCharges s t L C c α Y} ≤
      ENNReal.ofReal (Real.exp ((b + Real.log (max 1 C'.toReal)) * N₀ - κ * Y.card)) *
        finiteBalancedLaw p {z | (fun i : Fin (F14.segmentBudget p) => z.increment i) ∈ E} := by
  have hsplit : ∀ B : Set HelperSample, helperLaw d p B =
      ∑' w : Word, helperLaw d p (B ∩ {x | x.main.word = w}) := by
    intro B
    rw [← measure_iUnion ?_ fun _ => .of_discrete]
    · congr 1; ext x; simp
    · intro w w' h
      rw [Function.onFun, Set.disjoint_left]
      exact fun x h1 h2 => h (h1.2.symm.trans h2.2)
  have hm : finiteBalancedLaw p {z | (fun i : Fin (F14.segmentBudget p) => z.increment i) ∈ E} =
      helperLaw d p {x | (fun i : Fin (F14.segmentBudget p) => x.main.increment i) ∈ E} := by
    rw [← helper_marginal d p, Measure.map_apply (measurable_of_countable _) .of_discrete]; rfl
  rw [hm, hsplit, hsplit {x | (fun i : Fin (F14.segmentBudget p) => x.main.increment i) ∈ E},
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  have e1 : {x : HelperSample | (fun i : Fin (F14.segmentBudget p) => x.main.increment i) ∈ E ∧
      x ∈ allCharges s t L C c α Y} ∩ {x | x.main.word = w} = {x | x.main.word = w ∧
        x ∈ allCharges s t L C c α Y ∧
          (fun i : Fin (F14.segmentBudget p) => x.main.increment i) ∈ E} := by
    ext x; exact ⟨fun h => ⟨h.2,h.1.2,h.1.1⟩,fun h => ⟨⟨h.2.2,h.2.1⟩,h.1⟩⟩
  have e2 : {x : HelperSample | (fun i : Fin (F14.segmentBudget p) => x.main.increment i) ∈ E} ∩
      {x | x.main.word = w} = {x | x.main.word = w ∧ x ∈ (univ : Set HelperSample) ∧
          (fun i : Fin (F14.segmentBudget p) => x.main.increment i) ∈ E} := by
    ext x; exact ⟨fun h => ⟨h.2,trivial,h.1⟩,fun h => ⟨h.2.2,h.1⟩⟩
  rw [e1, e2, main_independent _ w (fun z l ω => ?_) E, main_independent univ w
    (fun _ _ _ => Iff.rfl) E, ← mul_assoc]
  · have h0 : {x : HelperSample | x.main.word = w} ⊆ {x | x.main.word = w ∧
        x ∈ (univ : Set HelperSample)} := fun x hx => ⟨hx,trivial⟩
    exact mul_le_mul_left ((word_mass hd hF hC' hpp hC hP hb0 hb hN htag w).trans
      (mul_le_mul_right (measure_mono h0) _)) _
  · have hr : ∀ y, reading s t (withTapes d z ω) y =
        reading s t (withTapes d (⟨z.1,z.2.1,l⟩ : FiniteBalancedSample) ω) y := fun _ => rfl
    refine forall₂_congr fun y _ => and_congr ?_ (forall₂_congr fun y' _ => by rw [hr, hr])
    exact ⟨test_congr (hr y),test_congr (hr y).symm⟩

end Main

end CriticalFK.P587
