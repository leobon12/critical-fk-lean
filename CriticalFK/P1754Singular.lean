import CriticalFK.P1428Analysis
import CriticalFK.P160Explore
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! P1754: Gaussian integrals over an affine fibre a + L t against a product of singular factors
|u_k|^(-3/4), one for each coordinate k of a set Q. If the coordinates of a subset vanish together on
the fibre only for special a, the integral is bounded away from these a. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1754
open P1428

/-- The singular factor of one coordinate; it is ∞ at 0. -/
def sing (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal |x| ^ (-(3/4) : ℝ)

theorem sing_measurable : Measurable sing := by unfold sing; fun_prop

theorem sing_le {x η : ℝ} (h : η ≤ |x|) : sing x ≤ ENNReal.ofReal η ^ (-(3/4) : ℝ) :=
  by
  unfold sing
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by norm_num)

theorem sing_fin {η : ℝ} (hη : 0 < η) : ENNReal.ofReal η ^ (-(3/4) : ℝ) ≠ ∞ := by
  rw [ENNReal.ofReal_rpow_of_pos hη]; exact ENNReal.ofReal_ne_top

def bell (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-x ^ 2 / 2))

theorem bell_measurable : Measurable bell := by unfold bell; fun_prop

theorem bell_le (x : ℝ) : bell x ≤ 1 := by
  unfold bell
  rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
  nlinarith [sq_nonneg x]

theorem bell_lintegral : ∫⁻ x, bell x < ∞ := by
  have h := (integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)).lintegral_lt_top
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) h
  unfold bell; congr 2; ring

theorem sing_unit : ∫⁻ x in Ioc (0:ℝ) 1, sing x < ∞ := by
  have h : IntegrableOn (fun x : ℝ => x ^ (-(3/4) : ℝ)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_) h.lintegral_lt_top
  simp only [sing]
  rw [abs_of_pos hx.1, ENNReal.ofReal_rpow_of_pos hx.1]

theorem sing_even (x : ℝ) : sing (-x) = sing x := by unfold sing; rw [abs_neg]

theorem singular_lintegral : ∫⁻ x, bell x * sing x < ∞ := by
  have h0 : ∫⁻ x in Ico (-1:ℝ) 0, sing x = ∫⁻ x in Ioc (0:ℝ) 1, sing x := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (s := Ioc (0:ℝ) 1) measurableSet_Ioc sing_measurable
    rw [← h]
    have e : (Neg.neg ⁻¹' Ioc (0:ℝ) 1) = Ico (-1) 0 := by 
      ext x; simp only [mem_preimage, mem_Ioc, mem_Ico]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [e]
    exact lintegral_congr fun x => (sing_even x).symm
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  have hb : ∀ᵐ x : ℝ, bell x * sing x ≤ (Ico (-1:ℝ) 0).indicator sing x +
      ((Ioc (0:ℝ) 1).indicator sing x + bell x) := by
    filter_upwards [hz] with x hx
    by_cases h1 : 1 ≤ |x|
    · refine le_trans ?_ (le_add_self.trans le_add_self)
      refine mul_le_of_le_one_right zero_le ((sing_le h1).trans ?_)
      simp
    · rw [not_le, abs_lt] at h1
      rcases lt_or_gt_of_ne hx with h | h
      · rw [indicator_of_mem (show x ∈ Ico (-1:ℝ) 0 from ⟨h1.1.le, h⟩)]
        exact (mul_le_of_le_one_left zero_le (bell_le x)).trans le_self_add
      · rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨h, h1.2.le⟩)]
        exact (mul_le_of_le_one_left zero_le (bell_le x)).trans (le_self_add.trans le_add_self)
  refine (lintegral_mono_ae hb).trans_lt ?_
  rw [lintegral_add_left (sing_measurable.indicator measurableSet_Ico),
    lintegral_add_left (sing_measurable.indicator measurableSet_Ioc),
    lintegral_indicator measurableSet_Ico, lintegral_indicator measurableSet_Ioc, h0]
  exact ENNReal.add_lt_top.2 ⟨sing_unit, ENNReal.add_lt_top.2 ⟨sing_unit, bell_lintegral⟩⟩

theorem volume_prod_lintegral {κ : Type} [Fintype κ] (f : κ → ℝ → ℝ≥0∞) (hf : ∀ k, Measurable (f k)) :
    ∫⁻ x : κ → ℝ, ∏ k, f k (x k) = ∏ k, ∫⁻ y, f k y := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hm : Measurable fun x : κ → ℝ => ∏ k, f k (x k) :=
    Finset.measurable_prod _ fun k _ => (hf k).comp (measurable_pi_apply k)
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : κ => ℝ) e).lintegral_comp hm]
  have h1 : ∀ x : Fin (Fintype.card κ) → ℝ,
      ∏ k, f k (MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e x k) = ∏ i, f (e i) (x i) := by
    intro x
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [lintegral_congr h1, volume_pi, P160.lintegral_pi_prod _ (fun i => f (e i)) fun i => hf _]
  exact e.prod_comp fun k => ∫⁻ y, f k y

/-- A product test over all coordinates of a finite space. -/
theorem box_finite {κ : Type} [Fintype κ] (J : κ → Prop) :
    ∫⁻ x : κ → ℝ, ∏ k, bell (x k) * (if J k then sing (x k) else 1) < ∞ := by
  have hm : ∀ k, Measurable fun x : ℝ => bell x * (if J k then sing x else 1) := fun k => by
    by_cases h : J k
    · simp only [h, ite_true]; exact bell_measurable.mul sing_measurable
    · simp only [h, ite_false, mul_one]; exact bell_measurable
  rw [volume_prod_lintegral _ hm]
  refine ENNReal.prod_lt_top fun k _ => ?_
  by_cases h : J k
  · simp only [h, ite_true]; exact singular_lintegral
  · simp only [h, ite_false, mul_one]; exact bell_lintegral

/-- Linear change of variables with a shift, up to a finite constant. -/
theorem affine_change {r : ℕ} {κ : Type} [Fintype κ] (T : (Fin r → ℝ) ≃ₗ[ℝ] (κ → ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (F : (κ → ℝ) → ℝ≥0∞), Measurable F → ∀ v,
      ∫⁻ t, F (v + T t) = C * ∫⁻ x, F x := by
  let Tc := T.toContinuousLinearEquiv
  have h1 : (Measure.map Tc volume).IsAddHaarMeasure :=
    Tc.isAddHaarMeasure_map _
  have h2 := Measure.isAddLeftInvariant_eq_smul (Measure.map Tc volume) (volume : Measure (κ → ℝ))
  refine ⟨_, ENNReal.coe_ne_top (r := Measure.addHaarScalarFactor (Measure.map Tc volume) volume),
    fun F hF v => ?_⟩
  have hTm : Measurable Tc := Tc.continuous.measurable
  calc ∫⁻ t, F (v + T t) = ∫⁻ x, F (v + x) ∂(Measure.map Tc volume) :=
        (lintegral_map (hF.comp (measurable_const_add v)) hTm).symm
    _ = _ := by
      conv_lhs => rw [h2]
      rw [lintegral_smul_measure, lintegral_add_left_eq_self F v]
      rfl

variable {r D : ℕ} (L : (Fin r → ℝ) →ₗ[ℝ] (Fin D → ℝ))

/-- Coordinate k along the fibre. -/
def coo (k : Fin D) : (Fin r → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj k).comp L

theorem coo_apply (k : Fin D) (t) : coo L k t = L t k := rfl

theorem independent_bound (hL : Function.Injective L) (J : Finset (Fin D))
    (hJ : LinearIndepOn ℝ (coo L) (J : Set (Fin D))) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ a : Fin D → ℝ,
      ∫⁻ t, (∏ k, bell ((a + L t) k)) * ∏ k ∈ J, sing ((a + L t) k) ≤ C := by
  obtain ⟨b, -, hJb, hsp, hb⟩ := exists_linearIndepOn_extension hJ (subset_univ _)
  let T : (Fin r → ℝ) →ₗ[ℝ] (b → ℝ) := LinearMap.pi fun k => coo L k.1
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    have h0 : ∀ f ∈ Submodule.span ℝ (coo L '' b), f t = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf => obtain ⟨k, hk, rfl⟩ := hf; exact congrFun ht ⟨k, hk⟩
      | zero => rfl
      | add f g _ _ h1 h2 => rw [LinearMap.add_apply, h1, h2, add_zero]
      | smul c f _ h1 => rw [LinearMap.smul_apply, h1, smul_zero]
    refine hL ?_
    rw [map_zero]
    exact funext fun k => h0 _ (hsp ⟨k, mem_univ k, rfl⟩)
  have hcard : Module.finrank ℝ (Fin r → ℝ) = Module.finrank ℝ (b → ℝ) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hT) ?_
    have h1 : LinearIndependent ℝ fun k : b => coo L k.1 := hb
    have h2 := h1.fintype_card_le_finrank
    have h3 : Module.finrank ℝ ((Fin r → ℝ) →ₗ[ℝ] ℝ) = Module.finrank ℝ (Fin r → ℝ) :=
      Subspace.dual_finrank_eq
    rw [h3] at h2
    simpa using h2
  obtain ⟨C, hC, hch⟩ := affine_change (T.linearEquivOfInjective hT hcard)
  let F : (b → ℝ) → ℝ≥0∞ := fun x => ∏ k, bell (x k) * (if k.1 ∈ J then sing (x k) else 1)
  have hF : Measurable F := by
    refine Finset.measurable_prod _ fun k _ => ?_
    by_cases h : k.1 ∈ J
    · simp only [h, ite_true]
      exact (bell_measurable.comp (measurable_pi_apply k)).mul
        (sing_measurable.comp (measurable_pi_apply k))
    · simp only [h, ite_false, mul_one]
      exact bell_measurable.comp (measurable_pi_apply k)
  have hFf : ∫⁻ x, F x ≠ ∞ := by
    refine ne_of_eq_of_ne (lintegral_congr fun x => ?_) (box_finite (fun k : b => k.1 ∈ J)).ne
    exact Finset.prod_congr rfl fun k _ => by congr
  refine ⟨C * ∫⁻ x, F x, ENNReal.mul_ne_top hC hFf, fun a => ?_⟩
  rw [← hch F hF fun k => a k.1]
  refine lintegral_mono fun t => ?_
  have e1 : ∀ k : b, ((fun k : b => a k.1) + (T.linearEquivOfInjective hT hcard) t) k =
      (a + L t) k.1 := fun k => rfl
  simp only [F, e1]
  rw [Finset.prod_mul_distrib]
  refine mul_le_mul' ?_ (le_of_eq ?_)
  · rw [← Fintype.prod_subtype_mul_prod_subtype (fun k => k ∈ b) fun k => bell ((a + L t) k)]
    exact mul_le_of_le_one_right zero_le (Finset.prod_le_one fun _ _ => bell_le _)
  · rw [← Finset.prod_filter]
    symm
    refine Finset.prod_bij (fun k _ => k.1) (fun k hk => (Finset.mem_filter.1 hk).2)
      (fun k _ k' _ h => Subtype.ext h)
      (fun k hk => ⟨⟨k, hJb hk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩) fun k _ => rfl


/-- **Locally bounded singular integrals.** `B` is a finite set of coefficient vectors which vanish on
the directions of the fibre; away from their hyperplanes the integral is bounded. -/
theorem singular_bound (hL : Function.Injective L) (Q : Finset (Fin D)) :
    ∃ B : Finset (Fin D → ℝ), (∀ w ∈ B, w ≠ 0 ∧ ∀ t, ∑ k, w k * L t k = 0) ∧
      ∀ η > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ a : Fin D → ℝ, (∀ w ∈ B, η ≤ |∑ k, w k * a k|) →
        ∫⁻ t, (∏ k, bell ((a + L t) k)) * ∏ k ∈ Q, sing ((a + L t) k) ≤ C := by
  have hdep : ∀ J : Finset (Fin D), ∃ w : Fin D → ℝ,
      ¬ LinearIndepOn ℝ (coo L) (J : Set (Fin D)) →
        w ≠ 0 ∧ (∀ k ∉ J, w k = 0) ∧ ∀ t, ∑ k, w k * L t k = 0 := by
    intro J
    by_cases h : LinearIndepOn ℝ (coo L) (J : Set (Fin D))
    · exact ⟨0, fun hn => absurd h hn⟩
    obtain ⟨f, hf, i, hi, hfi⟩ := not_linearIndepOn_finset_iff.1 h
    refine ⟨fun k => if k ∈ J then f k else 0, fun _ => ⟨fun h0 => hfi ?_, fun k hk => ite_eq_right hk,
      fun t => ?_⟩⟩
    · simpa [hi] using congrFun h0 i
    · have h1 := congrArg (fun g : (Fin r → ℝ) →ₗ[ℝ] ℝ => g t) hf
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, coo_apply,
        LinearMap.zero_apply] at h1
      refine Eq.trans ?_ h1
      simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  choose w hw using hdep
  let N : Finset (Finset (Fin D)) := Q.powerset.filter fun J : Finset (Fin D) => ¬ LinearIndepOn ℝ (coo L) (J : Set (Fin D))
  let G : Finset (Finset (Fin D)) := Q.powerset.filter fun J : Finset (Fin D) => LinearIndepOn ℝ (coo L) (J : Set (Fin D))
  refine ⟨N.image w, fun v hv => ?_, fun η hη => ?_⟩
  · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hv
    have h := hw J (Finset.mem_filter.1 hJ).2
    exact ⟨h.1, h.2.2⟩
  have hbd : ∀ J : Finset (Fin D), ∃ C : ℝ≥0∞, C ≠ ∞ ∧ (J ∈ G → ∀ a : Fin D → ℝ,
      ∫⁻ t, (∏ k, bell ((a + L t) k)) * ∏ k ∈ J, sing ((a + L t) k) ≤ C) := by
    intro J
    by_cases h : J ∈ G
    · obtain ⟨C, hC, h1⟩ := independent_bound L hL J (Finset.mem_filter.1 h).2
      exact ⟨C, hC, fun _ => h1⟩
    · exact ⟨0, ENNReal.zero_ne_top, fun hn => absurd hn h⟩
  choose C hC hCb using hbd
  let S : ℝ := ∑ J ∈ N, ∑ k, |w J k| + 1
  have hS : 0 < S := by positivity
  let θ := η / S
  have hθ : 0 < θ := by positivity
  let q : ℝ≥0∞ := max 1 (ENNReal.ofReal θ ^ (-(3/4) : ℝ))
  have hq : q ≠ ∞ := (max_lt ENNReal.one_lt_top (sing_fin hθ).lt_top).ne
  have hLm : Measurable L := L.continuous_of_finiteDimensional.measurable
  refine ⟨∑ J ∈ G, q ^ Q.card * C J, ENNReal.sum_ne_top.2 fun J _ =>
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hq) (hC J), fun a ha => ?_⟩
  -- the small coordinates are independent
  have hpt : ∀ t, (∏ k, bell ((a + L t) k)) * ∏ k ∈ Q, sing ((a + L t) k) ≤
      ∑ J ∈ G, q ^ Q.card * ((∏ k, bell ((a + L t) k)) * ∏ k ∈ J, sing ((a + L t) k)) := by
    intro t
    set u := a + L t with hu
    let J := Q.filter fun k => |u k| < θ
    have hJQ : J ⊆ Q := Finset.filter_subset _ _
    have hJ : J ∈ G := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hJQ, ?_⟩
      by_contra hn
      have hJN : J ∈ N := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hJQ, hn⟩
      obtain ⟨-, h2, h3⟩ := hw J hn
      have h4 := ha _ (Finset.mem_image_of_mem w hJN)
      have h5 : ∑ k, w J k * a k = ∑ k, w J k * u k := by
        have h6 : ∀ k, w J k * u k = w J k * a k + w J k * L t k := fun k => by
          simp only [hu, Pi.add_apply]; ring
        simp only [h6]
        rw [Finset.sum_add_distrib, h3 t, add_zero]
      rw [h5] at h4
      have h7 : |∑ k, w J k * u k| ≤ (∑ k, |w J k|) * θ := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        by_cases hk : k ∈ J
        · exact mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hk).2.le (abs_nonneg _)
        · rw [h2 k hk]; simp
      have h8 : ∑ k, |w J k| < S := by
        have := Finset.single_le_sum (f := fun J => ∑ k, |w J k|)
          (fun J _ => by positivity) hJN
        simp only [S]; linarith
      have h9 : S * θ = η := by simp only [θ]; field_simp
      nlinarith
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun J => q ^ Q.card * ((∏ k, bell (u k)) * ∏ k ∈ J, sing (u k)))
      (fun _ _ => zero_le) hJ)
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← Finset.prod_sdiff hJQ]
    refine mul_le_mul_left ?_ _
    calc ∏ k ∈ Q \ J, sing (u k) ≤ ∏ k ∈ Q \ J, q := Finset.prod_le_prod fun k hk => by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hk
          refine (sing_le ?_).trans (le_max_right _ _)
          by_contra hn
          exact h2 (Finset.mem_filter.2 ⟨h1, not_le.1 hn⟩)
      _ = q ^ (Q \ J).card := Finset.prod_const _
      _ ≤ q ^ Q.card := pow_le_pow_right₀ (le_max_left _ _) (Finset.card_le_card Finset.sdiff_subset)
  have hm : ∀ J : Finset (Fin D), Measurable fun t =>
      (∏ k, bell ((a + L t) k)) * ∏ k ∈ J, sing ((a + L t) k) := by
    intro J
    have h1 : ∀ k, Measurable fun t => (a + L t) k := fun k =>
      (measurable_pi_apply k).comp (hLm.const_add a)
    exact (Finset.measurable_prod _ fun k _ => bell_measurable.comp (h1 k)).mul
      (Finset.measurable_prod _ fun k _ => sing_measurable.comp (h1 k))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun J _ => (hm J).const_mul _]
  refine Finset.sum_le_sum fun J hJ => ?_
  rw [lintegral_const_mul _ (hm J)]
  exact mul_le_mul_right (hCb J hJ a) _

#print axioms singular_bound

end CriticalFK.P1754
