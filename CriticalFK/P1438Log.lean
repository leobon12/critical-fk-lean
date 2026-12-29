import CriticalFK.P112Cut
import CriticalFK.ST1LoopSpace
import QuantumZipper.Proofs.Complex.TopoEilenberg

/-! P1438. Logarithms of `(w - x) / (w - y)` for two points `x, y` of the sphere: they exist on a planar
compact set which does not separate `x` from `y`, and small moves change them little. -/
noncomputable section
open Set Filter Topology Complex
open QuantumZipper.CA.Topo (HasLogOn not_separates_of_hasLogOn)
namespace CriticalFK.P1438

/-- `w - x`, and `1` for the point at infinity. -/
def fac (x : ST1.Sphere) (w : ℂ) : ℂ := OnePoint.elim x 1 (fun z => w - z)

@[simp] theorem fac_infty (w : ℂ) : fac (OnePoint.infty : ST1.Sphere) w = 1 := rfl
@[simp] theorem fac_coe (z w : ℂ) : fac (IGBlueprint.pt z) w = w - z := rfl

theorem fac_continuous (x : ST1.Sphere) : Continuous (fac x) := by
  induction x using OnePoint.rec with
  | infty => exact continuous_const
  | coe z => exact continuous_id.sub continuous_const

theorem fac_ne {x : ST1.Sphere} {w : ℂ} (h : IGBlueprint.pt w ≠ x) : fac x w ≠ 0 := by
  induction x using OnePoint.rec with
  | infty => exact one_ne_zero
  | coe z => exact sub_ne_zero.mpr fun e => h (congrArg IGBlueprint.pt e)

def cr (x y : ST1.Sphere) (w : ℂ) : ℂ := fac x w / fac y w

theorem cr_ne {x y : ST1.Sphere} {w : ℂ} (hx : IGBlueprint.pt w ≠ x) (hy : IGBlueprint.pt w ≠ y) :
    cr x y w ≠ 0 := div_ne_zero (fac_ne hx) (fac_ne hy)

theorem cr_continuousOn {x y : ST1.Sphere} {K : Set ℂ} (hy : ∀ w ∈ K, IGBlueprint.pt w ≠ y) :
    ContinuousOn (cr x y) K :=
  (fac_continuous x).continuousOn.div (fac_continuous y).continuousOn fun w hw => fac_ne (hy w hw)

theorem log_refl {x : ST1.Sphere} {K : Set ℂ} (h : ∀ w ∈ K, IGBlueprint.pt w ≠ x) :
    HasLogOn (cr x x) K :=
  ⟨fun _ => 0, continuousOn_const, fun w hw => by rw [exp_zero, cr, div_self (fac_ne (h w hw))]⟩

theorem log_symm {x y : ST1.Sphere} {K : Set ℂ} (h : HasLogOn (cr x y) K) : HasLogOn (cr y x) K := by
  obtain ⟨L, hc, hL⟩ := h
  exact ⟨fun w => -L w, hc.neg, fun w hw => by rw [exp_neg, hL w hw, cr, cr, inv_div]⟩

theorem log_trans {x y z : ST1.Sphere} {K : Set ℂ} (hy : ∀ w ∈ K, IGBlueprint.pt w ≠ y)
    (h : HasLogOn (cr x y) K) (h' : HasLogOn (cr y z) K) : HasLogOn (cr x z) K := by
  obtain ⟨L, hc, hL⟩ := h
  obtain ⟨M, hd, hM⟩ := h'
  refine ⟨fun w => L w + M w, hc.add hd, fun w hw => ?_⟩
  rw [exp_add, hL w hw, hM w hw, cr, cr, cr]
  have := fac_ne (hy w hw)
  field_simp

/-- A far point is as good as infinity. -/
theorem log_far {K : Set ℂ} {c : ℂ} (h : ∀ w ∈ K, ‖w‖ < ‖c‖) :
    HasLogOn (cr (IGBlueprint.pt c) (OnePoint.infty : ST1.Sphere)) K := by
  have hs : ∀ w ∈ K, 1 + -(w / c) ∈ slitPlane := fun w hw => by
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_neg, norm_div]
    exact (div_lt_one ((norm_nonneg w).trans_lt (h w hw))).mpr (h w hw)
  refine ⟨fun w => log (-c) + log (1 + -(w / c)), ?_, fun w hw => ?_⟩
  · refine continuousOn_const.add (ContinuousOn.clog ?_ hs)
    fun_prop
  · have hc : c ≠ 0 := norm_pos_iff.mp ((norm_nonneg w).trans_lt (h w hw))
    rw [exp_add, exp_log (neg_ne_zero.mpr hc), exp_log (slitPlane_ne_zero (hs w hw)), cr, fac_coe,
      fac_infty]
    field_simp
    ring

/-- Points nearer to each other than to `K` are equivalent. -/
theorem log_near {K : Set ℂ} {a c : ℂ} (h : ∀ w ∈ K, ‖a - c‖ < ‖w - c‖) :
    HasLogOn (cr (IGBlueprint.pt a) (IGBlueprint.pt c)) K := by
  have hs : ∀ w ∈ K, 1 + (c - a) / (w - c) ∈ slitPlane := fun w hw => by
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_div, norm_sub_rev c a]
    exact (div_lt_one ((norm_nonneg _).trans_lt (h w hw))).mpr (h w hw)
  refine ⟨fun w => log (1 + (c - a) / (w - c)), ?_, fun w hw => ?_⟩
  · refine ContinuousOn.clog (continuousOn_const.add (continuousOn_const.div (by fun_prop) ?_)) hs
    intro w hw
    exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (h w hw))
  · have hc : w - c ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (h w hw))
    rw [exp_log (slitPlane_ne_zero (hs w hw)), cr, fac_coe, fac_coe]
    field_simp
    ring

/-- Every point off the compact set has a neighbourhood of equivalent points. -/
theorem log_locally {K : Set ℂ} (hK : IsCompact K) {x : ST1.Sphere} (hx : ∀ w ∈ K, IGBlueprint.pt w ≠ x) :
    ∀ᶠ y in 𝓝 x, HasLogOn (cr y x) K := by
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hU : IsOpen ((IGBlueprint.pt '' Metric.closedBall (0 : ℂ) R)ᶜ : Set ST1.Sphere) :=
      ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hm : (OnePoint.infty : ST1.Sphere) ∈ ((IGBlueprint.pt '' Metric.closedBall (0 : ℂ) R)ᶜ : Set ST1.Sphere) := by
      rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
    filter_upwards [hU.mem_nhds hm] with y hy
    induction y using OnePoint.rec with
    | infty => exact log_refl hx
    | coe c =>
      refine log_far fun w hw => (hR w hw).trans_lt ?_
      by_contra hc
      exact hy ⟨c, by simpa using not_lt.mp hc, rfl⟩
  | coe c =>
    have hc : c ∉ K := fun h => hx c h rfl
    obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl c hc
    have hU : IsOpen (IGBlueprint.pt '' Metric.ball c r : Set ST1.Sphere) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    filter_upwards [hU.mem_nhds ⟨c, Metric.mem_ball_self hr, rfl⟩] with y hy
    obtain ⟨a, ha, rfl⟩ := hy
    refine log_near fun w hw => ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    refine lt_of_lt_of_le ha (not_lt.mp fun h => hrK h hw)

/-- A path of the sphere off `K` joins equivalent points. -/
theorem log_of_path {K : Set ℂ} (hK : IsCompact K) (p : C(unitInterval, ST1.Sphere))
    (hp : ∀ t, ∀ w ∈ K, IGBlueprint.pt w ≠ p t) : HasLogOn (cr (p 0) (p 1)) K := by
  let S : Set unitInterval := {t | HasLogOn (cr (p 0) (p t)) K}
  have key : ∀ t, ∀ᶠ s in 𝓝 t, (s ∈ S ↔ t ∈ S) := fun t => by
    filter_upwards [p.continuous.continuousAt.eventually (log_locally hK (hp t))] with s hs
    exact ⟨fun h => log_trans (hp s) h hs, fun h => log_trans (hp t) h (log_symm hs)⟩
  have hS : IsClopen S := by
    refine ⟨⟨isOpen_iff_mem_nhds.mpr fun t ht => ?_⟩, isOpen_iff_mem_nhds.mpr fun t ht => ?_⟩
    · filter_upwards [key t] with s hs
      exact fun h => ht (hs.mp h)
    · filter_upwards [key t] with s hs
      exact hs.mpr ht
  have : S = univ := hS.eq_univ ⟨0, log_refl (hp 0)⟩
  exact (this ▸ mem_univ (1 : unitInterval) : (1 : unitInterval) ∈ S)

/-- The boundary of an open set separates its points from the outside: no logarithm exists. -/
theorem no_log {K : Set ℂ} (hK : IsCompact K) {O : Set ST1.Sphere} (hO : IsOpen O)
    (hf : frontier O = IGBlueprint.pt '' K) {x y : ST1.Sphere} (hx : x ∈ O) (hy : y ∉ closure O) :
    ¬ HasLogOn (cr x y) K := by
  have hxK : ∀ x ∈ O, ∀ w ∈ K, IGBlueprint.pt w ≠ x := fun x hx w hw h => by
    have : x ∈ frontier O := hf ▸ ⟨w, hw, h⟩
    exact this.2 (hO.interior_eq.symm ▸ hx)
  have hyK : ∀ y ∉ closure O, ∀ w ∈ K, IGBlueprint.pt w ≠ y := fun y hy w hw h => by
    have : y ∈ frontier O := hf ▸ ⟨w, hw, h⟩
    exact hy this.1
  -- replace a point by an equivalent finite one
  have fin : ∀ (U : Set ST1.Sphere), IsOpen U → ∀ x ∈ U, (∀ w ∈ K, IGBlueprint.pt w ≠ x) →
      ∃ a : ℂ, IGBlueprint.pt a ∈ U ∧ HasLogOn (cr (IGBlueprint.pt a) x) K := by
    intro U hU x hx hxK
    have hd : Dense (range (IGBlueprint.pt : ℂ → ST1.Sphere)) := OnePoint.denseRange_coe
    obtain ⟨_, ⟨h1, h2⟩, a, rfl⟩ := mem_closure_iff_nhds.mp (hd x) _
      (inter_mem (hU.mem_nhds hx) (log_locally hK hxK))
    exact ⟨a, h1, h2⟩
  intro h
  obtain ⟨a, ha, hxa⟩ := fin O hO x hx (hxK x hx)
  obtain ⟨c, hc, hyc⟩ := fin (closure O)ᶜ isClosed_closure.isOpen_compl y hy (hyK y hy)
  have h2 : HasLogOn (fun w => (w - a) / (w - c)) K :=
    log_trans (hyK y hy) (log_trans (hxK x hx) hxa h) (log_symm hyc)
  have h3 := not_separates_of_hasLogOn hK (fun h => hxK _ ha a h rfl) (fun h => hyK _ hc c h rfl) h2
  have hcont : Continuous (IGBlueprint.pt : ℂ → ST1.Sphere) := OnePoint.continuous_coe
  have hsub : connectedComponentIn Kᶜ a ⊆ IGBlueprint.pt ⁻¹' O ∪ IGBlueprint.pt ⁻¹' (closure O)ᶜ := by
    intro z hz
    by_contra hn
    simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hn
    have : IGBlueprint.pt z ∈ frontier O := ⟨hn.2, by rw [hO.interior_eq]; exact hn.1⟩
    rw [hf] at this
    obtain ⟨w, hw, he⟩ := this
    exact connectedComponentIn_subset _ _ hz (OnePoint.coe_injective he ▸ hw)
  obtain ⟨z, -, h4, h5⟩ := isPreconnected_connectedComponentIn _ _ (hO.preimage hcont)
    (isClosed_closure.isOpen_compl.preimage hcont) hsub
    ⟨a, mem_connectedComponentIn (fun h => hxK _ ha a h rfl), ha⟩ ⟨c, h3, hc⟩
  exact h5 (subset_closure h4)

/-- A small move away from `x, y` changes the quotient by a factor near one. -/
theorem cr_close {x y : ST1.Sphere} {u v : ℂ} {δ : ℝ} (huv : ‖u - v‖ ≤ δ)
    (hx : ∀ a, x = IGBlueprint.pt a → 8 * δ ≤ ‖v - a‖ ∧ v ≠ a)
    (hy : ∀ a, y = IGBlueprint.pt a → 8 * δ ≤ ‖v - a‖ ∧ v ≠ a) :
    ‖cr x y u / cr x y v - 1‖ ≤ 1 / 2 ∧ cr x y u ≠ 0 ∧ cr x y v ≠ 0 := by
  have key : ∀ x : ST1.Sphere, (∀ a, x = IGBlueprint.pt a → 8 * δ ≤ ‖v - a‖ ∧ v ≠ a) →
      fac x v ≠ 0 ∧ ‖fac x u / fac x v - 1‖ ≤ 1 / 8 := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => simp
    | coe a =>
      obtain ⟨h1, h2⟩ := hx a rfl
      have h3 : v - a ≠ 0 := sub_ne_zero.mpr h2
      refine ⟨h3, ?_⟩
      have : (u - a) / (v - a) - 1 = (u - v) / (v - a) := by field_simp; ring
      change ‖(u - a) / (v - a) - 1‖ ≤ _
      rw [this, norm_div, div_le_iff₀ (norm_pos_iff.mpr h3)]
      linarith
  obtain ⟨a1, a2⟩ := key x hx
  obtain ⟨b1, b2⟩ := key y hy
  set A := fac x u / fac x v with hA
  set B := fac y u / fac y v with hB
  have hB1 : 7 / 8 ≤ ‖B‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - B)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
    linarith
  have hA1 : 7 / 8 ≤ ‖A‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - A)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
    linarith
  have hB0 : B ≠ 0 := norm_pos_iff.mp (by linarith)
  have hA0 : A ≠ 0 := norm_pos_iff.mp (by linarith)
  have hu : fac x u ≠ 0 := fun h => hA0 (by rw [hA, h, zero_div])
  have hu' : fac y u ≠ 0 := fun h => hB0 (by rw [hB, h, zero_div])
  refine ⟨?_, div_ne_zero hu hu', div_ne_zero a1 b1⟩
  have e : cr x y u / cr x y v = A / B := by rw [cr, cr, hA, hB]; field_simp
  have e2 : A / B - 1 = ((A - 1) - (B - 1)) / B := by field_simp; ring
  rw [e, e2, norm_div, div_le_iff₀ (by linarith)]
  have := norm_sub_le (A - 1) (B - 1)
  linarith

/-- If `exp m` is a constant times a function near one, `m` varies little. -/
theorem lift_small {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsPreconnected C) {m r : X → ℂ}
    (hm : ContinuousOn m C) (hr : ContinuousOn r C) {c : ℂ} (h1 : ∀ t ∈ C, ‖r t - 1‖ ≤ 1 / 2)
    (he : ∀ t ∈ C, exp (m t) = c * r t) {s t : X} (hs : s ∈ C) (ht : t ∈ C) : ‖m t - m s‖ ≤ 3 / 2 := by
  have hsl : ∀ u ∈ C, r u ∈ slitPlane := fun u hu => by
    have := mem_slitPlane_of_norm_lt_one ((h1 u hu).trans_lt (by norm_num))
    simpa using this
  have hc : c ≠ 0 := fun h => exp_ne_zero (m s) (by rw [he s hs, h, zero_mul])
  have hl : ∀ u ∈ C, ‖log (r u)‖ ≤ 3 / 4 := fun u hu => by
    have := norm_log_one_add_half_le_self (h1 u hu)
    rw [add_sub_cancel] at this
    linarith [h1 u hu]
  have := P112.log_diff hC hm ((hr.clog hsl).add (continuousOn_const (c := log c)))
    (fun u hu => by
      rw [he u hu]
      simp only [Pi.add_apply]
      rw [exp_add, exp_log (slitPlane_ne_zero (hsl u hu)), exp_log hc, mul_comm]) hs ht
  simp only [Pi.add_apply] at this
  have e : m t - m s = log (r t) - log (r s) := by linear_combination -this
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith [hl t ht, hl s hs])

end CriticalFK.P1438
