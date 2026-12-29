import CriticalFK.P1183Cut
import CriticalFK.P1183Geo
import CriticalFK.P1152Sleeve
import IGBlueprint.Lib.N72_2FinFoU

/-! P1183, 3: transported boundary sleeves in the moved chart. For late sleeves
neither the old nor the new coordinate pole is met. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1183
open S10 P801 P205 IGBlueprint.Lib IGBlueprint.Lib.SphereTopology
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

theorem deriv_bk (a : ℂ) {w : ℂ} (hw : w ≠ 0) : 0 < ‖deriv (bk a) w‖ := by
  have h : HasDerivAt (bk a) (-(w ^ 2)⁻¹) w := (hasDerivAt_inv hw).add_const a
  rw [h.deriv, norm_neg, norm_pos_iff]
  exact inv_ne_zero (pow_ne_zero 2 hw)

theorem coord_bk (a : ℂ) {f : SphereMap} {E : Region} (hf : Extended f disc (toPole a '' E))
    {w : ℂ} (hw : w ≠ 0) (hE : pt w ∈ toPole a '' E) :
    coord ((toPole a).symm ∘ f) (bk a w) = coord f w := by
  obtain ⟨h1, h2⟩ := coord_spec hf hE
  refine coord_eq (ext_back a hf) h1 ?_
  rw [Function.comp_apply, h2, Homeomorph.symm_apply_eq, toPole_bk a hw]

/-- The two sleeve densities correspond off the origin. -/
theorem density_bk (a : ℂ) {f : SphereMap} {E : Region} (hf : Extended f disc (toPole a '' E))
    (θ : ℝ) (n : ℕ) (ψ : ℝ → ℝ) {w : ℂ} (hw : w ≠ 0) :
    P1152.density ((toPole a).symm ∘ f) θ n ψ (bk a w) * ‖deriv (bk a) w‖ ^ 2 =
      P1152.density f θ n ψ w := by
  have hf0 := ext_back a hf
  unfold P1152.density
  rw [image_disc hf, image_disc hf0]
  by_cases hE : pt w ∈ toPole a '' E
  · have hE0 : pt (bk a w) ∈ E := (mem_image_iff a hw E).1 hE
    rw [if_pos hE, if_pos hE0, coord_bk a hf hw hE]
    have hev : coord f =ᶠ[𝓝 w] fun x => coord ((toPole a).symm ∘ f) (bk a x) := by
      filter_upwards [(flat_open hf.1.2.1.1).mem_nhds hE, isOpen_ne.mem_nhds hw] with x hx hx0
      exact (coord_bk a hf hx0 hx).symm
    have h1 : DifferentiableAt ℂ (coord ((toPole a).symm ∘ f)) (bk a w) :=
      (coord_diff hf0).differentiableAt ((flat_open hf0.1.2.1.1).mem_nhds hE0)
    have h2 : DifferentiableAt ℂ (bk a) w := (differentiableAt_inv hw).add_const a
    have h3 : deriv (coord f) w = deriv (coord ((toPole a).symm ∘ f)) (bk a w) * deriv (bk a) w := by
      rw [hev.deriv_eq]; exact deriv_comp w h1 h2
    rw [h3, norm_mul]; ring
  · have hE0 : pt (bk a w) ∉ E := fun h => hE ((mem_image_iff a hw E).2 h)
    rw [if_neg hE, if_neg hE0, zero_mul]

/-- One given point is not met by late sleeves. -/
theorem density_point {f : SphereMap} {E : Region} (hf : Extended f disc E) (θ : ℝ)
    (ψ : ℝ → ℝ) (z : ℂ) : ∀ᶠ n in atTop, P1152.density f θ n ψ z = 0 := by
  by_cases hE : pt z ∈ E
  · have h1 := (coord_spec hf hE).1
    have hev : ∀ᶠ n in atTop, 2 * sleeveWidth n < 1 - ‖coord f z‖ := by
      have ht := width_tendsto.const_mul 2
      rw [mul_zero] at ht
      exact ht.eventually_lt_const (sub_pos.2 h1)
    filter_upwards [hev] with n hn
    have h2 : cis (-θ) * coord f z ∉ sleeve n := fun h => by
      have h3 : 1 - 2 * sleeveWidth n ≤ ‖cis (-θ) * coord f z‖ := h.1
      rw [norm_cis_mul] at h3
      linarith
    unfold P1152.density
    rw [density_off h2, zero_mul, ite_self]
  · refine Eventually.of_forall fun n => ?_
    unfold P1152.density
    rw [image_disc hf, if_neg hE]

/-- Late sleeves are tests of the window without the origin. -/
theorem density_punct {V : Window} {f : SphereMap} {E : Region} (hf : Extended f disc E)
    (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ)
    (hs : ∀ t ∈ tsupport ψ, f (cis (θ + t)) ∈ onSphere V) :
    ∀ᶠ n in atTop, ContDiff ℝ (⊤ : ℕ∞) (P1152.density f θ n ψ) ∧
      HasCompactSupport (P1152.density f θ n ψ) ∧
      tsupport (P1152.density f θ n ψ) ⊆ points (punct V) := by
  by_cases h0 : pt 0 ∈ E
  · refine P1152.density_test hf (punct V) θ hψ fun t ht => ?_
    obtain ⟨w, hw, he⟩ := hs t ht
    refine ⟨w, ⟨hw, fun hw0 => ?_⟩, he⟩
    have h1 : f (pt (cis (θ + t))) ∉ E := disc_out hf (Complex.norm_exp_ofReal_mul_I _)
    apply h1
    change f (cis (θ + t)) ∈ E
    rw [← he, mem_singleton_iff.1 hw0]
    exact h0
  · filter_upwards [P1152.density_test hf V θ hψ hs, transported hf θ hψ] with n ⟨h1, h2, h3⟩ h4
    refine ⟨h1, h2, fun z hz => ⟨h3 hz, fun hz0 => h0 ?_⟩⟩
    have e : ⇑(transportedSleeve ⊤ f θ n ψ) = P1152.density f θ n ψ :=
      funext fun z => N4_7Inv.asTest_apply_of (V := ⊤) _ h1 h2 (fun x _ => mem_univ x) z
    have h5 := h4.1
    rw [e] at h5
    have h6 : pt z ∈ E := h5 hz
    rwa [mem_singleton_iff.1 hz0] at h6

section Parent
variable {a : ℂ} {W : S10.Wall} (hW : W.Valid) {s : Side} (ha : pt a ∉ closure (W.side s))

/-- The inverse chart between the parents. -/
abbrev bij : IsConformalBijection (bk a) (punct (sideWindow (mv a W) s)) (sideWindow W s) :=
  bk_conf hW ha rfl

theorem sleeve_push {f : SphereMap} {E : Region} (hf : Extended f disc (toPole a '' E))
    (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ)
    (hs : ∀ t ∈ tsupport ψ, f (cis (θ + t)) ∈ toPole a '' W.side s) :
    ∀ᶠ n in atTop, ∃ χ : Test (punct (sideWindow (mv a W) s)),
      up χ = transportedSleeve (sideWindow (mv a W) s) f θ n ψ ∧
      confPushTest (bij hW ha) χ =
        transportedSleeve (sideWindow W s) ((toPole a).symm ∘ f) θ n ψ := by
  have hs' : ∀ t ∈ tsupport ψ, f (cis (θ + t)) ∈ onSphere (sideWindow (mv a W) s) := by
    rw [mv_onSphere hW ha, mv_side a hW]; exact hs
  filter_upwards [density_punct hf θ hψ hs', density_point (ext_back a hf) θ ψ a]
    with n ⟨h1, h2, h3⟩ h4
  let χ : Test (punct (sideWindow (mv a W) s)) := ⟨P1152.density f θ n ψ, h1, h2, h3⟩
  have hχ : ∀ z, χ z = P1152.density f θ n ψ z := fun _ => rfl
  refine ⟨χ, ?_, ?_⟩
  · ext z
    rw [up_apply, P1152.transported_eq,
      N4_7Inv.asTest_apply_of _ h1 h2 (h3.trans (punct_le _)) z]
    rfl
  have key : ⇑(confPushTest (bij hW ha) χ) =
      P1152.density ((toPole a).symm ∘ f) θ n ψ := by
    funext z
    by_cases hz : z ∈ points (sideWindow W s)
    · obtain ⟨w, hw, rfl⟩ := (bij hW ha).2.surjOn hz
      have h5 := N72_2Fin.Fo.confPush_val (bij hW ha) χ hw
      rw [hχ, ← density_bk a hf θ n ψ hw.2] at h5
      exact mul_right_cancel₀ (pow_pos (deriv_bk a hw.2) 2).ne' h5
    · rw [(confPushTest (bij hW ha) χ).zero_on_compl hz]
      by_cases hza : z = a
      · rw [hza, h4]; rfl
      · have hw : (z - a)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 hza)
        have h5 := density_bk a hf θ n ψ hw
        rw [bk_inv] at h5
        have h6 : P1152.density f θ n ψ (z - a)⁻¹ = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
          have := (mv_points a hW s hw).1 (h3 h).1
          rwa [bk_inv] at this
        rw [h6] at h5
        exact ((mul_eq_zero.1 h5).resolve_right (pow_pos (deriv_bk a hw) 2).ne').symm
  rw [P1152.transported_eq, ← key]
  ext z
  exact (N4_7.asTest_apply le_rfl _ z).symm

/-- **The physical trace is transported**, also when the pole lies on the arc. -/
theorem trace_push {g : Fld (sideWindow W s)} {g' : Fld (sideWindow (mv a W) s)}
    (hg : ∀ χ, g' (up χ) = g (confPushTest (bij hW ha) χ)) {E : Region} {e : ℝ}
    (h : P1081.PhysicalBoundaryTrace (sideWindow W s) g E (W.side s) e) :
    P1081.PhysicalBoundaryTrace (sideWindow (mv a W) s) g' (toPole a '' E)
      (toPole a '' W.side s) e := by
  intro f hf hi θ ψ hψ hs
  refine (h _ (ext_back a hf) ((toPole a).symm.injective.comp_injOn hi) θ ψ hψ
    fun t ht => ?_).congr' ?_
  · obtain ⟨q, hq, he⟩ := hs t ht
    rw [Function.comp_apply, ← he, Homeomorph.symm_apply_apply]
    exact hq
  · filter_upwards [sleeve_push hW ha hf θ hψ hs] with n ⟨χ, h1, h2⟩
    rw [← h1, ← h2, hg]

end Parent
end CriticalFK.P1183
