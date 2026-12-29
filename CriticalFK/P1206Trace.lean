import CriticalFK.P1206Fibre
import CriticalFK.P1085Extension

/-! P1206, 5: traces along sleeves pass through a generator. Late sleeves avoid any
given point, also when that point lies inside the side. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1206
open S10 P1018 P1183 LQGMetric P205

theorem deriv_ne (g : Generator) {z : ℂ} (hz : z ≠ 0) : ‖deriv g.backCoord z‖ ^ 2 ≠ 0 :=
  pow_ne_zero 2 (norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn PP.isOpen
    (conf g).1 (conf g).2.injOn (mem_PP.2 hz)))

theorem psh_rel (g : Generator) (χ : Test PP) {z : ℂ} (hz : z ≠ 0) :
    psh g χ (g.backCoord z) * ‖deriv g.backCoord z‖ ^ 2 = χ z := by
  rw [psh_coe]
  exact (Lib.N21_2Fin.isPush_confPushTest (conf g) χ).2 z (mem_PP.2 hz)

theorem fwd_ne {g : Generator} {w : ℂ} (hw : w ≠ q0 g) : P1198.fwd g w ≠ 0 := fun h => hw (by
  rw [q0, ← h, P1198.back_fwd])

/-- A test is the push of `χ` as soon as it has the right density off `q0`. -/
theorem psh_unique (g : Generator) (χ : Test PP) (A : PlaneTest) (h0 : A (q0 g) = 0)
    (h : ∀ z, z ≠ 0 → A (g.backCoord z) * ‖deriv g.backCoord z‖ ^ 2 = χ z) : A = psh g χ := by
  ext w
  by_cases hw : w = q0 g
  · rw [hw, h0]
    exact (image_eq_zero_of_notMem_tsupport fun h1 => psh_supp g χ h1 rfl).symm
  · have h1 := (h _ (fwd_ne hw)).trans (psh_rel g χ (fwd_ne hw)).symm
    have h2 := mul_right_cancel₀ (deriv_ne g (fwd_ne hw)) h1
    rwa [P1198.back_fwd] at h2

theorem mass_psh (g : Generator) (χ : Test PP) : mass (psh g χ) = mass (up χ) := by
  have h := psh_int g χ fun _ => 1
  simp only [one_mul] at h
  unfold mass
  rw [h, coe_up]

theorem psh_tsupp (g : Generator) (χ : Test PP) :
    tsupport (psh g χ) ⊆ g.backCoord '' tsupport χ := by
  rw [psh_coe]
  exact InteractingSLE.WangWu.tsupport_confPushTest_subset (conf g) χ

theorem sleeve_off {f : SphereMap} {V : Region} (hf : Extended f disc V) (q : ℂ) (θ : ℝ)
    {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, q ∉ tsupport (transportedSleeve ⊤ f θ n ψ) := by
  by_cases h0 : pt q ∈ V
  · filter_upwards [P206.transported_support_collar hf θ hψ (coord_spec hf h0).1] with n hn hz
    exact lt_irrefl _ (hn q hz).2
  · filter_upwards [P206.transported_support_collar hf θ hψ zero_lt_one] with n hn hz
    exact h0 (hn q hz).1

/-- **Traces pass through the generator.** -/
theorem trace_push (g : Generator) {h k : PlaneField} (he : Ext g h k) {f : SphereMap}
    {V : Region} (hf : Extended f disc (g.homeo '' V)) {c : ℝ}
    (hc : AngularTrace h (g.homeo.symm ∘ f) c) : AngularTrace k f c := by
  have hF := P1198.ext_back g hf
  intro θ ψ hψ
  refine (hc θ ψ hψ).congr' ?_
  filter_upwards [P1085.transportedSleeve_formula hf θ hψ,
    P1085.transportedSleeve_formula hF θ hψ, sleeve_off hf 0 θ hψ,
    sleeve_off hF (q0 g) θ hψ] with n h1 h2 h3 h4
  let σ := transportedSleeve ⊤ f θ n ψ
  let χ : Test PP := ⟨σ, σ.contDiff, σ.hasCompactSupport, fun z hz =>
    mem_PP.2 fun h => h3 (h ▸ hz)⟩
  have e1 : up χ = σ := by ext z; rw [up_apply]; rfl
  have e2 : transportedSleeve ⊤ (g.homeo.symm ∘ f) θ n ψ = psh g χ := by
    refine psh_unique g χ _ (image_eq_zero_of_notMem_tsupport h4) fun z hz0 => ?_
    change _ = (transportedSleeve ⊤ f θ n ψ) z
    rw [h1, h2]
    dsimp only
    rw [image_disc hf, image_disc hF]
    have hiff : pt (g.backCoord z) ∈ V ↔ pt z ∈ g.homeo '' V := by
      rw [← P1198.symm_pt g hz0, g.homeo.image_eq_preimage_symm]; rfl
    by_cases hzV : pt z ∈ g.homeo '' V
    · obtain ⟨e1, e2⟩ := P1198.coord_back g hf hz0 hzV
      rw [ite_eq_left hzV, ite_eq_left (hiff.2 hzV), e1, e2, norm_mul]
      ring
    · rw [ite_eq_right hzV, ite_eq_right fun h => hzV (hiff.1 h), zero_mul]
  rw [e2, ← he.1, e1]

end CriticalFK.P1206
