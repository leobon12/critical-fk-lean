import CriticalFK.P1319Plan
import CriticalFK.P205Mean
import CriticalFK.P205Level
import CriticalFK.P205Vanish
import CriticalFK.P206SleeveLocal

/-! P1367: the linear trace rate `P1319.Gap1`. The difference `e - v` is read in the disk chart of
the second side; its angular traces vanish, and `P205.vanish_at` gives the logarithmic bound. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1367
open S10 P801 P205 P1180 P1246 P1319

/-- A function continuous on an open set times a test supported there is integrable. -/
theorem integrable_mul {A : Window} {v : ℂ → ℝ} (hv : Harmonic (points A) v) (φ : PlaneTest)
    (hφ : tsupport φ ⊆ points A) : Integrable fun z => v z * φ z := by
  refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport.mul_left
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport φ
  · exact (hv z (hφ hz)).1.continuousAt.mul φ.contDiff.continuous.continuousAt
  · have h : (fun z => v z * φ z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      rw [hy]; simp
    exact h.continuousAt

theorem Gap1_of : CriticalFK.P1319.Gap1 := by
  intro W W₂ s s₂ g v e B σ hW hW₂ hK hσ hv hg hb htrace
  set A := sideWindow W s ⊓ sideWindow W₂ s₂ with hA
  obtain ⟨hf, hinj⟩ := sideChart_spec hW₂ s₂
  set f := sideChart W₂ s₂ with hfdef
  rw [closure_opp hW₂ s₂] at hK
  have hVo : IsOpen (W.side s) := (sideChart_spec hW s).1.1.2.1.1
  have hF : Extended f disc ((W₂.side s₂)ᶜ)ᶜ := by rw [compl_compl]; exact hf
  obtain ⟨ρ, h0, h1, hin⟩ := inner_collar hF hVo hK
  have hmem : ∀ z, z ∈ points A ↔ pt z ∈ W.side s ∧ pt z ∈ W₂.side s₂ := fun z => by
    have e1 : z ∈ points (sideWindow W s) ↔ pt z ∈ W.side s := by rw [P206.points_side]; rfl
    have e2 : z ∈ points (sideWindow W₂ s₂) ↔ pt z ∈ W₂.side s₂ := by rw [P206.points_side]; rfl
    exact and_congr e1 e2
  have hinA : ∀ w, ρ < ‖w‖ → ‖w‖ < 1 → w ∈ finDisc f ∧ localCoord f w ∈ points A := fun w h2 h3 =>
    ⟨(hin w h2 h3).1, (hmem _).2 ⟨(hin w h2 h3).2.1, not_not.1 (hin w h2 h3).2.2⟩⟩
  have habs : ∀ z ∈ points A, |e - v z| = σ * (e - v z) := fun z hz => by
    have h2 := abs_of_nonneg (hb z hz).1
    rw [abs_mul] at h2
    rcases hσ with h | h <;> rw [h] at h2 ⊢ <;> simpa using h2
  set F : ℂ → ℝ := fun w => e - v (localCoord f w) with hFdef
  have hFh : InnerProductSpace.HarmonicOnNhd F {w | ρ < ‖w‖ ∧ ‖w‖ < 1} := fun w hw => by
    have h2 := hinA w hw.1 hw.2
    have h3 : InnerProductSpace.HarmonicAt (fun z => e - v z) (localCoord f w) :=
      (InnerProductSpace.harmonicAt_const e).sub (hv _ h2.2)
    exact Lib.N80GreenDisk.harmonicAt_comp (u := fun z => e - v z) h3
      ((local_diff hf).analyticAt ((finDisc_open hf).mem_nhds h2.1))
  have hFb : ∀ w, ρ < ‖w‖ → ‖w‖ < 1 → |F w| ≤ |B| := fun w h2 h3 => by
    have h4 := (hinA w h2 h3).2
    exact (habs _ h4).le.trans ((hb _ h4).2.trans (le_abs_self B))
  have ht : ∀ θ : ℝ, ∀ ψ : ℝ → ℝ, AngularTest ψ →
      Tendsto (fun n => ∫ w, sleeveDensity n ψ w * F (cis θ * w)) atTop (𝓝 0) := by
    intro θ ψ hψ
    have h2 := htrace f hf hinj θ ψ hψ fun t _ => hK (disc_out hf (cis_norm (θ + t)))
    have h3 := h2.const_sub (e * ∫ t, ψ t)
    rw [sub_self] at h3
    refine h3.congr' ?_
    filter_upwards [transported hf θ hψ, P206.transported_support_collar hf θ hψ h1,
      mass_sleeve hf θ hψ] with n hn hs hm
    have hsA : tsupport (transportedSleeve ⊤ f θ n ψ) ⊆ points A := fun z hz => by
      obtain ⟨hzV, hzρ⟩ := hs z hz
      have h4 := (hinA (coord f z) hzρ (coord_spec hf hzV).1).2
      rwa [local_coord hf hzV] at h4
    have hi1 : Integrable fun z => e * transportedSleeve ⊤ f θ n ψ z :=
      ((transportedSleeve ⊤ f θ n ψ).contDiff.continuous.integrable_of_hasCompactSupport
        (transportedSleeve ⊤ f θ n ψ).hasCompactSupport).const_mul e
    have h5 := hn.2 fun z => e - v z
    rw [← hm, hg _ hsA]
    refine Eq.trans ?_ h5
    simp only [sub_mul]
    rw [integral_sub hi1 (integrable_mul hv _ hsA), integral_const_mul]
    rfl
  set ρ₁ := (1 + ρ) / 2 with hρ₁
  have h2 : ρ < ρ₁ := by rw [hρ₁]; linarith
  have h3 : ρ₁ < 1 := by rw [hρ₁]; linarith
  have h4 : 0 < ρ₁ := h0.trans_lt h2
  have hl : Real.log ρ₁ < 0 := Real.log_neg h4 h3
  refine ⟨2 * |B| / -Real.log ρ₁, -Real.log ρ₁, by
    have := neg_pos.2 hl
    positivity, neg_pos.2 hl, fun z hz hz0 hz1 => ?_⟩
  have hzV : z ∈ flat (W₂.side s₂) := ((hmem z).1 hz).2
  have hz1' : Real.log ρ₁ < Real.log ‖coord f z‖ := neg_lt_neg_iff.1 hz1
  have hw0 : 0 < ‖coord f z‖ := by
    refine (norm_nonneg _).lt_of_ne fun h => ?_
    have : depth W₂ s₂ z = 0 := by
      show -Real.log ‖coord f z‖ = 0
      rw [← h, Real.log_zero, neg_zero]
    exact hz0.ne' this
  have key := vanish_at h0 h1 hFh hFb ht h2 h3 ((Real.log_lt_log_iff h4 hw0).1 hz1')
    (coord_spec hf hzV).1
  have h6 : F (coord f z) = e - v z := by
    show e - v (localCoord f (coord f z)) = _
    rw [local_coord hf hzV]
  rw [h6, habs z hz] at key
  refine key.trans (le_of_eq ?_)
  show _ = 2 * |B| / -Real.log ρ₁ * -Real.log ‖coord f z‖
  rw [div_neg, neg_mul_neg]
  ring

end CriticalFK.P1367
#print axioms CriticalFK.P1367.Gap1_of
