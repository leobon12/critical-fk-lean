import CriticalFK.P1320Topo
import CriticalFK.P1320Cap

/-! P1320: two continua of the sphere which meet have infinite capacity: functions which vanish on `K`
and are one on a suitable compact part of `Γ` near `K` have large energy. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint
open scoped Real
namespace CriticalFK.P1320

theorem compact_pre {A : Set Sph} (hA : IsClosed A) (hp : pole ∉ A) : IsCompact (pt ⁻¹' A) :=
  OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hA.isCompact fun x hx => by
    induction x using OnePoint.rec with
    | infty => exact (hp hx).elim
    | coe z => exact ⟨z, rfl⟩

theorem closed_pre {A : Set Sph} (hA : IsClosed A) : IsClosed (pt ⁻¹' A) :=
  hA.preimage OnePoint.continuous_coe

/-- A uniform collar in the plane. -/
theorem exists_collar {K N : Set Sph} (hK : IsClosed K) (hN : IsOpen N) (hKN : K ⊆ N)
    (hne : (pt ⁻¹' K).Nonempty) : ∃ δ > 0, ∀ z, infDist z (pt ⁻¹' K) < δ → pt z ∈ N := by
  have hd : Disjoint (pt ⁻¹' K) (pt ⁻¹' Nᶜ) := disjoint_left.2 fun z hz hz' => hz' (hKN hz)
  have hB := hN.isClosed_compl
  obtain ⟨δ, hδ, h⟩ : ∃ δ, 0 < δ ∧ Disjoint (thickening δ (pt ⁻¹' K)) (thickening δ (pt ⁻¹' Nᶜ)) := by
    by_cases hp : pole ∈ N
    · obtain ⟨δ, hδ, h⟩ := hd.symm.exists_thickenings (compact_pre hB fun h => h hp) (closed_pre hK)
      exact ⟨δ, hδ, h.symm⟩
    · exact hd.exists_thickenings (compact_pre hK fun h => hp (hKN h)) (closed_pre hB)
  refine ⟨δ, hδ, fun z hz => by_contra fun hn => ?_⟩
  exact h.le_bot ⟨(mem_thickening_iff_infDist_lt hne).2 hz, self_subset_thickening hδ _ hn⟩

/-- A neighbourhood of the pole contains the outside of a disk. -/
theorem exists_far {N : Set Sph} (hN : IsOpen N) (hp : pole ∈ N) : ∃ R : ℝ, ∀ z, R < ‖z‖ → pt z ∈ N := by
  obtain ⟨R, hR⟩ := (compact_pre hN.isClosed_compl fun h => h hp).isBounded.subset_closedBall 0
  refine ⟨R, fun z hz => by_contra fun hn => ?_⟩
  have := hR (show z ∈ pt ⁻¹' Nᶜ from hn)
  rw [mem_closedBall, dist_zero_right] at this
  linarith

theorem pole_far (c : ℂ) (r : ℝ) : pole ∉ pt '' closedBall c r := by
  rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz

theorem pt_far {c z : ℂ} {r : ℝ} (h : r < ‖z - c‖) : pt z ∉ pt '' closedBall c r := by
  rintro ⟨w, hw, hz⟩
  rw [OnePoint.coe_injective hz, mem_closedBall, dist_eq_norm] at hw
  linarith

/-- **Two continua which meet have infinite capacity.** -/
theorem capacity {K Γ N : Set Sph} (hK : IsClosed K) (hKc : IsPreconnected K)
    (hKd : K ⊆ closure (pt '' (pt ⁻¹' K))) {a b : ℂ} (ha : pt a ∈ K) (hb : pt b ∈ K) (hab : a ≠ b)
    (hΓ : IsClosed Γ) (hΓc : IsPreconnected Γ) (hm : (Γ ∩ K).Nonempty) {y : ℂ} (hy : pt y ∈ Γ)
    (hyK : pt y ∉ K) (hN : IsOpen N) (hKN : K ⊆ N) (M : ℝ) :
    ∃ L : Set ℂ, IsCompact L ∧ pt '' L ⊆ N ∧ Disjoint L (pt ⁻¹' K) ∧
      ∀ h : ℂ → ℝ, ContDiff ℝ 1 h → HasCompactSupport h → (∀ z, pt z ∈ K → h z = 0) →
        (∀ z ∈ L, pt z ∈ Γ → h z = 1) → M ≤ LQGMetric.gradEnergy h := by
  set K' := pt ⁻¹' K with hK'
  have hne : K'.Nonempty := ⟨a, ha⟩
  have hK'c : IsClosed K' := closed_pre hK
  obtain ⟨δ₀, hδ₀, hcol⟩ := exists_collar hK hN hKN hne
  have hyd : 0 < infDist y K' := (hK'c.notMem_iff_infDist_pos hne).1 hyK
  have habd : 0 < dist a b := dist_pos.2 hab
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ δ ≤ infDist y K' ∧ 2 * δ ≤ dist a b := by
    refine ⟨min (δ₀ / 2) (min (infDist y K') (dist a b / 2)), by positivity, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by linarith)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have := (min_le_right (δ₀ / 2) _).trans (min_le_right (infDist y K') (dist a b / 2))
      linarith
  set T : ℝ := (2 * π) ^ 2 * max M 1 with hT
  have hT0 : 0 < T := by positivity
  set ε : ℝ := δ * Real.exp (-T) with hε
  have hε0 : 0 < ε := by positivity
  have hεδ : ε < δ := by
    have : Real.exp (-T) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    exact mul_lt_of_lt_one_right hδ this
  have fin : ∀ {h : ℂ → ℝ} {u v : ℝ} {c : ℂ}, 0 < u → u < v → v / u = Real.exp T → ContDiff ℝ 1 h →
      HasCompactSupport h → (∀ r ∈ Ioo u v, (∃ z, ‖z - c‖ = r ∧ h z = 0) ∧ ∃ z, ‖z - c‖ = r ∧ h z = 1) →
      M ≤ LQGMetric.gradEnergy h := by
    intro h u v c hu huv he h1 h2 h3
    have h4 := log_le_energy h1 h2 c hu huv h3
    rw [he, Real.log_exp, hT] at h4
    exact (le_max_left _ _).trans (le_of_mul_le_mul_left h4 (by positivity))
  -- the set of points far from `K`
  set E : Set Sph := pt '' {z | infDist z K' < ε} with hE
  have hEo : IsOpen E := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt (continuous_infDist_pt _) continuous_const)
  have hEm : ∀ {z}, pt z ∈ Eᶜ → ε ≤ infDist z K' := fun {z} hz => by
    by_contra hn
    exact hz ⟨z, not_le.1 hn, rfl⟩
  have hKE : K ⊆ closure E := hKd.trans (closure_mono (image_mono fun z hz => by
    show infDist z K' < ε
    rwa [infDist_zero_of_mem hz]))
  have hyF : pt y ∈ Γ ∩ Eᶜ := by
    refine ⟨hy, ?_⟩
    rintro ⟨w, hw, hwy⟩
    rw [OnePoint.coe_injective hwy] at hw
    have hw : infDist y K' < ε := hw
    linarith
  obtain ⟨x, hxC, hxF⟩ := bumping hΓ.isCompact hΓc hEo.isClosed_compl hyF (by
    obtain ⟨w, hw, hwK⟩ := hm
    intro hs
    have := hs hw
    rw [interior_compl] at this
    exact this (hKE hwK))
  set C := connectedComponentIn (Γ ∩ Eᶜ) (pt y) with hC
  have hCs : C ⊆ Γ ∩ Eᶜ := connectedComponentIn_subset _ _
  have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
  have hyC : pt y ∈ C := mem_connectedComponentIn hyF
  rw [frontier_compl, hEo.frontier_eq] at hxF
  by_cases hx : ∃ z, pt z = x
  · -- a point at distance `ε`
    obtain ⟨z, rfl⟩ := hx
    have hz1 := hEm hxF.2
    have hz2 : infDist z K' ≤ ε := by
      have h1 : z ∈ closure {z | infDist z K' < ε} := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
        exact hxF.1
      exact closure_minimal (fun w (hw : infDist w K' < ε) => hw.le)
        (isClosed_le (continuous_infDist_pt K') continuous_const) h1
    obtain ⟨p, hp, hzp⟩ := hK'c.exists_infDist_eq_dist hne z
    refine ⟨{w | ε ≤ infDist w K'} ∩ closedBall p (δ), ?_, ?_, ?_, ?_⟩
    · exact (isCompact_closedBall p δ).inter_left
        (isClosed_le continuous_const (continuous_infDist_pt _))
    · rintro _ ⟨w, ⟨-, hw⟩, rfl⟩
      exact hcol w (((infDist_le_dist_of_mem hp).trans hw).trans_lt hδ1)
    · refine disjoint_left.2 fun w hw hwK => ?_
      have h1 : ε ≤ infDist w K' := hw.1
      rw [infDist_zero_of_mem hwK] at h1
      linarith
    · intro h h1 h2 h3 h4
      refine fin (c := p) hε0 hεδ (by rw [hε, Real.exp_neg]; field_simp) h1 h2 fun r hr => ⟨?_, ?_⟩
      · have : ∃ q, pt q ∈ K ∧ r < ‖q - p‖ := by
          by_contra hn
          push Not at hn
          have e1 := hn a ha
          have e2 := hn b hb
          rw [← dist_eq_norm] at e1 e2
          have := dist_triangle_right a b p
          linarith [hr.2]
        obtain ⟨q, hq, hqr⟩ := this
        obtain ⟨w, hw, hwr⟩ := meets_circle hKc (p := p) (c := p) (r := r) hp
          (by simpa using hε0.trans hr.1) hq (pt_far hqr)
        exact ⟨w, hwr, h3 w hw⟩
      · have hyr : r < ‖y - p‖ := by
          rw [← dist_eq_norm]
          exact hr.2.trans_le (hδ2.trans (infDist_le_dist_of_mem hp))
        obtain ⟨w, hw, hwr⟩ := meets_circle hCc (p := z) (c := p) (r := r) hxC
          (by rw [← dist_eq_norm, ← hzp]; exact hz2.trans_lt hr.1) hyC (pt_far hyr)
        refine ⟨w, hwr, h4 w ⟨hEm (hCs hw).2, ?_⟩ (hCs hw).1⟩
        rw [mem_closedBall, dist_eq_norm, hwr]
        exact hr.2.le
  · -- the pole
    have hxp : x = pole := by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe z => exact (hx ⟨z, rfl⟩).elim
    subst hxp
    have hpK : pole ∈ K := by
      by_contra hn
      have hb := (compact_pre hK hn).isBounded
      obtain ⟨R, hR⟩ := hb.subset_closedBall 0
      have hc : E ⊆ pt '' closedBall 0 (R + ε) := by
        refine image_mono fun z hz => ?_
        obtain ⟨p, hp, hzp⟩ := (infDist_lt_iff hne).1 hz
        have := hR hp
        rw [mem_closedBall] at this ⊢
        linarith [dist_triangle z p 0]
      exact pole_far _ _ (closure_minimal hc
        ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed hxF.1)
    obtain ⟨R₁, hR₁⟩ := exists_far hN (hKN hpK)
    set R : ℝ := max R₁ (max ‖y‖ ‖a‖) + 1 with hR
    have hy1 : ‖y‖ < R := by
      have := (le_max_left ‖y‖ ‖a‖).trans (le_max_right R₁ _); linarith
    have ha1 : ‖a‖ < R := by
      have := (le_max_right ‖y‖ ‖a‖).trans (le_max_right R₁ _); linarith
    have hR1 : R₁ < R := by have := le_max_left R₁ (max ‖y‖ ‖a‖); linarith
    have hR0 : 0 < R := (norm_nonneg y).trans_lt hy1
    refine ⟨({w | ε ≤ infDist w K'} ∩ {w | R ≤ ‖w‖}) ∩ closedBall 0 (R * Real.exp T), ?_, ?_, ?_, ?_⟩
    · exact (isCompact_closedBall _ _).inter_left
        ((isClosed_le continuous_const (continuous_infDist_pt _)).inter
          (isClosed_le continuous_const continuous_norm))
    · rintro _ ⟨w, ⟨⟨-, hw⟩, -⟩, rfl⟩
      exact hR₁ w (hR1.trans_le hw)
    · refine disjoint_left.2 fun w hw hwK => ?_
      have h1 : ε ≤ infDist w K' := hw.1.1
      rw [infDist_zero_of_mem hwK] at h1
      linarith
    · intro h h1 h2 h3 h4
      have he : 1 < Real.exp T := Real.one_lt_exp_iff.2 hT0
      refine fin (c := 0) hR0 (lt_mul_of_one_lt_right hR0 he) (by field_simp) h1 h2
        fun r hr => ⟨?_, ?_⟩
      · obtain ⟨w, hw, hwr⟩ := meets_circle hKc (p := a) (c := 0) (r := r) ha
          (by rw [sub_zero]; exact ha1.trans hr.1) hpK (pole_far _ _)
        exact ⟨w, hwr, h3 w hw⟩
      · obtain ⟨w, hw, hwr⟩ := meets_circle hCc (p := y) (c := 0) (r := r) hyC
          (by rw [sub_zero]; exact hy1.trans hr.1) hxC (pole_far _ _)
        refine ⟨w, hwr, h4 w ⟨⟨hEm (hCs hw).2, ?_⟩, ?_⟩ (hCs hw).1⟩
        · show R ≤ ‖w‖
          rw [sub_zero] at hwr; rw [hwr]; exact hr.1.le
        · rw [mem_closedBall, dist_eq_norm, hwr]; exact hr.2.le

end CriticalFK.P1320
