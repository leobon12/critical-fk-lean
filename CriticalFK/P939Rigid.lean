import CriticalFK.P939Montel
import CriticalFK.P939Edge
import MoT.Pf.S24_L2Aux

/-! P939, 3: an injective map of the punctured disk into itself which keeps the outer end is a rotation; and a lower bound for a sequence of
maps of growing rings. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology IGBlueprint
namespace CriticalFK.P939
open CriticalFK.S49 CriticalFK.P615

theorem rigid {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ring 0)) (hi : InjOn f (ring 0)) (hm : MapsTo f (ring 0) (ring 0))
    (ho : Out 0 f) : ∃ c : ℂ, ∀ z ∈ ring 0, f z = c * z := by
  obtain ⟨G, Gd, Gm, G0, Ge⟩ := norm_le_of_out hd hm ho
  have mem0 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → z ∈ ring 0 := fun z hz h => ⟨norm_pos_iff.2 h, by simpa using hz⟩
  have hnh : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (by simp)
  have Gne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → G z ≠ 0 := fun z hz h => by
    rw [Ge (mem0 z hz h)]; exact norm_pos_iff.1 (hm (mem0 z hz h)).1
  have Gi : InjOn G (ball 0 1) := by
    intro a ha b hb he
    by_cases a0 : a = 0
    · by_contra hne
      have b0 : b ≠ 0 := fun h => hne (a0.trans h.symm)
      exact Gne b hb b0 (by rw [← he, a0, G0])
    · by_cases b0 : b = 0
      · exact absurd (by rw [he, b0, G0]) (Gne a ha a0)
      · rw [Ge (mem0 a ha a0), Ge (mem0 b hb b0)] at he
        exact hi (mem0 a ha a0) (mem0 b hb b0) he
  set q := dslope G 0 with hq
  have qd : DifferentiableOn ℂ q (ball 0 1) := (Complex.differentiableOn_dslope hnh).2 Gd
  have qe : ∀ z : ℂ, z ≠ 0 → q z = G z / z := fun z hz => by
    rw [hq, dslope_of_ne _ hz, slope_def_field, G0, sub_zero, sub_zero]
  have q0 : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 := fun z hz => by
    by_cases h : z = 0
    · rw [h, hq, dslope_same]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball Gd Gi (by simp)
    · rw [qe z h]; exact div_ne_zero (Gne z hz h) h
  have pd : DifferentiableOn ℂ (fun z => (q z)⁻¹) (ball 0 1) := qd.inv q0
  have hle : ∀ z ∈ ball (0 : ℂ) 1, ‖(q z)⁻¹‖ ≤ 1 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have key : ∀ ε ∈ Ioo (0 : ℝ) 1, ‖(q z)⁻¹‖ * (1 - ε) ≤ 1 := by
      intro ε hε
      obtain ⟨ρ, hρ1, hρ⟩ := ho ε hε.1
      set t := (max (max ρ ‖z‖) 0 + 1) / 2 with ht
      have hmx : max (max ρ ‖z‖) 0 < 1 := max_lt (max_lt hρ1 hz1) one_pos
      have t1 : t < 1 := by linarith
      have tρ : ρ < t := by linarith [(le_max_left ρ ‖z‖).trans (le_max_left (max ρ ‖z‖) 0)]
      have tz : ‖z‖ < t := by linarith [(le_max_right ρ ‖z‖).trans (le_max_left (max ρ ‖z‖) 0)]
      have t0 : 0 < t := (norm_nonneg z).trans_lt tz
      have hcl : closedBall (0 : ℂ) t ⊆ ball 0 1 := closedBall_subset_ball t1
      have h := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) t) (C := (1 - ε)⁻¹) isBounded_ball
        ((pd.mono hcl).diffContOnCl_ball Subset.rfl) (fun w hw => by
          rw [frontier_ball _ t0.ne'] at hw
          have hw' : ‖w‖ = t := by simpa using hw
          have w0 : w ≠ 0 := norm_pos_iff.1 (hw' ▸ t0)
          have hwr : w ∈ ring 0 := ⟨norm_pos_iff.2 w0, hw' ▸ t1⟩
          have h1 := hρ w hwr (hw' ▸ tρ)
          have h2 : 0 < 1 - ε := by linarith [hε.2]
          rw [qe w w0, Ge hwr, inv_div, norm_div, div_le_iff₀ (h2.trans h1), hw']
          calc t ≤ 1 := t1.le
            _ = (1 - ε)⁻¹ * (1 - ε) := (inv_mul_cancel₀ h2.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left h1.le (inv_nonneg.2 h2.le))
        (subset_closure (by simpa using tz : z ∈ ball (0 : ℂ) t))
      calc ‖(q z)⁻¹‖ * (1 - ε) ≤ (1 - ε)⁻¹ * (1 - ε) := mul_le_mul_of_nonneg_right h (by linarith [hε.2])
        _ = 1 := inv_mul_cancel₀ (by linarith [hε.2])
    by_contra hcon
    have hcon := not_le.1 hcon
    set A := ‖(q z)⁻¹‖ with hA
    have := key ((A - 1) / (2 * A)) ⟨by apply div_pos <;> linarith, by rw [div_lt_one (by linarith)]; linarith⟩
    have e : A * (1 - (A - 1) / (2 * A)) = (A + 1) / 2 := by field_simp; ring
    rw [e] at this
    linarith
  have hw : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hw0 : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have h1 : 1 ≤ ‖(q ((1 / 2 : ℝ) : ℂ))⁻¹‖ := by
    have h2 : ‖G ((1 / 2 : ℝ) : ℂ)‖ ≤ ‖((1 / 2 : ℝ) : ℂ)‖ :=
      Complex.norm_le_norm_of_mapsTo_ball Gd (Gm.mono_right ball_subset_closedBall) G0 (by simpa using hw)
    rw [norm_inv, one_le_inv₀ (norm_pos_iff.2 (q0 _ hw)), qe _ hw0, norm_div]
    exact (div_le_one (norm_pos_iff.2 hw0)).2 h2
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball pd hw
    (fun z hz => (hle z hz).trans h1)
  refine ⟨q ((1 / 2 : ℝ) : ℂ), fun z hz => ?_⟩
  have hzb : z ∈ ball (0 : ℂ) 1 := by simpa using hz.2
  have z0 : z ≠ 0 := norm_pos_iff.1 hz.1
  have h3 : (q z)⁻¹ = (q ((1 / 2 : ℝ) : ℂ))⁻¹ := hc hzb
  rw [← inv_injective h3, qe z z0, Ge hz, div_mul_cancel₀ _ z0]

theorem half_sphere_sub : sphere (0 : ℂ) (1 / 2) ⊆ ring (1 / 3) := fun z hz => by
  have : ‖z‖ = 1 / 2 := by simpa using hz
  constructor <;> rw [this] <;> norm_num

/-- The maps stay away from 0 on `1/2 ≤ |u| ≤ 1`. -/
theorem low {r : ℕ → ℝ} {P : ℕ → ℂ → ℂ} (hE : ∀ j, Edge (r j) (P j)) (hr : Tendsto r atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ j in atTop, ∀ u ∈ cring (1 / 2), c ≤ ‖P j u‖ := by
  by_contra hcon
  push Not at hcon
  have hr3 : ∀ᶠ j in atTop, r j < 1 / 3 := hr.eventually (gt_mem_nhds (by norm_num))
  have hbad : ∀ n : ℕ, ∃ᶠ j in atTop, ∃ u : ℂ, ‖u‖ = 1 / 2 ∧ ‖P j u‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 : (1 : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    refine ((hcon (1 / ((n : ℝ) + 1)) (by positivity) h1).and_eventually hr3).mono fun j hj => ?_
    obtain ⟨⟨u, hu, hlt⟩, hj3⟩ := hj
    by_contra hno
    push Not at hno
    exact absurd ((hE j).min_ge (by linarith) (by positivity) h1 hno hu) (not_le.2 hlt)
  obtain ⟨φ, hφ, hb⟩ := extraction_forall_of_frequently hbad
  choose u hu hlt using hb
  have hEv : ∀ᶠ k in atTop, DifferentiableOn ℂ (P (φ k)) (ring (1 / 3)) ∧ ∀ z ∈ ring (1 / 3), P (φ k) z ≠ 0 := by
    filter_upwards [hφ.tendsto_atTop.eventually hr3] with k hk
    have hs : ring (1 / 3) ⊆ ring (r (φ k)) := fun z hz => ⟨hk.trans hz.1, hz.2⟩
    exact ⟨(hE _).hol.mono hs, fun z hz => (hE _).ne_zero (Or.inl (hs hz))⟩
  obtain ⟨ψ, f, hψ, hf⟩ := montel_exhaust (V := fun _ => ring (1 / 3)) (fun _ => isOpen_ring _) (F := fun k => P (φ k))
    (fun _ => hEv.mono fun k hk => hk.1) (fun _ => ⟨1, by
      filter_upwards [hφ.tendsto_atTop.eventually hr3] with k hk z hz
      exact (hE _).norm_le (Or.inl ⟨hk.trans hz.1, hz.2⟩)⟩)
  have hf := hf 0
  have hc : IsPreconnected (ring (1 / 3)) := (ring_connected (by norm_num) (by norm_num)).isPreconnected
  have hfc : ContinuousOn f (ring (1 / 3)) :=
    (hf.differentiableOn (hψ.tendsto_atTop.eventually (hEv.mono fun k hk => hk.1)) (isOpen_ring _)).continuousOn
  have hcp : IsCompact (sphere (0 : ℂ) (1 / 2)) := isCompact_sphere _ _
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_ring _)).1 hf _ half_sphere_sub hcp
  obtain ⟨w, hw, θ, hθ, hlim⟩ := hcp.tendsto_subseq (x := fun k => u (ψ k)) fun k => by simpa using hu (ψ k)
  have hw3 := half_sphere_sub hw
  have h0 : f w = 0 := by
    have h1 : Tendsto (fun k => P (φ (ψ (θ k))) (u (ψ (θ k)))) atTop (𝓝 (f w)) :=
      (sub_lim hf hθ.tendsto_atTop).tendsto_comp (hfc w hw3) hw3 (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k =>
        half_sphere_sub (by simpa using hu (ψ (θ k)))⟩)
    have h2 : Tendsto (fun k => P (φ (ψ (θ k))) (u (ψ (θ k)))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k : ℕ => 1 / ((k : ℝ) + 1)) (fun k => (hlt _).le.trans ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ ((hψ.comp hθ).id_le k))
    exact tendsto_nhds_unique h1 h2
  have hconst : ∃ c, EqOn f (fun _ => c) (ring (1 / 3)) := by
    by_contra hnc
    exact no_zero (isOpen_ring _) hc (hψ.tendsto_atTop.eventually hEv) hf hnc hw3 h0
  obtain ⟨κ, hκ⟩ := hconst
  have hκ0 : κ = 0 := (hκ hw3).symm.trans h0
  obtain ⟨k, hk, hk3⟩ := ((Metric.tendstoUniformlyOn_iff.1 hunif (1 / 4) (by norm_num)).and
    ((hφ.comp hψ).tendsto_atTop.eventually hr3)).exists
  have hk3 : r (φ (ψ k)) < 1 / 3 := hk3
  have := (hE (φ (ψ k))).max_ge (t := 1 / 2) (m := 1 / 4) (by linarith) (by norm_num) fun v hv => by
    have hv' : v ∈ sphere (0 : ℂ) (1 / 2) := by simpa using hv
    have := hk v hv'
    rw [show f v = 0 from (hκ (half_sphere_sub hv')).trans hκ0, dist_zero_left] at this
    exact this.le
  norm_num at this

end CriticalFK.P939
