import CriticalFK.P1132Test

/-! From an open arc of prime ends with boundary values in `U`, whose two ends
converge to points off `U`, to the countable test in a half-plane chart with a
rational point at infinity. Neither the orientation nor the injectivity of the
correspondence of prime ends is needed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Metric
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical
namespace CriticalFK.P1132

/-- The half-plane chart of the disk with `∞ ↦ e^{iθ}`. -/
def mob (θ : ℝ) (z : ℂ) : ℂ := cis θ * QuantumZipper.CA.cayley z

theorem norm_cis (θ : ℝ) : ‖cis θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem cis_ne (θ : ℝ) : cis θ ≠ 0 := Complex.exp_ne_zero _

theorem mob_ball {θ : ℝ} {z : ℂ} (hz : z ∈ H) : mob θ z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, mob, norm_mul, norm_cis, one_mul]
  exact mem_ball_zero_iff.1 (QuantumZipper.CA.cayley_mem_ball hz)

theorem add_I_ne (y : ℝ) : (y : ℂ) + Complex.I ≠ 0 :=
  QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)

theorem mob_sphere (θ y : ℝ) : mob θ y ∈ sphere (0 : ℂ) 1 := by
  have h := QuantumZipper.CA.one_sub_sq_norm_cayley (y : ℂ) (add_I_ne y)
  have h0 : (y : ℂ).im = 0 := Complex.ofReal_im y
  rw [h0] at h
  have h1 : ‖QuantumZipper.CA.cayley (y : ℂ)‖ ^ 2 = 1 := by
    have : 1 - ‖QuantumZipper.CA.cayley (y : ℂ)‖ ^ 2 = 0 := by rw [h]; simp
    linarith
  rw [mem_sphere_zero_iff_norm, mob, norm_mul, norm_cis, one_mul]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

theorem mob_diffAt (θ : ℝ) {z : ℂ} (hz : 0 ≤ z.im) : DifferentiableAt ℂ (mob θ) z := by
  unfold mob
  exact (QuantumZipper.CA.differentiableAt_cayley
    (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz)).const_mul _

theorem mob_contAt (θ y : ℝ) : ContinuousAt (mob θ) (y : ℂ) :=
  (mob_diffAt θ (by simp)).continuousAt

theorem mob_tendsto (θ y : ℝ) :
    Tendsto (mob θ) (𝓝[H] (y : ℂ)) (𝓝[ball (0 : ℂ) 1] (mob θ y)) :=
  tendsto_nhdsWithin_iff.2 ⟨(mob_contAt θ y).tendsto.mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun _ hz => mob_ball hz⟩

theorem mob_real (θ y : ℝ) : Tendsto (fun x : ℝ => mob θ x) (𝓝 y) (𝓝[sphere (0 : ℂ) 1] (mob θ y)) :=
  tendsto_nhdsWithin_iff.2 ⟨(mob_contAt θ y).tendsto.comp (Complex.continuous_ofReal.tendsto y),
    Eventually.of_forall fun x => mob_sphere θ x⟩

theorem mob_top (θ : ℝ) : Tendsto (fun x : ℝ => mob θ x) atTop (𝓝[sphere (0 : ℂ) 1] (cis θ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun x => mob_sphere θ x⟩
  have h1 : Tendsto (fun x : ℝ => ‖(x : ℂ) + Complex.I‖) atTop atTop := by
    refine tendsto_atTop_mono (fun x => ?_) tendsto_id
    have := Complex.abs_re_le_norm ((x : ℂ) + Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero] at this
    exact (le_abs_self x).trans this
  have h2 : Tendsto (fun x : ℝ => 2 * Complex.I / ((x : ℂ) + Complex.I)) atTop (𝓝 0) := by
    have h0 := (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 h1)).const_mul (2 * Complex.I)
    rw [mul_zero] at h0
    exact h0
  have h3 : Tendsto (fun x : ℝ => cis θ * (1 - 2 * Complex.I / ((x : ℂ) + Complex.I))) atTop
      (𝓝 (cis θ * (1 - 0))) := (tendsto_const_nhds.sub h2).const_mul _
  rw [sub_zero, mul_one] at h3
  refine h3.congr fun x => ?_
  rw [← QuantumZipper.CA.one_sub_cayley (add_I_ne x), mob]; ring

theorem mob_surj {θ : ℝ} {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (h : ζ ≠ cis θ) :
    ∃ y : ℝ, mob θ y = ζ := by
  set w := (cis θ)⁻¹ * ζ with hw
  have hw1 : w ≠ 1 := fun h1 => h (by
    have : cis θ * w = ζ := mul_inv_cancel_left₀ (cis_ne θ) ζ
    rw [← this, h1, mul_one])
  have hn : ‖w‖ = 1 := by
    rw [hw, norm_mul, norm_inv, norm_cis, mem_sphere_zero_iff_norm.1 hζ]; simp
  have him : (QuantumZipper.CA.cayleyInv w).im = 0 := by rw [QuantumZipper.CA.im_cayleyInv, hn]; simp
  refine ⟨(QuantumZipper.CA.cayleyInv w).re, ?_⟩
  have e : (((QuantumZipper.CA.cayleyInv w).re : ℝ) : ℂ) = QuantumZipper.CA.cayleyInv w := Complex.ext (by simp) (by simp [him])
  rw [mob, e, QuantumZipper.CA.cayley_cayleyInv hw1, hw, mul_inv_cancel_left₀ (cis_ne θ)]

theorem mob_conf (θ : ℝ) : IsConformalBijection (mob θ) H (ball 0 1) := by
  refine ⟨fun z hz => (mob_diffAt θ (le_of_lt hz)).differentiableWithinAt, fun z hz => mob_ball hz,
    fun z hz w hw e => QuantumZipper.CA.bijOn_cayley_H.injOn hz hw (mul_left_cancel₀ (cis_ne θ) (by simpa only [mob] using e)), ?_⟩
  intro ζ hζ
  have h1 : (cis θ)⁻¹ * ζ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_inv, norm_cis]; simpa using hζ
  obtain ⟨z, hz, e⟩ := QuantumZipper.CA.bijOn_cayley_H.surjOn h1
  exact ⟨z, hz, by rw [mob, e, mul_inv_cancel_left₀ (cis_ne θ)]⟩

/-- An open arc of prime ends `γ t`, with physical positions `q t`. -/
structure ArcData (U : Set ℂ) (R : ℂ → ℂ) (γ q : ℝ → ℂ) (a b : ℝ) : Prop where
  ab : a < b
  open_U : IsOpen U
  ne : Uᶜ.Nonempty
  cont : ContinuousOn R (ball 0 1)
  sph : ∀ t ∈ Ioo a b, γ t ∈ sphere (0 : ℂ) 1
  cont_γ : ContinuousOn γ (Ioo a b)
  lim : ∀ t ∈ Ioo a b, Tendsto R (𝓝[ball (0 : ℂ) 1] (γ t)) (𝓝 (q t))
  inU : ∀ t ∈ Ioo a b, q t ∈ U
  cont_q : ContinuousOn q (Icc a b)
  left : q a ∉ U
  right : q b ∉ U
  opn : ∀ t ∈ Ioo a b, ∀ᶠ ζ in 𝓝[sphere (0 : ℂ) 1] (γ t), ζ ∈ γ '' Ioo a b

namespace ArcData
variable {U : Set ℂ} {R : ℂ → ℂ} {γ q : ℝ → ℂ} {a b : ℝ}

/-- Prime ends of the arc which approach a point off the arc approach the complement of `U`. -/
theorem off (h : ArcData U R γ q a b) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Ioo a b) {ζ : ℂ}
    (hζ : Tendsto (fun n => γ (t n)) atTop (𝓝 ζ)) (hJ : ζ ∉ γ '' Ioo a b) {ε : ℝ} (hε : 0 < ε)
    (hq : ∀ᶠ n in atTop, ε ≤ infDist (q (t n)) Uᶜ) : False := by
  obtain ⟨s, hs, φ, hφ, hts⟩ := isCompact_Icc.tendsto_subseq fun n => Ioo_subset_Icc_self (ht n)
  have h1 : Tendsto (fun n => infDist (q (t (φ n))) Uᶜ) atTop (𝓝 (infDist (q s) Uᶜ)) :=
    ((continuous_infDist_pt _).tendsto _).comp ((h.cont_q s hs).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hts, Eventually.of_forall fun n => Ioo_subset_Icc_self (ht _)⟩))
  have h2 : ε ≤ infDist (q s) Uᶜ := ge_of_tendsto h1 (hφ.tendsto_atTop.eventually hq)
  have h3 : q s ∈ U := by
    by_contra hn
    rw [infDist_zero_of_mem (show q s ∈ Uᶜ from hn)] at h2
    linarith
  have hsI : s ∈ Ioo a b := ⟨lt_of_le_of_ne hs.1 fun e => h.left (e ▸ h3),
    lt_of_le_of_ne hs.2 fun e => h.right (e ▸ h3)⟩
  have h4 : Tendsto (fun n => γ (t (φ n))) atTop (𝓝 (γ s)) :=
    (h.cont_γ s hsI).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hts, Eventually.of_forall fun n => ht _⟩)
  exact hJ ⟨s, hsI, tendsto_nhds_unique h4 (hζ.comp hφ.tendsto_atTop)⟩

theorem sphere_cl {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) : ζ ∈ closure (ball (0 : ℂ) 1) := by
  rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hζ

/-- The arc is not the whole circle. -/
theorem not_all (h : ArcData U R γ q a b) : ¬ sphere (0 : ℂ) 1 ⊆ γ '' Ioo a b := by
  intro hall
  set B := extendFrom (ball (0 : ℂ) 1) R with hB
  have hBc : ContinuousOn B (γ '' Ioo a b) := by
    refine continuousOn_extendFrom ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩; exact sphere_cl (h.sph t ht)
    · rintro _ ⟨t, ht, rfl⟩; exact ⟨_, h.lim t ht⟩
  have hBq : ∀ t ∈ Ioo a b, B (γ t) = q t := fun t ht =>
    extendFrom_eq (sphere_cl (h.sph t ht)) (h.lim t ht)
  have hne : (𝓝[Ioo a b] a).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo h.ab.ne]; exact left_mem_Icc.2 h.ab.le
  obtain ⟨t, htt⟩ := exists_seq_tendsto (𝓝[Ioo a b] a)
  obtain ⟨hta, htI⟩ := tendsto_nhdsWithin_iff.1 htt
  obtain ⟨N, hN⟩ := eventually_atTop.1 htI
  have hI : ∀ n, t (n + N) ∈ Ioo a b := fun n => hN _ (Nat.le_add_left _ _)
  obtain ⟨ζ, hζ, φ, hφ, hl⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq fun n => h.sph _ (hI n)
  obtain ⟨s, hs, rfl⟩ := hall hζ
  have h1 : Tendsto (fun n => B (γ (t (φ n + N)))) atTop (𝓝 (B (γ s))) :=
    (hBc _ ⟨s, hs, rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hl, Eventually.of_forall fun n => ⟨_, hI _, rfl⟩⟩)
  have h2 : Tendsto (fun n => q (t (φ n + N))) atTop (𝓝 (q a)) :=
    (h.cont_q a (left_mem_Icc.2 h.ab.le)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hta.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop),
        Eventually.of_forall fun n => Ioo_subset_Icc_self (hI _)⟩)
  have h3 : q a = q s := by
    rw [← hBq s hs]
    exact tendsto_nhds_unique h2 (h1.congr fun n => hBq _ (hI _))
  exact h.left (h3 ▸ h.inU s hs)

/-- A rational direction in the arc. -/
theorem exists_dir (h : ArcData U R γ q a b) : ∃ θ : ℚ, cis (θ : ℝ) ∈ γ '' Ioo a b := by
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 h.ab
  have h1 : cis (Complex.arg (γ t)) = γ t := by
    have := Complex.norm_mul_exp_arg_mul_I (γ t)
    rwa [mem_sphere_zero_iff_norm.1 (h.sph t ht), Complex.ofReal_one, one_mul] at this
  have hc : Continuous cis := by unfold cis; fun_prop
  have h2 : Tendsto cis (𝓝 (Complex.arg (γ t))) (𝓝[sphere (0 : ℂ) 1] (γ t)) :=
    tendsto_nhdsWithin_iff.2 ⟨by have := hc.tendsto (Complex.arg (γ t)); rwa [h1] at this,
      Eventually.of_forall fun x => mem_sphere_zero_iff_norm.2 (norm_cis x)⟩
  obtain ⟨O, hO, hOo, hOt⟩ := _root_.eventually_nhds_iff.1 (h2.eventually (h.opn t ht))
  obtain ⟨θ, hθ⟩ := Rat.denseRange_cast.exists_mem_open hOo ⟨_, hOt⟩
  exact ⟨θ, hO _ hθ⟩

/-- **The countable test holds in a chart with a rational point at infinity.** -/
theorem exists_test (h : ArcData U R γ q a b) : ∃ θ : ℚ,
    xinf U (fun z => R (mob θ z)) ≠ ⊥ ∧ xinf U (fun z => R (mob θ z)) ≠ ⊤ ∧
      Touch U (fun z => R (mob θ z)) := by
  obtain ⟨θ, hθ⟩ := h.exists_dir
  refine ⟨θ, ?_⟩
  set Φ : ℂ → ℂ := fun z => R (mob θ z) with hΦ
  set J := γ '' Ioo a b with hJ
  have hΦc : ContinuousOn Φ H := h.cont.comp
    (fun z hz => (mob_diffAt θ (le_of_lt hz)).continuousAt.continuousWithinAt) fun z hz => mob_ball hz
  have hL : ∀ (y : ℝ) (t : ℝ), t ∈ Ioo a b → γ t = mob θ y → Tendsto Φ (𝓝[H] (y : ℂ)) (𝓝 (q t)) := by
    intro y t ht e
    have := h.lim t ht
    rw [e] at this
    exact this.comp (mob_tendsto θ y)
  have hJo : ∀ y : ℝ, mob θ y ∈ J → ∀ᶠ x : ℝ in 𝓝 y, mob θ x ∈ J := by
    rintro y ⟨t, ht, e⟩
    have := h.opn t ht
    rw [e] at this
    exact (mob_real θ y).eventually this
  set A : Set ℝ := {x | ∀ y : ℝ, x ≤ y → mob θ y ∈ J} with hA
  have hAne : A.Nonempty := by
    obtain ⟨t, ht, e⟩ := hθ
    have := h.opn t ht
    rw [e] at this
    exact eventually_atTop.1 ((mob_top θ).eventually this)
  have hAb : BddBelow A := by
    by_contra hn
    refine h.not_all fun ζ hζ => ?_
    by_cases e : ζ = cis (θ : ℝ)
    · exact e ▸ hθ
    · obtain ⟨y, rfl⟩ := mob_surj hζ e
      obtain ⟨x, hx, hxy⟩ := not_bddBelow_iff.1 hn y
      exact hx y hxy.le
  set β := sInf A with hβ
  have hup : ∀ y : ℝ, β < y → mob θ y ∈ J := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt hAne hy
    exact hx y hxy.le
  have hβJ : mob θ β ∉ J := by
    intro hm
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (hJo β hm)
    have : β - δ / 2 ∈ A := fun y hy => by
      by_cases hy1 : β < y
      · exact hup y hy1
      · refine hd ?_
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    linarith [csInf_le hAb this]
  have hext : ∀ x : ℚ, β < x → Ext U Φ (x : ℝ) := fun x hx =>
    Ext.of_limits h.open_U h.ne hΦc fun y hy => by
      obtain ⟨t, ht, e⟩ := hup y (hx.trans_le hy)
      exact ⟨q t, h.inU t ht, hL y t ht e⟩
  -- no sequence of rays beyond `β` stays far from the complement
  have hoff : ∀ y : ℕ → ℝ, (∀ n, β < y n) → Tendsto y atTop (𝓝 β) → ∀ t : ℕ → ℝ,
      (∀ n, t n ∈ Ioo a b ∧ γ (t n) = mob θ (y n)) → ∀ ε > 0,
      (∀ᶠ n in atTop, ε ≤ infDist (q (t n)) Uᶜ) → False := by
    intro y _ hyl t ht ε hε hq
    refine h.off (fun n => (ht n).1) (ζ := mob θ β) ?_ hβJ hε hq
    refine Tendsto.congr (fun n => ((ht n).2).symm) ?_
    exact ((mob_contAt θ β).tendsto.comp (Complex.continuous_ofReal.tendsto β)).comp hyl
  have hlow : ∀ x : ℚ, Ext U Φ (x : ℝ) → β ≤ x := by
    intro x hx
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨L, hLU, hLl⟩ := hx.limit hΦc hlt
    set y : ℕ → ℝ := fun n => β + 1 / ((n : ℝ) + 1) with hy
    have hy1 : ∀ n, β < y n := fun n => by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [hy]; linarith
    have hyl : Tendsto y atTop (𝓝 β) := by
      simpa [hy] using (tendsto_const_nhds (x := β)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    choose t ht using fun n => hup (y n) (hy1 n)
    have hcl : ∀ r : ℝ, (r : ℂ) ∈ closure H := fun r => by
      have : H = {z : ℂ | 0 < z.im} := rfl
      rw [this, Complex.closure_setOfPred_lt_im]; simp
    set G := extendFrom H Φ with hG
    have hGc : ContinuousOn G (Complex.ofReal '' Ioi (x : ℝ)) := by
      refine continuousOn_extendFrom ?_ ?_
      · rintro _ ⟨r, _, rfl⟩; exact hcl r
      · rintro _ ⟨r, hr, rfl⟩
        obtain ⟨L', _, hL'⟩ := hx.limit hΦc hr
        exact ⟨L', hL'⟩
    have hGL : G β = L := extendFrom_eq (hcl β) hLl
    have hGq : ∀ n, G (y n) = q (t n) := fun n =>
      extendFrom_eq (hcl _) (hL _ _ (ht n).1 (ht n).2)
    have h1 : Tendsto (fun n => infDist (q (t n)) Uᶜ) atTop (𝓝 (infDist L Uᶜ)) := by
      refine ((continuous_infDist_pt _).tendsto L).comp ?_
      have h2 : Tendsto (fun n => G (y n)) atTop (𝓝 (G β)) :=
        (hGc _ ⟨β, hlt, rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨(Complex.continuous_ofReal.tendsto β).comp hyl,
            Eventually.of_forall fun n => ⟨_, hlt.trans (hy1 n), rfl⟩⟩)
      rw [hGL] at h2
      exact h2.congr hGq
    have hpos : 0 < infDist L Uᶜ :=
      (h.open_U.isClosed_compl.notMem_iff_infDist_pos h.ne).1 fun hn => hn hLU
    exact hoff y hy1 hyl t ht _ (half_pos hpos)
      ((h1.eventually_const_lt (half_lt_self hpos)).mono fun n hn => hn.le)
  have hxle : ((β : ℝ) : EReal) ≤ xinf U Φ := by
    refine le_iInf fun x => ?_
    split_ifs with he
    · exact EReal.coe_le_coe_iff.2 (hlow x he)
    · exact le_top
  have hxlt : ∀ y : ℝ, β < y → xinf U Φ < ((y : ℝ) : EReal) := fun y hy => by
    obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn hy
    exact (xinf_le (hext x hx1)).trans_lt (EReal.coe_lt_coe_iff.2 hx2)
  refine ⟨fun e => ?_, fun e => ?_, fun j => ?_⟩
  · rw [e] at hxle; exact absurd (le_bot_iff.1 hxle) (EReal.coe_ne_bot β)
  · have := hxlt (β + 1) (by linarith); rw [e] at this; exact not_top_lt this
  · by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ y : ℚ, β < y ∧ (y : ℝ) < β + 1 / ((n : ℝ) + 1) := fun n =>
      exists_rat_btwn (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                          linarith)
    choose y hy1 hy2 using hex
    have hyl : Tendsto (fun n => (y n : ℝ)) atTop (𝓝 β) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n => (hy1 n).le) fun n => (hy2 n).le
      simpa using (tendsto_const_nhds (x := β)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    choose t ht using fun n => hup (y n) (hy1 n)
    refine hoff _ hy1 hyl t ht (1 / ((j : ℝ) + 1)) (by positivity) (Eventually.of_forall fun n => ?_)
    by_contra hlt
    rw [not_le] at hlt
    have hup' : Tendsto (fun m : ℕ => ((y n : ℝ) : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
        atTop (𝓝[H] ((y n : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
      · have := (tendsto_const_nhds (x := ((y n : ℝ) : ℂ))).add
          (((Complex.continuous_ofReal.tendsto _).comp
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I)
        rw [Complex.ofReal_zero, zero_mul, add_zero] at this
        exact this
      · have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        generalize 1 / ((m : ℝ) + 1) = r at h1
        show 0 < (((y n : ℝ) : ℂ) + (r : ℂ) * Complex.I).im
        simpa using h1
    have h1 := (((continuous_infDist_pt Uᶜ).tendsto _).comp
      ((hL _ _ (ht n).1 (ht n).2).comp hup')).eventually_lt_const hlt
    obtain ⟨m0, hm0⟩ := eventually_atTop.1 h1
    obtain ⟨m, hm, hm'⟩ := hno (y n) (hxlt _ (hy1 n)) m0
    exact absurd (hm0 m hm) (not_lt.2 hm'.le)

end ArcData
end CriticalFK.P1132
