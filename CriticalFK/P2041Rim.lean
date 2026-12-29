import CriticalFK.P2041Cut

/-! P2041, part 4: **finitely many local targets catch every long arc of the rim** (`exists_caught`): for a circle in the sphere with dense targets there is N such that every connected part of the rim
from P to the outside of G contains a target of local number at most N. Two targets near a point z of the circle cut off a small cap at z (`cap`); a connected set which avoids both lies in the cap or
outside it. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P2041

/-- The side of w for the line through a and b. -/
def ell (a b w : ℂ) : ℝ := (w.re - a.re) * (b.im - a.im) - (w.im - a.im) * (b.re - a.re)

theorem ell_zero {a b w : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hw : ‖w‖ = 1) (hab : a ≠ b) (h : ell a b w = 0) : w = a ∨ w = b := by
  have sq : ∀ {z : ℂ}, ‖z‖ = 1 → z.re * z.re + z.im * z.im = 1 := fun {z} hz => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]; norm_num
  have a1 := sq ha; have b1 := sq hb; have w1 := sq hw
  set p := b.re - a.re with hp
  set q := b.im - a.im with hq
  have hD : 0 < p * p + q * q := by
    rcases (add_nonneg (mul_self_nonneg p) (mul_self_nonneg q)).lt_or_eq with h | h
    · exact h
    · exfalso; apply hab
      have h1 : p = 0 := by nlinarith [mul_self_nonneg p, mul_self_nonneg q]
      have h2 : q = 0 := by nlinarith [mul_self_nonneg p, mul_self_nonneg q]
      exact Complex.ext (by linarith) (by linarith)
  unfold ell at h
  rw [← hp, ← hq] at h
  set t := ((w.re - a.re) * p + (w.im - a.im) * q) / (p * p + q * q) with ht
  have t0 : t * (p * p + q * q) = (w.re - a.re) * p + (w.im - a.im) * q := div_mul_cancel₀ _ hD.ne'
  have e1 : w.re = a.re + t * p := by
    have : (w.re - a.re - t * p) * (p * p + q * q) = 0 := by linear_combination q * h - p * t0
    have := (mul_eq_zero.1 this).resolve_right hD.ne'
    linarith
  have e2 : w.im = a.im + t * q := by
    have : (w.im - a.im - t * q) * (p * p + q * q) = 0 := by linear_combination (-p) * h - q * t0
    have := (mul_eq_zero.1 this).resolve_right hD.ne'
    linarith
  have e3 : b.re = a.re + p := by rw [hp]; ring
  have e4 : b.im = a.im + q := by rw [hq]; ring
  have c1 : 2 * (a.re * p + a.im * q) + (p * p + q * q) = 0 := by rw [e3, e4] at b1; linarith
  have c2 : t * (2 * (a.re * p + a.im * q) + t * (p * p + q * q)) = 0 := by rw [e1, e2] at w1; linarith
  have c3 : t * (t - 1) * (p * p + q * q) = 0 := by linear_combination c2 - t * c1
  rcases mul_eq_zero.1 ((mul_eq_zero.1 c3).resolve_right hD.ne') with h | h
  · left; exact Complex.ext (by rw [e1, h]; ring) (by rw [e2, h]; ring)
  · right
    have h : t = 1 := by linarith
    exact Complex.ext (by rw [e1, h, e3]; ring) (by rw [e2, h, e4]; ring)

theorem ell_cont : Continuous fun x : (ℂ × ℂ) × ℂ => ell x.1.1 x.1.2 x.2 := by unfold ell; fun_prop

/-- **A small cap** between two targets. -/
theorem cap {y : ℕ → ℂ} (hd : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closure (range y)) {z : ℂ} (hz : ‖z‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ i i', y i ≠ y i' ∧ ‖y i - z‖ < ε ∧ ‖y i' - z‖ < ε ∧ 0 < ell (y i) (y i') z ∧ ∀ w : ℂ, ‖w‖ = 1 → ε ≤ ‖w - z‖ → ell (y i) (y i') w < 0 := by
  have z1 : z.re * z.re + z.im * z.im = 1 := by rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]; norm_num
  obtain ⟨θ, h1, h2, h3⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧ 1 - ε ^ 2 / 2 < Real.cos θ := by
    have a : ∀ᶠ θ in 𝓝 (0 : ℝ), 1 - ε ^ 2 / 2 < Real.cos θ := Real.continuous_cos.continuousAt.eventually_const_lt (by rw [Real.cos_zero]; nlinarith [pow_pos hε 2])
    have a' : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 1 - ε ^ 2 / 2 < Real.cos θ := a.filter_mono nhdsWithin_le_nhds
    have b : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ < Real.pi := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds Real.pi_pos)
    obtain ⟨θ, ⟨h1, h2⟩, h3⟩ := ((a'.and b).and self_mem_nhdsWithin).exists
    exact ⟨θ, h3, h2, h1⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi h1 h2
  have hcs := Real.sin_sq_add_cos_sq θ
  set s := Real.sin θ
  set c := Real.cos θ
  let a₀ : ℂ := ⟨z.re * c + z.im * s, z.im * c - z.re * s⟩
  let b₀ : ℂ := ⟨z.re * c - z.im * s, z.im * c + z.re * s⟩
  have hv : ∀ w : ℂ, ell a₀ b₀ w = 2 * s * (w.re * z.re + w.im * z.im - c) := fun w => by
    simp only [ell, a₀, b₀]
    linear_combination (-2 * s * c) * z1
  have nsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := fun w => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have one : ∀ {w : ℂ}, w.re * w.re + w.im * w.im = 1 → ‖w‖ = 1 := fun {w} h => by
    have := nsq w; rw [h] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have ha₀ : ‖a₀‖ = 1 := one (by simp only [a₀]; linear_combination (c ^ 2 + s ^ 2) * z1 + hcs)
  have hb₀ : ‖b₀‖ = 1 := one (by simp only [b₀]; linear_combination (c ^ 2 + s ^ 2) * z1 + hcs)
  have near : ∀ {w : ℂ}, ‖w - z‖ ^ 2 = 2 - 2 * c → ‖w - z‖ < ε := fun {w} h => by
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [h]; linarith
  have na : ‖a₀ - z‖ < ε := near (by rw [nsq]; simp only [a₀, Complex.sub_re, Complex.sub_im]; linear_combination (c ^ 2 + s ^ 2 - 2 * c + 1) * z1 + hcs)
  have nb : ‖b₀ - z‖ < ε := near (by rw [nsq]; simp only [b₀, Complex.sub_re, Complex.sub_im]; linear_combination (c ^ 2 + s ^ 2 - 2 * c + 1) * z1 + hcs)
  have C0 : IsCompact {w : ℂ | ‖w‖ = 1 ∧ ε ≤ ‖w - z‖} := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ((isClosed_eq continuous_norm continuous_const).inter (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)) ?_
    rintro w ⟨h, -⟩; exact mem_closedBall_zero_iff.2 h.le
  have far : ∀ᶠ x : ℂ × ℂ in 𝓝 (a₀,b₀), ∀ w ∈ {w : ℂ | ‖w‖ = 1 ∧ ε ≤ ‖w - z‖}, ell x.1 x.2 w < 0 := by
    refine C0.eventually_forall_of_forall_eventually fun w hw => ?_
    refine (ell_cont.continuousAt (x := ((a₀,b₀),w))).eventually_lt_const ?_
    show ell a₀ b₀ w < 0
    rw [hv]
    have g1 := nsq (w - z)
    have g2 := nsq w
    rw [hw.1] at g2
    simp only [Complex.sub_re, Complex.sub_im] at g1
    have g3 : ε ^ 2 ≤ ‖w - z‖ ^ 2 := pow_le_pow_left₀ hε.le hw.2 2
    have g4 : w.re * z.re + w.im * z.im - c < 0 := by nlinarith
    nlinarith
  have at_z : ∀ᶠ x : ℂ × ℂ in 𝓝 (a₀,b₀), 0 < ell x.1 x.2 z := by
    have hc : Continuous fun x : ℂ × ℂ => ell x.1 x.2 z := ell_cont.comp (by fun_prop : Continuous fun x : ℂ × ℂ => (x,z))
    refine (hc.continuousAt (x := (a₀,b₀))).eventually_const_lt ?_
    show 0 < ell a₀ b₀ z
    rw [hv, z1]
    have : c < 1 := by nlinarith [mul_pos hs hs, sq_nonneg (c - 1)]
    nlinarith
  have na' : ∀ᶠ x : ℂ × ℂ in 𝓝 (a₀,b₀), ‖x.1 - z‖ < ε ∧ ‖x.2 - z‖ < ε :=
    (((by fun_prop : Continuous fun x : ℂ × ℂ => ‖x.1 - z‖).continuousAt (x := (a₀,b₀))).eventually_lt_const na).and
      (((by fun_prop : Continuous fun x : ℂ × ℂ => ‖x.2 - z‖).continuousAt (x := (a₀,b₀))).eventually_lt_const nb)
  obtain ⟨U, hU, W, hW, h⟩ := mem_nhds_prod_iff.1 (far.and (at_z.and na'))
  obtain ⟨_, i1, i, rfl⟩ := mem_closure_iff_nhds.1 (hd a₀ ha₀) U hU
  obtain ⟨_, i2, i', rfl⟩ := mem_closure_iff_nhds.1 (hd b₀ hb₀) W hW
  obtain ⟨k1, k2, k3, k4⟩ := h (mk_mem_prod i1 i2)
  refine ⟨i, i', fun e => ?_, k3, k4, k2, fun w h1 h2 => k1 w ⟨h1, h2⟩⟩
  simp only at k2
  rw [e] at k2
  exact absurd k2 (by simp [ell])

/-- Every connected part of S from P to the outside of G contains one of the entries 0, …, N of the list l. -/
def Caught (P G S : Set Sph) (l : ℕ → Option Sph) (N : ℕ) : Prop :=
  ∀ K ⊆ S, IsPreconnected K → (K ∩ P).Nonempty → (K \ G).Nonempty → ∃ p ≤ N, ∃ z ∈ K, l p = some z

theorem Caught.mono {P G S : Set Sph} {l : ℕ → Option Sph} {N N' : ℕ} (h : Caught P G S l N) (hN : N ≤ N') : Caught P G S l N' := fun K a b c d =>
  let ⟨p, h1, h2⟩ := h K a b c d; ⟨p, h1.trans hN, h2⟩

/-- **The bound.** -/
theorem exists_caught {e : ℂ → Sph} (he : Continuous e) (hi : InjOn e (closedBall 0 1)) {y : ℕ → ℂ} (hy : ∀ i, ‖y i‖ = 1) (hd : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closure (range y))
    {P G O : Set Sph} (hG : IsOpen G) (hPG : closure P ⊆ G) (hO : IsOpen O) (hGO : closure G ⊆ O) {l : ℕ → Option Sph} (hl : ∀ i, e (y i) ∈ O → ∃ p, l p = some (e (y i)))
    {S : Set Sph} (hS : S ⊆ e '' {z | ‖z‖ = 1}) : ∃ N, Caught P G S l N := by
  -- the points of the circle over the frontier of G
  have hM : IsCompact {z : ℂ | ‖z‖ = 1 ∧ e z ∈ frontier G} := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ((isClosed_eq continuous_norm continuous_const).inter (isClosed_frontier.preimage he)) ?_
    rintro w ⟨h, -⟩; exact mem_closedBall_zero_iff.2 h.le
  have one : ∀ z ∈ {z : ℂ | ‖z‖ = 1 ∧ e z ∈ frontier G}, ∃ U ∈ 𝓝 z, ∃ N : ℕ, ∃ i i', y i ≠ y i' ∧ (∃ p ≤ N, l p = some (e (y i))) ∧ (∃ p ≤ N, l p = some (e (y i'))) ∧
      (∀ w ∈ U, 0 < ell (y i) (y i') w) ∧ ∀ w : ℂ, ‖w‖ = 1 → e w ∈ P → ell (y i) (y i') w < 0 := fun z ⟨hz, hzG⟩ => by
    have h1 : e z ∈ O \ closure P := ⟨hGO hzG.1, fun h => by
      have := hG.frontier_eq ▸ hzG
      exact this.2 (hPG h)⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ((hO.sdiff isClosed_closure).preimage he) z h1
    obtain ⟨i, i', h2, h3, h4, h5, h6⟩ := cap hd hz hε
    obtain ⟨p, hp⟩ := hl i (hb (by rwa [mem_ball, dist_eq_norm])).1
    obtain ⟨p', hp'⟩ := hl i' (hb (by rwa [mem_ball, dist_eq_norm])).1
    refine ⟨{w | 0 < ell (y i) (y i') w}, ?_, max p p', i, i', h2, ⟨p, le_max_left _ _, hp⟩, ⟨p', le_max_right _ _, hp'⟩, fun w hw => hw, fun w hw hwP => h6 w hw ?_⟩
    · exact (isOpen_lt continuous_const (ell_cont.comp (by fun_prop : Continuous fun w : ℂ => ((y i,y i'),w)))).mem_nhds h5
    · by_contra h
      exact (hb (show w ∈ ball z ε by rw [mem_ball, dist_eq_norm]; exact not_le.1 h)).2 (subset_closure hwP)
  choose! U hU N i i' h1 h2 h3 h4 h5 using one
  obtain ⟨t, ht, hc⟩ := hM.elim_nhds_subcover U hU
  refine ⟨t.sup N, fun K hK hKc hKP hKG => ?_⟩
  obtain ⟨x, hxK, hxP⟩ := hKP
  obtain ⟨v, hvK, hvG⟩ := hKG
  obtain ⟨_, hfK, hfG⟩ : (K ∩ frontier G).Nonempty := by
    by_contra h
    have h' : ∀ a ∈ K, a ∈ closure G → a ∈ G := fun a ha hc => by
      by_contra hn; exact h ⟨a, ha, hG.frontier_eq ▸ ⟨hc, hn⟩⟩
    obtain ⟨a, -, ha, hb⟩ := hKc G (closure G)ᶜ hG isClosed_closure.isOpen_compl (fun a ha => by
      by_cases hc : a ∈ closure G
      · exact .inl (h' a ha hc)
      · exact .inr hc) ⟨x, hxK, hPG (subset_closure hxP)⟩ ⟨v, hvK, fun hc => hvG (h' v hvK hc)⟩
    exact hb (subset_closure ha)
  obtain ⟨w, hw, rfl⟩ := hS (hK hfK)
  obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 (hc ⟨hw, hfG⟩)
  have hz := ht z hzt
  have hN : N z ≤ t.sup N := Finset.le_sup hzt
  by_contra hno
  push Not at hno
  obtain ⟨p, hp, hp'⟩ := h2 z hz
  obtain ⟨q, hq, hq'⟩ := h3 z hz
  have off1 : e (y (i z)) ∉ K := fun h => hno p (hp.trans hN) _ h hp'
  have off2 : e (y (i' z)) ∉ K := fun h => hno q (hq.trans hN) _ h hq'
  -- the preimage on the circle is connected
  let f : sphere (0 : ℂ) 1 → Sph := fun s => e s
  have hf : Continuous f := he.comp continuous_subtype_val
  have hfi : Function.Injective f := fun s s' h => Subtype.ext (hi (sphere_subset_closedBall s.2) (sphere_subset_closedBall s'.2) h)
  have hfe := hf.isClosedEmbedding hfi
  have hr : f '' (f ⁻¹' K) = K := image_preimage_eq_of_subset fun a ha => by
    obtain ⟨b, hb, rfl⟩ := hS (hK ha); exact ⟨⟨b, mem_sphere_zero_iff_norm.2 hb⟩, rfl⟩
  have hL : IsPreconnected (f ⁻¹' K) := hfe.isInducing.isPreconnected_image.1 (hr.symm ▸ hKc)
  obtain ⟨x', hx', rfl⟩ := hS (hK hxK)
  have hcont : Continuous fun s : sphere (0 : ℂ) 1 => ell (y (i z)) (y (i' z)) s := ell_cont.comp (by fun_prop : Continuous fun s : sphere (0 : ℂ) 1 => ((y (i z),y (i' z)),(s : ℂ)))
  obtain ⟨s, hsK, hs⟩ := hL.intermediate_value (a := ⟨x', mem_sphere_zero_iff_norm.2 hx'⟩) (b := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩) hxK hfK hcont.continuousOn
    ⟨(h5 z hz x' hx' hxP).le, (h4 z hz w hwz).le⟩
  rcases ell_zero (hy _) (hy _) (mem_sphere_zero_iff_norm.1 s.2) (h1 z hz) hs with e1 | e1
  · exact off1 (e1 ▸ hsK)
  · exact off2 (e1 ▸ hsK)

end CriticalFK.P2041
#print axioms CriticalFK.P2041.exists_caught
