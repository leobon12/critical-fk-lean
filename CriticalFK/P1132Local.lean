import CriticalFK.P1097Interfaces
import MoT.S05M3C

/-! Local continuation of a disk chart along a free boundary arc: the logarithm
of the inverse chart is reflected with `MoT.S05M3.reflect`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Metric
open scoped Classical
namespace CriticalFK.P1132

/-- A point which is off the domain is approached only near the unit circle. -/
theorem norm_to_one {W : Set ℂ} {R Ri q : ℂ → ℂ} {l : Filter ℂ} {p : ℂ}
    (hRc : ContinuousOn R (ball 0 1)) (hRW : MapsTo R (ball 0 1) W)
    (hRm : MapsTo Ri W (ball 0 1)) (hRl : ∀ w ∈ W, R (Ri w) = w)
    (hq : Tendsto q l (𝓝 p)) (hp : p ∉ W) (hW : ∀ᶠ z in l, q z ∈ W) :
    Tendsto (fun z => ‖Ri (q z)‖) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs : closedBall (0 : ℂ) (1 - ε) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  have h1 : IsCompact (R '' closedBall (0 : ℂ) (1 - ε)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hRc.mono hs)
  have h2 : p ∉ R '' closedBall (0 : ℂ) (1 - ε) := fun h => by
    obtain ⟨w, hw, e⟩ := h
    exact hp (e ▸ hRW (hs hw))
  filter_upwards [hq.eventually (h1.isClosed.isOpen_compl.mem_nhds h2), hW] with z hz hzW
  have h3 := mem_ball_zero_iff.1 (hRm hzW)
  have h4 : 1 - ε < ‖Ri (q z)‖ := by
    by_contra hn
    exact hz ⟨_, mem_closedBall_zero_iff.2 (not_lt.1 hn), hRl _ hzW⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem mem_closure_H (x : ℝ) : (x : ℂ) ∈ closure H := by
  have : H = {z : ℂ | 0 < z.im} := rfl
  rw [this, Complex.closure_setOfPred_lt_im]; simp

/-- The local data of a chart at the point `t` of a free boundary arc. -/
structure Free (W : Set ℂ) (R Ri q : ℂ → ℂ) (t s : ℝ) : Prop where
  pos : 0 < s
  contR : ContinuousOn R (ball 0 1)
  mapR : MapsTo R (ball 0 1) W
  mapRi : MapsTo Ri W (ball 0 1)
  left : ∀ w ∈ W, R (Ri w) = w
  diffRi : DifferentiableOn ℂ Ri W
  diff : DifferentiableOn ℂ q (H ∩ ball (t : ℂ) s)
  maps : MapsTo q (H ∩ ball (t : ℂ) s) W
  inj : InjOn q (H ∩ ball (t : ℂ) s)
  lim : ∀ x : ℝ, (x : ℂ) ∈ ball (t : ℂ) s → Tendsto q (𝓝[H] (x : ℂ)) (𝓝 (q x))
  off : ∀ x : ℝ, (x : ℂ) ∈ ball (t : ℂ) s → q x ∉ W

/-- **Local continuation.** `Ψ` is the reflected inverse chart. -/
theorem Free.local {W : Set ℂ} {R Ri q : ℂ → ℂ} {t s : ℝ} (h : Free W R Ri q t s) :
    ∃ Ψ : ℂ → ℂ, ∃ r > 0, r ≤ s ∧ map Ψ (𝓝 (t : ℂ)) = 𝓝 (Ψ t) ∧
      (∀ x : ℝ, (x : ℂ) ∈ ball (t : ℂ) r → ‖Ψ x‖ = 1 ∧
        Tendsto (fun z => Ri (q z)) (𝓝[H] (x : ℂ)) (𝓝 (Ψ x))) ∧
      ∀ z ∈ ball (t : ℂ) r, (‖Ψ z‖ < 1 → z ∈ H ∧ Ψ z = Ri (q z)) ∧ (‖Ψ z‖ = 1 → z.im = 0) := by
  have hHo : IsOpen H := hWin.isOpen
  have hnear : ∀ {r : ℝ} (x : ℝ), (x : ℂ) ∈ ball (t : ℂ) r →
      ∀ᶠ z in 𝓝[H] (x : ℂ), z ∈ H ∩ ball (t : ℂ) r := fun x hx =>
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx))
  have hn1 : ∀ x : ℝ, (x : ℂ) ∈ ball (t : ℂ) s →
      Tendsto (fun z => ‖Ri (q z)‖) (𝓝[H] (x : ℂ)) (𝓝 1) := fun x hx =>
    norm_to_one h.contR h.mapR h.mapRi h.left (h.lim x hx) (h.off x hx)
      ((hnear x hx).mono fun z hz => h.maps hz)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.1
    ((hn1 t (mem_ball_self h.pos)).eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num))
  set ρ := min δ s with hρ
  have hρ0 : 0 < ρ := lt_min hδ h.pos
  set S := H ∩ ball (t : ℂ) ρ with hS
  have hSs : S ⊆ H ∩ ball (t : ℂ) s := inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _))
  have hSo : IsOpen S := hHo.inter isOpen_ball
  have hhalf : ∀ z ∈ S, 1 / 2 < ‖Ri (q z)‖ := fun z hz =>
    hd ⟨ball_subset_ball (min_le_left _ _) hz.2, hz.1⟩
  have hSne : S.Nonempty := by
    have : (𝓝[H] (t : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_H t)
    exact (hnear (r := ρ) t (mem_ball_self hρ0)).exists
  have hSsc : IsSimplyConnected S := by
    have hcv : Convex ℝ S := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
    have := hcv.contractibleSpace hSne
    exact SimplyConnectedSpace.ofContractible _
  have hgd : DifferentiableOn ℂ (fun z => Ri (q z)) S :=
    h.diffRi.comp (h.diff.mono hSs) fun z hz => h.maps (hSs hz)
  obtain ⟨L, hLd, hL⟩ := InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected hSo hSsc
    hgd fun z hz h0 => by have := hhalf z hz; rw [h0, norm_zero] at this; norm_num at this
  set K : ℂ → ℂ := fun z => -Complex.I * L z with hK
  have hKe : ∀ z ∈ S, Complex.exp (Complex.I * K z) = Ri (q z) := fun z hz => by
    rw [← hL z hz, hK]
    congr 1
    linear_combination (-L z) * Complex.I_mul_I
  have hKn : ∀ z : ℂ, ‖Complex.exp (Complex.I * z)‖ = Real.exp (-z.im) := fun z => by
    rw [Complex.norm_exp]; simp
  have hKi : ∀ z ∈ S, (K z).im = -Real.log ‖Ri (q z)‖ := fun z hz => by
    rw [← hKe z hz, hKn, Real.log_exp, neg_neg]
  have hlt1 : ∀ z ∈ S, ‖Ri (q z)‖ < 1 := fun z hz => mem_ball_zero_iff.1 (h.mapRi (h.maps (hSs hz)))
  obtain ⟨hE, hext, hlim⟩ := MoT.S05M3.reflect (K := K) (a := t) hρ0 (Real.log_nonneg one_le_two)
    (hLd.const_mul _)
    (fun z hz w hw e => by
      have : Ri (q z) = Ri (q w) := by rw [← hKe z hz, ← hKe w hw, e]
      refine h.inj (hSs hz) (hSs hw) ?_
      rw [← h.left _ (h.maps (hSs hz)), this, h.left _ (h.maps (hSs hw))])
    (fun z hz => by
      show 0 < (K z).im
      rw [hKi z hz]
      have := Real.log_neg ((by norm_num : (0 : ℝ) < 1 / 2).trans (hhalf z hz)) (hlt1 z hz)
      linarith)
    (fun z hz => by
      rw [hKi z hz]
      have := Real.log_le_log (by norm_num) (hhalf z hz).le
      rw [one_div, Real.log_inv] at this
      linarith)
    fun x hx => by
      have hxs := ball_subset_ball (min_le_right δ s) hx
      have h1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp (hn1 x hxs)).neg
      rw [Real.log_one, neg_zero] at h1
      exact h1.congr' ((hnear x hx).mono fun z hz => (hKi z hz).symm)
  set E := extendFrom (points hWin) K with hEdef
  set T := QuantumZipper.CA.schwarzReflect E with hT
  have htB : (t : ℂ) ∈ ball (t : ℂ) (ρ / 2) := mem_ball_self (half_pos hρ0)
  have hTr : ∀ y : ℝ, T y = E y := fun y => by simp [hT, QuantumZipper.CA.schwarzReflect]
  have hst : HasStrictDerivAt T (deriv T t) t :=
    (hE.differentiableOn_schwarzReflect.analyticAt (isOpen_ball.mem_nhds htB)).hasStrictDerivAt
  have hT0 : deriv T t ≠ 0 := fun h0 => by
    have := (hE.deriv_schwarzReflect_pos htB).2
    rw [← hT, h0] at this; simp at this
  have hexp : HasStrictDerivAt (fun z => Complex.exp (Complex.I * T z))
      (Complex.exp (Complex.I * T t) * (Complex.I * deriv T t)) (t : ℂ) :=
    (hst.const_mul Complex.I).cexp
  refine ⟨fun z => Complex.exp (Complex.I * T z), ρ / 2, half_pos hρ0,
    (half_le_self hρ0.le).trans (min_le_right _ _),
    hexp.map_nhds_eq (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero Complex.I_ne_zero hT0)),
    fun x hx => ⟨?_, ?_⟩, fun z hz => ⟨fun hlt => ?_, fun he => ?_⟩⟩
  · show ‖Complex.exp (Complex.I * T x)‖ = 1
    rw [hKn, (hE.im_schwarzReflect hx).2.1 (by simp)]; simp
  · show Tendsto _ _ (𝓝 (Complex.exp (Complex.I * T x)))
    rw [hTr]
    have h1 : Tendsto (fun z => Complex.exp (Complex.I * K z)) (𝓝[H] (x : ℂ))
        (𝓝 (Complex.exp (Complex.I * E x))) :=
      (Complex.continuous_exp.tendsto _).comp ((hlim x hx (by simp)).const_mul _)
    have hxρ := ball_subset_ball (half_le_self hρ0.le) hx
    exact h1.congr' ((hnear x hxρ).mono fun z hz => hKe z hz)
  · have hlt : ‖Complex.exp (Complex.I * T z)‖ < 1 := hlt
    rw [hKn, Real.exp_lt_one_iff] at hlt
    have him := hE.im_schwarzReflect hz
    have hz0 : 0 < z.im := by
      rcases lt_trichotomy z.im 0 with h0 | h0 | h0
      · have := him.2.2 h0; rw [← hT] at this; linarith
      · have := him.2.1 h0; rw [← hT] at this; linarith
      · exact h0
    refine ⟨hz0, ?_⟩
    have h2 : T z = K z := by
      rw [hT, QuantumZipper.CA.schwarzReflect, ite_eq_left hz0.le]
      exact hext z ⟨hz0, hz⟩
    show Complex.exp (Complex.I * T z) = _
    rw [h2]
    exact hKe z ⟨hz0, ball_subset_ball (half_le_self hρ0.le) hz⟩
  · have he : ‖Complex.exp (Complex.I * T z)‖ = 1 := he
    rw [hKn, Real.exp_eq_one_iff] at he
    have him := hE.im_schwarzReflect hz
    rcases lt_trichotomy z.im 0 with h0 | h0 | h0
    · have := him.2.2 h0; rw [← hT] at this; linarith
    · exact h0
    · have := him.1 h0; rw [← hT] at this; linarith

/-- The boundary prime end. -/
def pe (Ri q : ℂ → ℂ) (x : ℝ) : ℂ := extendFrom H (fun z => Ri (q z)) x

/-- **The prime end at `t`**: it is a point of the circle, the chart has the
physical boundary value there, and all prime ends nearby belong to the arc. -/
theorem Free.prime {W : Set ℂ} {R Ri q : ℂ → ℂ} {t s : ℝ} (h : Free W R Ri q t s) :
    pe Ri q t ∈ sphere (0 : ℂ) 1 ∧
    Tendsto (fun z => Ri (q z)) (𝓝[H] (t : ℂ)) (𝓝 (pe Ri q t)) ∧
    Tendsto R (𝓝[ball (0 : ℂ) 1] (pe Ri q t)) (𝓝 (q t)) ∧
    ∀ᶠ ζ in 𝓝[sphere (0 : ℂ) 1] (pe Ri q t), ∃ x : ℝ, (x : ℂ) ∈ ball (t : ℂ) s ∧ pe Ri q x = ζ := by
  obtain ⟨Ψ, r, hr, hrs, hmap, hreal, hup⟩ := h.local
  have hpe : ∀ x : ℝ, (x : ℂ) ∈ ball (t : ℂ) r → pe Ri q x = Ψ x := fun x hx =>
    extendFrom_eq (mem_closure_H x) (hreal x hx).2
  have ht := mem_ball_self (x := (t : ℂ)) hr
  rw [hpe t ht]
  refine ⟨mem_sphere_zero_iff_norm.2 (hreal t ht).1, (hreal t ht).2, fun N hN => ?_, ?_⟩
  · obtain ⟨O, hO, hON⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (mem_map.1 (h.lim t (mem_ball_self h.pos) hN))
    have h1 : Ψ '' (O ∩ ball (t : ℂ) r) ∈ 𝓝 (Ψ t) := by
      rw [← hmap]; exact image_mem_map (inter_mem hO (ball_mem_nhds _ hr))
    show ∀ᶠ ζ in 𝓝[ball (0 : ℂ) 1] (Ψ t), R ζ ∈ N
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with ζ hζ hζ1
    obtain ⟨z, hz, rfl⟩ := hζ
    obtain ⟨hzH, e⟩ := (hup z hz.2).1 (mem_ball_zero_iff.1 hζ1)
    rw [e, h.left _ (h.maps ⟨hzH, ball_subset_ball hrs hz.2⟩)]
    exact hON ⟨hz.1, hzH⟩
  · have h1 : Ψ '' ball (t : ℂ) r ∈ 𝓝 (Ψ t) := by
      rw [← hmap]; exact image_mem_map (ball_mem_nhds _ hr)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with ζ hζ hζ1
    obtain ⟨z, hz, rfl⟩ := hζ
    have h2 := (hup z hz).2 (mem_sphere_zero_iff_norm.1 hζ1)
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h2])
    rw [e] at hz ⊢
    exact ⟨z.re, ball_subset_ball hrs hz, hpe _ hz⟩

end CriticalFK.P1132
