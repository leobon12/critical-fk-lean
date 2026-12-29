import CriticalFK.P220Index
import CriticalFK.P209Loops
import IGBlueprint.Lib.N30_1Arc
import IGBlueprint.Lib.N30_1Disk
import IGBlueprint.Lib.WindSwapBase

/-! Pushing a path off a Jordan curve of the sphere, to the side on which it stays. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
namespace CriticalFK.P220
open P209

theorem twoSides_unique {T A B A' B' : Set Sph} (h : TwoSides T A B) (h' : TwoSides T A' B') :
    (A = A' ∧ B = B') ∨ (A = B' ∧ B = A') := by
  have hB : ∀ {P Q}, TwoSides T P Q → Q = Tᶜ \ P := fun h => by
    rw [← h.union, union_sdiff_left]; exact (sdiff_eq_left.2 h.disj.symm).symm
  obtain ⟨a, ha⟩ := h.connA.nonempty
  rcases (h'.union.symm ▸ h.union ▸ Or.inl ha : a ∈ A' ∪ B') with h1 | h1
  · have e : A = A' := (h.compA ha).symm.trans (h'.compA h1)
    exact Or.inl ⟨e, by rw [hB h, hB h', e]⟩
  · have e : A = B' := (h.compA ha).symm.trans (h'.symm.compA h1)
    exact Or.inr ⟨e, by rw [hB h, hB h'.symm, e]⟩

/-- Radial push of the plane, trivial away from the unit disk. -/
def pushC (p : ℝ × ℂ) : ℂ := (Real.exp (p.1 * min 1 (max 0 (2 - ‖p.2‖))) : ℂ) * p.2

theorem pushC_continuous : Continuous pushC := by unfold pushC; fun_prop

theorem pushC_norm (u : ℝ) (z : ℂ) :
    ‖pushC (u, z)‖ = Real.exp (u * min 1 (max 0 (2 - ‖z‖))) * ‖z‖ := by
  unfold pushC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

def pushS (p : ℝ × Sph) : Sph := p.2.elim pole fun z => pt (pushC (p.1, z))

theorem pushS_zero (x : Sph) : pushS (0, x) = x := by
  rcases x with _ | z
  · rfl
  · show pt (pushC (0, z)) = pt z
    simp [pushC]

theorem pushS_continuous : Continuous pushS := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u, x⟩
  rcases x with _ | z
  · have ho : IsOpen (pt '' closedBall 0 2)ᶜ :=
      ((isCompact_closedBall (0 : ℂ) 2).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hp : (pole : Sph) ∈ (pt '' closedBall 0 2)ᶜ := by
      rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
    have he : ∀ᶠ p : ℝ × Sph in 𝓝 (u, pole), pushS p = p.2 := by
      filter_upwards [(continuous_snd.tendsto (u, pole)).eventually (ho.mem_nhds hp)] with p hpo
      obtain ⟨v, y⟩ := p
      rcases y with _ | w
      · rfl
      · have hw : 2 < ‖w‖ := by
          by_contra hcon
          exact hpo ⟨w, by simpa using hcon, rfl⟩
        show pt (pushC (v, w)) = pt w
        have : max 0 (2 - ‖w‖) = 0 := max_eq_left (by linarith)
        simp [pushC, this]
    exact (continuousAt_congr he).2 continuous_snd.continuousAt
  · have hemb : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) (pt : ℂ → Sph)) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    have h := hemb.continuousAt_iff (g := pushS) (x := (u, z))
    exact h.1 ((OnePoint.continuous_coe.comp pushC_continuous).continuousAt)

theorem pushS_in {u : ℝ} (hu : u < 0) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    pushS (u, pt z) ∉ pt '' sphere 0 1 := by
  rintro ⟨w, hw, he⟩
  have : w = pushC (u, z) := OnePoint.coe_injective he
  rw [mem_sphere_zero_iff_norm, this, pushC_norm] at hw
  have h1 : min 1 (max 0 (2 - ‖z‖)) = 1 :=
    min_eq_left (le_max_of_le_right (by linarith))
  rw [h1, mul_one] at hw
  have h2 := Real.exp_lt_one_iff.2 hu
  nlinarith [norm_nonneg z, Real.exp_pos u]

theorem pushS_out {u : ℝ} (hu : 0 < u) {x : Sph} (hx : ∀ z, x = pt z → 1 ≤ ‖z‖) :
    pushS (u, x) ∉ pt '' sphere 0 1 := by
  rintro ⟨w, hw, he⟩
  rcases x with _ | z
  · exact OnePoint.coe_ne_infty w he
  have hz := hx z rfl
  have : w = pushC (u, z) := OnePoint.coe_injective he
  rw [mem_sphere_zero_iff_norm, this, pushC_norm] at hw
  rcases le_or_gt 2 ‖z‖ with h2 | h2
  · have h1 : max 0 (2 - ‖z‖) = 0 := max_eq_left (by linarith)
    rw [h1] at hw
    norm_num at hw
    linarith
  · have h1 : 0 < min 1 (max 0 (2 - ‖z‖)) :=
      lt_min one_pos (lt_max_of_lt_right (by linarith))
    have h3 := Real.one_lt_exp_iff.2 (mul_pos hu h1)
    nlinarith

theorem isJordan_circle : LQGMetric.JordanMap.IsJordanCurve (sphere (0 : ℂ) 1) :=
  ⟨id, continuousOn_id, injOn_id _, by simp⟩

/-- Every simple loop of the sphere is the image of the unit circle. -/
theorem exists_flatten {a : ST3.Loop} (ha : a.IsSimple) {x : Sph} (hx : x ∉ a.trace) :
    ∃ Φ : Sph ≃ₜ Sph, Φ '' a.trace = pt '' sphere 0 1 := by
  have hf : ∃ f : Sph ≃ₜ Sph, f x = pole := by
    cases x using OnePoint.rec with
    | infty => exact ⟨Homeomorph.refl _, rfl⟩
    | coe z => exact ⟨IGBlueprint.Lib.SphereTopology.toPole z, IGBlueprint.Lib.SphereTopology.toPole_self z⟩
  obtain ⟨f, hf⟩ := hf
  have hb : (a.map f).IsSimple := P38.loop_map_simple f ha
  have hbt : (a.map f).trace = f '' a.trace := P38.loop_map_trace f a
  have hp : OnePoint.infty ∉ (a.map f).trace := by
    rw [hbt]
    rintro ⟨y, hy, hyx⟩
    exact hx (f.injective (hyx.trans hf.symm) ▸ hy)
  have e : pt '' P39.planeTrace (a.map f) = (a.map f).trace := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      cases y using OnePoint.rec with
      | infty => exact (hp hy).elim
      | coe z => exact ⟨z, hy, rfl⟩
  obtain ⟨γ, hγc, hγi, hγ⟩ := P39.planeTrace_jordan hb hp
  obtain ⟨G, hG, -⟩ := IGBlueprint.Lib.N30_1Arc.exists_homeo_param hγc hγi
  refine ⟨f.trans G.symm.onePointCongr, ?_⟩
  have h1 : (f.trans G.symm.onePointCongr) '' a.trace =
      G.symm.onePointCongr '' (f '' a.trace) := by rw [← image_comp]; rfl
  rw [h1, ← hbt, ← e, hγ.symm, ← image_comp, ← image_comp]
  have h2 : ∀ z ∈ sphere (0 : ℂ) 1, ((G.symm.onePointCongr ∘ pt) ∘ γ) z = pt z := by
    intro z hz
    show pt (G.symm (γ z)) = pt z
    rw [← hG z hz, G.symm_apply_apply]
  exact image_congr h2

/-- A motion of the sphere which takes the closed sides of the curve off the curve. -/
theorem exists_push {a : ST3.Loop} (ha : a.IsSimple) {A B : Set Sph}
    (h : TwoSides a.trace A B) :
    ∃ P : ℝ × Sph → Sph, Continuous P ∧ (∀ x, P (0, x) = x) ∧
      (∀ u < 0, ∀ x ∈ closure A, P (u, x) ∉ a.trace) ∧
      ∀ u > 0, ∀ x ∈ closure B, P (u, x) ∉ a.trace := by
  obtain ⟨x₀, hx₀⟩ := h.connA.nonempty
  obtain ⟨Φ, hΦ⟩ := exists_flatten ha (x := x₀) (disjoint_left.1 h.disjA hx₀)
  have hback : ∀ y, Φ.symm y ∈ a.trace → y ∈ pt '' sphere 0 1 := fun y hy => by
    rw [← hΦ]; exact ⟨_, hy, Φ.apply_symm_apply y⟩
  have h0 := twoSides_plane isJordan_circle
  rw [IGBlueprint.Lib.N30_1Disk.jordanIn_sphere] at h0
  have h1 := h.image Φ
  rw [hΦ] at h1
  have cA : ∀ x ∈ closure (pt '' ball (0 : ℂ) 1), ∃ z, x = pt z ∧ ‖z‖ ≤ 1 := by
    intro x hx
    rw [h0.closureA] at hx
    rcases hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact ⟨z, rfl, (mem_ball_zero_iff.1 hz).le⟩
    · exact ⟨z, rfl, (mem_sphere_zero_iff_norm.1 hz).le⟩
  have cB : ∀ x ∈ closure (insert pole (pt '' InteractingSLE.WangWu.jordanOut (sphere (0 : ℂ) 1))),
      ∀ z, x = pt z → 1 ≤ ‖z‖ := by
    intro x hx z hz
    rw [h0.symm.closureA] at hx
    by_contra hcon
    have hzA : pt z ∈ pt '' ball (0 : ℂ) 1 := ⟨z, by simpa using hcon, rfl⟩
    rcases hx with hx | hx
    · exact disjoint_left.1 h0.disj hzA (hz ▸ hx)
    · exact disjoint_left.1 h0.disjA hzA (hz ▸ hx)
  have hcl : ∀ {S : Set Sph} {x}, x ∈ closure S → Φ x ∈ closure (Φ '' S) := fun {S x} hx => by
    rw [← Φ.image_closure]; exact mem_image_of_mem _ hx
  rcases twoSides_unique h1 h0 with ⟨eA, eB⟩ | ⟨eA, eB⟩
  · refine ⟨fun p => Φ.symm (pushS (p.1, Φ p.2)), Φ.symm.continuous.comp
      (pushS_continuous.comp (continuous_fst.prodMk (Φ.continuous.comp continuous_snd))),
      fun x => by simp [pushS_zero], fun u hu x hx hc => ?_, fun u hu x hx hc => ?_⟩
    · obtain ⟨z, hz, hz1⟩ := cA _ (eA ▸ hcl hx)
      simp only [hz] at hc
      exact pushS_in hu hz1 (hback _ hc)
    · exact pushS_out hu (cB _ (eB ▸ hcl hx)) (hback _ hc)
  · refine ⟨fun p => Φ.symm (pushS (-p.1, Φ p.2)), Φ.symm.continuous.comp
      (pushS_continuous.comp (continuous_fst.neg.prodMk (Φ.continuous.comp continuous_snd))),
      fun x => by simp [pushS_zero], fun u hu x hx hc => ?_, fun u hu x hx hc => ?_⟩
    · exact pushS_out (neg_pos.2 hu) (cB _ (eA ▸ hcl hx)) (hback _ hc)
    · obtain ⟨z, hz, hz1⟩ := cA _ (eB ▸ hcl hx)
      simp only [hz] at hc
      exact pushS_in (neg_neg_iff_pos.2 hu) hz1 (hback _ hc)

/-- **Transfer of the winding number along a piece `C` of a Jordan curve.** The path may
touch the curve, but at every time it stays on one side, named by the sign of `σ`; `σ`
vanishes only at times at which the path is not on `C`. -/
theorem push_transfer {a : ST3.Loop} (ha : a.IsSimple) {A B : Set Sph}
    (h : TwoSides a.trace A B) {g : ℝ → ℂ} (hg : Continuous g) (h01 : g 0 = g 1)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hσ01 : σ 0 = σ 1) {C : Set Sph} (hCT : C ⊆ a.trace)
    (hC : IsPreconnected C)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, σ t < 0 → pt (g t) ∈ closure A)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t → pt (g t) ∈ closure B)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, σ t = 0 → pt (g t) ∉ C)
    {z : ℂ} (hz : pt z ∈ C) {n : ℤ} (hn : n ≠ 0) (hT : Turns g z n)
    {y : Sph} (hy : y ∈ C) (hyg : ∀ t ∈ Icc (0 : ℝ) 1, pt (g t) ≠ y) :
    ∃ w, y = pt w ∧ Turns g w n := by
  obtain ⟨P, hP, hP0, hPA, hPB⟩ := exists_push ha h
  have hK : IsCompact (g '' Icc 0 1) := isCompact_Icc.image hg
  have hdist : ∀ w : ℂ, (∀ t ∈ Icc (0 : ℝ) 1, g t ≠ w) →
      ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, 2 * δ ≤ ‖g t - w‖ := by
    intro w hw
    have hwK : w ∉ g '' Icc 0 1 := by rintro ⟨t, ht, e⟩; exact hw t ht e
    obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl w hwK
    refine ⟨δ / 2, by positivity, fun t ht => ?_⟩
    by_contra hcon
    exact hd (show g t ∈ ball w δ by
      rw [mem_ball, dist_eq_norm]; linarith [not_le.1 hcon]) ⟨t, ht, rfl⟩
  obtain ⟨δ₁, hδ₁, hd₁⟩ := hdist z fun t ht => hT.off ht
  have hδ₂ : ∃ δ₂ > 0, ∀ w, y = pt w → ∀ t ∈ Icc (0 : ℝ) 1, 2 * δ₂ ≤ ‖g t - w‖ := by
    rcases y with _ | w
    · exact ⟨1, one_pos, fun w hw => absurd hw.symm (OnePoint.coe_ne_infty w)⟩
    · obtain ⟨δ, hδ, hd⟩ := hdist w fun t ht e => hyg t ht (congrArg pt e)
      refine ⟨δ, hδ, fun w' hw' => ?_⟩
      obtain rfl : w = w' := OnePoint.coe_injective hw'
      exact hd
  obtain ⟨δ₂, hδ₂, hd₂⟩ := hδ₂
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let F : ℝ × ℝ → Sph := fun p => P (p.1 * σ p.2, pt (g p.2))
  have hF : Continuous F := hP.comp ((continuous_fst.mul (hσ.comp continuous_snd)).prodMk
    (OnePoint.continuous_coe.comp (hg.comp continuous_snd)))
  have hF0 : ∀ t, F (0, t) = pt (g t) := fun t => by simp [F, hP0]
  have hev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ p in 𝓝 ((0 : ℝ), t),
      F p ≠ pole ∧ ‖value (F p) - g p.2‖ < δ := by
    intro t _
    have hne : F (0, t) ≠ pole := by rw [hF0]; exact OnePoint.coe_ne_infty _
    have hv : ContinuousAt (fun p => ‖value (F p) - g p.2‖) ((0 : ℝ), t) :=
      (((IGBlueprint.Lib.WindSwap.continuousAt_value hne).comp hF.continuousAt).sub
        (hg.comp continuous_snd).continuousAt).norm
    refine (hF.continuousAt.eventually_ne hne).and (hv.eventually_lt continuousAt_const ?_)
    simp only [hF0]
    show ‖g t - g t‖ < δ
    simpa using hδ
  have hall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      F (s, t) ≠ pole ∧ ‖value (F (s, t)) - g t‖ < δ :=
    isCompact_Icc.eventually_forall_of_forall_eventually hev
  obtain ⟨s, hs, hs0⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s)).exists
  let g' : ℝ → ℂ := fun t => value (F (s, t))
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, pt (g' t) = F (s, t) := fun t ht => by
    have := (hs t ht).1
    rcases he : F (s, t) with _ | w
    · exact absurd he this
    · show pt (value (F (s, t))) = some w
      rw [he]; rfl
  have hFs : Continuous fun t => F (s, t) := hF.comp (continuous_const.prodMk continuous_id)
  have hg' : ContinuousOn g' (Icc 0 1) := fun t ht =>
    (ContinuousAt.comp (f := fun t => F (s, t))
      (IGBlueprint.Lib.WindSwap.continuousAt_value (hs t ht).1)
      hFs.continuousAt).continuousWithinAt
  have h01' : g' 0 = g' 1 := by simp only [g', F, h01, hσ01]
  have hT' : Turns g' z n := hT.close hg.continuousOn hg' h01 h01' fun t ht => by
    rw [sub_sub_sub_cancel_right]
    have h1 := hd₁ t ht
    have h2 : δ ≤ δ₁ := min_le_left _ _
    exact (hs t ht).2.trans_le (by linarith)
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, pt (g' t) ∉ C := by
    intro t ht hc
    rw [hpt t ht] at hc
    rcases lt_trichotomy (σ t) 0 with h1 | h1 | h1
    · exact hPA _ (mul_neg_of_pos_of_neg hs0 h1) _ (hA t ht h1) (hCT hc)
    · refine h0 t ht h1 ?_
      simpa [F, h1, hP0] using hc
    · exact hPB _ (mul_pos hs0 h1) _ (hB t ht h1) (hCT hc)
  obtain ⟨w, hw, hTw⟩ := hT'.spread hn hg' h01' hC hoff hz y hy
  refine ⟨w, hw, hTw.close hg' hg.continuousOn h01' h01 fun t ht => ?_⟩
  rw [sub_sub_sub_cancel_right, norm_sub_rev]
  have h1 := hd₂ w hw t ht
  have h2 : δ ≤ δ₂ := min_le_right _ _
  have h3 := (hs t ht).2
  have h4 : ‖g t - w‖ ≤ ‖g' t - w‖ + ‖g' t - g t‖ := by
    have := norm_sub_le (g' t - w) (g' t - g t)
    rwa [sub_sub_sub_cancel_left] at this
  change ‖g' t - g t‖ < δ at h3
  linarith

end CriticalFK.P220
