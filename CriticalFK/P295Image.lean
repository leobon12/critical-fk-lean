import CriticalFK.S45Statements
import InteractingSLE.WangWu.NonBoundaryCover
import IGBlueprint.Lib.N78_RingMap
import IGBlueprint.Lib.N4_1CorrA

/-! # P295: conformal images of good sets (`GoodImage`) -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology InteractingSLE.Dimension
open IGBlueprint.Lib.N78_RingMap (isOpen_image differentiableOn_invFunOn)

namespace CriticalFK.P295
open S45

/-- A holomorphic function is Lipschitz near a compact set, with one constant and one radius. -/
lemma exists_lip {Ω K : Set ℂ} {f : ℂ → ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∃ L > (0 : ℝ), ∃ r > (0 : ℝ), ∀ z ∈ K, closedBall z r ⊆ Ω ∧
      ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, dist (f x) (f y) ≤ L * dist x y := by
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨L, hL⟩ := hK.cthickening.exists_bound_of_continuousOn ((hf.deriv hΩ).continuousOn.mono hrΩ)
  refine ⟨max L 1, by positivity, r, hr, fun z hz => ?_⟩
  have hs := closedBall_subset_cthickening hz r
  refine ⟨hs.trans hrΩ, fun x hx y hy => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hf.differentiableAt (hΩ.mem_nhds (hrΩ (hs hw))))
    (fun w hw => (hL w (hs hw)).trans (le_max_left _ _)) hy hx

/-- Comparison of powers at small scales. -/
lemma ev_pow {a b A B C : ℝ} (hab : a < b) (hB : 0 < B) (hC : 0 < C) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, A * (B * ε) ^ b ≤ (C * ε) ^ a := by
  have h1 : Tendsto (fun ε : ℝ => A * B ^ b * ε ^ (b - a)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (b - a) (Or.inr (sub_pos.2 hab).le)).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Real.zero_rpow (sub_pos.2 hab).ne'] at h
    simpa using h.const_mul (A * B ^ b)
  have hCa : 0 < C ^ a := Real.rpow_pos_of_pos hC a
  filter_upwards [h1.eventually (gt_mem_nhds hCa), self_mem_nhdsWithin] with ε h hε
  have hε : 0 < ε := hε
  rw [Real.mul_rpow hB.le hε.le, Real.mul_rpow hC.le hε.le]
  have h2 : ε ^ b = ε ^ (b - a) * ε ^ a := by rw [← Real.rpow_add hε]; congr 1; ring
  calc A * (B ^ b * ε ^ b) = A * B ^ b * ε ^ (b - a) * ε ^ a := by rw [h2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.le (by positivity)

lemma ev_small {B b r : ℝ} (hb : 0 < b) (hr : 0 < r) : ∀ᶠ ε : ℝ in 𝓝[>] 0, (B * ε) ^ b < r := by
  have h : ContinuousAt (fun ε : ℝ => (B * ε) ^ b) 0 :=
    (continuousAt_const.mul continuousAt_id).rpow_const (Or.inr hb.le)
  have h' := h.tendsto
  simp only [mul_zero, Real.zero_rpow hb.ne'] at h'
  exact (h'.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hr)

lemma ev_lin {B r : ℝ} (hr : 0 < r) : ∀ᶠ ε : ℝ in 𝓝[>] 0, B * ε < r := by
  simpa using ev_small (B := B) one_pos hr

lemma exists_of_ev {P : ℝ → Prop} (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, P ε) : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, P ε := by
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨u, hu, fun ε hε => hs hε⟩

/-- The image of an excursion lies in an excursion of the image. -/
lemma image_piece {Ω c : Set ℂ} {f : ℂ → ℂ} (hf : ContinuousOn f Ω) {z w : ℂ} {ρ R : ℝ} (hb : ball z ρ ⊆ Ω)
    (hm : MapsTo f (ball z ρ) (ball w R)) {p : ℂ} (hp : p ∈ c ∩ ball z ρ) :
    f '' piece c z ρ p ⊆ piece (f '' (c ∩ Ω)) w R (f p) := by
  have hs : piece c z ρ p ⊆ c ∩ ball z ρ := connectedComponentIn_subset _ _
  refine (isPreconnected_connectedComponentIn.image f
    (hf.mono (hs.trans (inter_subset_right.trans hb)))).subset_connectedComponentIn
    (mem_image_of_mem f (mem_connectedComponentIn hp)) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨mem_image_of_mem f ⟨(hs hx).1, hb (hs hx).2⟩, hm (hs hx).2⟩

section
variable {Ω c : Set ℂ} {f g : ℂ → ℂ}

lemma arcs_image (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hi : InjOn f Ω) (h : Arcs Ω c) :
    Arcs (f '' Ω) (f '' (c ∩ Ω)) := by
  refine ⟨?_, ?_⟩
  · have : f '' Ω \ f '' (c ∩ Ω) = f '' (Ω \ c) := by
      rw [← hi.image_sdiff_subset inter_subset_right, sdiff_inter_self_eq_sdiff]
    rw [this]
    exact isOpen_image hΩ hf hi h.closed sdiff_subset
  · rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    obtain ⟨U, hUΩ, hU, hxU, g, hg, hgr⟩ := h.arc x hx
    have hgΩ : ∀ t, g t ∈ Ω := fun t => hUΩ (hgr ▸ mem_range_self t : g t ∈ c ∩ U).2
    refine ⟨f '' U, image_mono hUΩ, isOpen_image hΩ hf hi hU hUΩ, mem_image_of_mem f hxU, f ∘ g, ?_, ?_⟩
    · have h1 : IsEmbedding (Ω.domRestrict f) := by
        refine (IsOpenEmbedding.of_continuous_injective_isOpenMap hf.continuousOn.domRestrict
          (injOn_iff_injective.1 hi) fun s hs => ?_).isEmbedding
        have : Ω.domRestrict f '' s = f '' (Subtype.val '' s) := by rw [image_image]; rfl
        rw [this]
        exact isOpen_image hΩ hf hi (hΩ.isOpenMap_subtype_val s hs) (by rintro _ ⟨y, -, rfl⟩; exact y.2)
      exact h1.comp (hg.codRestrict Ω hgΩ)
    · rw [range_comp, hgr, ← hi.image_inter inter_subset_right hUΩ]
      congr 1
      ext y
      have := @hUΩ y
      simp only [mem_inter_iff]
      tauto

variable (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hi : InjOn f Ω) (hg : DifferentiableOn ℂ g (f '' Ω))
  (hgf : ∀ x ∈ Ω, g (f x) = x)
include hΩ hf hi hg hgf

omit hΩ hf hi in
lemma pull_compact {K' : Set ℂ} (hK' : K' ⊆ f '' Ω) (hKc : IsCompact K') :
    IsCompact (g '' K') ∧ g '' K' ⊆ Ω ∧ f '' (g '' K') = K' := by
  refine ⟨hKc.image_of_continuousOn (hg.continuousOn.mono hK'), ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hK' hw
    rwa [hgf x hx]
  · rw [image_image]
    refine (image_congr fun w hw => ?_).trans (image_id K')
    obtain ⟨x, hx, rfl⟩ := hK' hw
    rw [hgf x hx, id]

lemma h1_image (h : H1on Ω c) : H1on (f '' Ω) (f '' (c ∩ Ω)) := by
  have hfΩ : IsOpen (f '' Ω) := isOpen_image hΩ hf hi hΩ Subset.rfl
  intro K' hK' hKc β hβ
  obtain ⟨hKc', hKΩ, hfK⟩ := pull_compact hg hgf hK' hKc
  obtain ⟨L, hL, r, hr, hlip⟩ := exists_lip hΩ hf hKc' hKΩ
  obtain ⟨L', hL', r', hr', hlip'⟩ := exists_lip hfΩ hg hKc hK'
  set β₁ := (β + 1) / 2 with hβ₁
  have hb1 : β < β₁ := by rw [hβ₁]; linarith [hβ.2]
  have hb2 : β₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hβ.1], by rw [hβ₁]; linarith [hβ.2]⟩
  obtain ⟨M, ε₀, hε₀, hM⟩ := h _ hKΩ hKc' β₁ hb2
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ L' * ε < ε₀ ∧ L' * ε < 1 ∧ 1 * ε < r' ∧ (L' * ε) ^ β₁ < r ∧
      L * (L' * ε) ^ β₁ ≤ (1 * ε) ^ β := by
    filter_upwards [self_mem_nhdsWithin, ev_lin hε₀, ev_lin one_pos, ev_lin hr', ev_small hb2.1 hr,
      ev_pow hb1 hL' one_pos] with ε h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨ε₁, hε₁, hP⟩ := exists_of_ev hev
  refine ⟨M, ε₁, hε₁, fun ε hε w hw => ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hP ε hε
  rw [one_mul] at h3 h5
  set s := L' * ε with hs
  set ρ := s ^ β₁ with hρ
  have hs0 : 0 < s := by positivity
  have hsρ : s < ρ := by simpa using Real.rpow_lt_rpow_of_exponent_gt hs0 h2 hb2.2
  have hz : g w ∈ g '' K' := mem_image_of_mem g hw
  have hfz : f (g w) = w := by obtain ⟨x, hx, rfl⟩ := hK' hw; rw [hgf x hx]
  have hbΩ : ball (g w) ρ ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall h4.le)).trans (hlip _ hz).1
  have hmaps : MapsTo f (ball (g w) ρ) (ball w (ε ^ β)) := fun x hx => by
    have h6 := (hlip _ hz).2 x (closedBall_subset_closedBall h4.le (ball_subset_closedBall hx)) (g w)
      (mem_closedBall_self hr.le)
    rw [hfz] at h6
    exact (h6.trans_lt (mul_lt_mul_of_pos_left hx hL)).trans_le h5
  classical
  refine le_trans ?_ (hM s ⟨hs0, h1⟩ (g w) hz)
  refine le_trans (encard_le_encard (t := (fun e : Set ℂ => if h : e.Nonempty then
    piece (f '' (c ∩ Ω)) w (ε ^ β) (f h.some) else ∅) '' strands c (g w) s ρ) ?_) (encard_image_le _ _)
  rintro _ ⟨_, ⟨⟨p, hp, rfl⟩, hpw⟩, rfl⟩
  have hps : dist p (g w) ≤ s := by
    have h6 := (hlip' w hw).2 (f p) (closedBall_subset_closedBall h3.le hpw) w (mem_closedBall_self hr'.le)
    rw [hgf p hp.2] at h6
    exact h6.trans (mul_le_mul_of_nonneg_left hpw hL'.le)
  have hpb : p ∈ c ∩ ball (g w) ρ := ⟨hp.1, hps.trans_lt hsρ⟩
  have hne : (piece c (g w) ρ p).Nonempty := ⟨p, mem_connectedComponentIn hpb⟩
  refine ⟨piece c (g w) ρ p, ⟨p, ⟨hp.1, hps⟩, rfl⟩, ?_⟩
  simp only [hne, ↓reduceDIte]
  exact (connectedComponentIn_eq (image_piece hf.continuousOn hbΩ hmaps hpb
    (mem_image_of_mem f hne.some_mem))).symm

omit hi in
lemma dim_image (hc : IsOpen (Ω \ c)) (h : BoxDim Ω c) : BoxDim (f '' Ω) (f '' (c ∩ Ω)) := by
  intro K' hK' hKc
  obtain ⟨hKc', hKΩ, hfK⟩ := pull_compact hg hgf hK' hKc
  obtain ⟨d, hd, C, hC⟩ := h _ hKΩ hKc'
  have he : c ∩ g '' K' = g '' K' \ (Ω \ c) := by
    ext x
    have := @hKΩ x
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  have hcomp : IsCompact (c ∩ g '' K') := he ▸ hKc'.diff hc
  obtain ⟨N, hN⟩ := InteractingSLE.WangWu.exists_dyadicCount_image_le hΩ hf hcomp (inter_subset_right.trans hKΩ)
  have hKe : f '' (c ∩ Ω) ∩ K' = f '' (c ∩ g '' K') := by
    ext w
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hw⟩
      exact ⟨x, ⟨hx.1, f x, hw, hgf x hx.2⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, ⟨hx.1, hKΩ hx.2⟩, rfl⟩, hfK ▸ mem_image_of_mem f hx.2⟩
  refine ⟨d, hd, N * C, ?_⟩
  filter_upwards [hC, hN] with n h1 h2
  rw [hKe]
  calc (dyadicCount n (f '' (c ∩ g '' K')) : ℝ) ≤ N * dyadicCount n (c ∩ g '' K') := by exact_mod_cast h2
    _ ≤ N * (C * ((2 : ℝ) ^ n) ^ d) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
    _ = _ := by ring

end

/-- `S45.GoodImage`. -/
theorem GoodImage_of : S45.GoodImage := by
  intro Ω c f hΩ hf hi h
  have hg := differentiableOn_invFunOn hΩ hf hi
  have hgf : ∀ x ∈ Ω, Function.invFunOn f Ω (f x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  refine ⟨arcs_image hΩ hf hi h.arcs, h1_image hΩ hf hi hg hgf h.h1, ?_,
    dim_image hΩ hf hg hgf h.arcs.closed h.dim⟩
  refine measure_mono_null inter_subset_left ?_
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((hf.mono inter_subset_right).restrictScalars ℝ) h.area

end CriticalFK.P295
