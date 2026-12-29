import CriticalFK.P225LocConn
import IGBlueprint.Lib.N11_4Modulus
import IGBlueprint.Lib.N77_3FinFac

/-! Local connectedness at the tip of a slit both of whose flanks are read by
the chart. -/
noncomputable section
open Set Topology Filter IGBlueprint
namespace CriticalFK.P225
open Lib

theorem isClosed_run_image (p : Curve) (a b : ℝ) : IsClosed (p.run '' Icc a b) :=
  (isCompact_Icc.image (N17_2Window.continuous_run p)).isClosed

/-- A simple arc does not separate the sphere. -/
theorem arc_compl_preconnected {p : Curve} (hp : p.Simple) {u σ : ℝ} (hu : 0 ≤ u)
    (huσ : u < σ) (hσ : σ ≤ 1) {x : Sph} (hx : x ∉ p.run '' Icc u σ) :
    IsPreconnected (p.run '' Icc u σ)ᶜ := by
  obtain ⟨h, hh⟩ := SectorSeparation.exists_homeo_pole x
  let g : ℝ → ℝ := fun s => u + (σ - u) * s
  have hd : 0 < σ - u := sub_pos.2 huσ
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc u σ := fun s hs =>
    ⟨by simp only [g]; nlinarith [hs.1], by simp only [g]; nlinarith [hs.2]⟩
  have hne : ∀ t ∈ Icc u σ, h (p.run t) ≠ pole := fun t ht e =>
    hx ⟨t, ht, h.injective (e.trans hh.symm)⟩
  let w : ℝ → ℂ := fun s => value (h (p.run (g s)))
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, pt (w s) = h (p.run (g s)) := by
    intro s hs
    have := hne _ (hg s hs)
    simp only [w]
    revert this
    generalize h (p.run (g s)) = y
    intro hy
    induction y using OnePoint.rec with
    | infty => exact absurd rfl hy
    | coe z => rfl
  have hc : Continuous fun s => h (p.run (g s)) :=
    h.continuous.comp ((N17_2Window.continuous_run p).comp (by fun_prop))
  have hwc : ContinuousOn w (Icc 0 1) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
    exact hc.continuousOn.congr fun s hs => hw s hs
  have hwi : InjOn w (Icc 0 1) := by
    intro s hs t ht e
    have e1 : p.run (g s) = p.run (g t) := h.injective (by rw [← hw s hs, ← hw t ht, e])
    have e2 := hp ⟨hu.trans (hg s hs).1, (hg s hs).2.trans hσ⟩
      ⟨hu.trans (hg t ht).1, (hg t ht).2.trans hσ⟩ e1
    simp only [g] at e2
    exact mul_left_cancel₀ hd.ne' (add_left_cancel e2)
  have himg : pt '' (w '' Icc 0 1) = h '' (p.run '' Icc u σ) := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨_, ⟨g s, hg s hs, rfl⟩, (hw s hs).symm⟩
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hs : (t - u) / (σ - u) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
      refine ⟨_, ⟨_, hs, rfl⟩, (hw _ hs).trans ?_⟩
      have : g ((t - u) / (σ - u)) = t := by simp only [g]; field_simp; ring
      rw [this]
  have hcon := (N30_1ArcSphereChart.isConnected_sphere_compl_arc hwc hwi).isPreconnected
  have e : (p.run '' Icc u σ)ᶜ = h.symm '' (pt '' (w '' Icc 0 1))ᶜ := by
    rw [himg, ← image_compl_eq h.bijective, ← image_comp, h.symm_comp_self, image_id]
  rw [e]
  exact hcon.image _ h.symm.continuous.continuousOn

/-- The complement of a simple arc is locally connected at the end of the arc. -/
theorem arc_locConn {p : Curve} (hp : p.Simple) {u σ : ℝ} (hu : 0 ≤ u)
    (huσ : u < σ) (hσ : σ ≤ 1) {x : Sph} (hx : x ∉ p.run '' Icc u σ) {z : ℂ}
    (hz : p.run σ = pt z) : LocConn (p.run '' Icc u σ)ᶜ (pt z) := by
  refine compl_locConn (isClosed_run_image p u σ)
    (arc_compl_preconnected hp hu huσ hσ hx) fun O hO hzO => ?_
  have hc := N17_2Window.continuous_run p
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 (hO.preimage hc) σ
    (show p.run σ ∈ O from hz ▸ hzO)
  let v := max u (σ - δ / 2)
  have hv : v < σ := max_lt huσ (by linarith)
  have hvO : ∀ t ∈ Icc v σ, p.run t ∈ O := fun t ht => hδO (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(le_max_right u (σ - δ/2)).trans ht.1, ht.2])
  refine ⟨Oᶜ ∪ p.run '' Icc u v, hO.isClosed_compl.union (isClosed_run_image p u v), ?_,
    subset_union_left, ?_⟩
  · rintro (h | ⟨t, ht, e⟩)
    · exact h hzO
    · have := hp ⟨hu.trans ht.1, ht.2.trans (hv.le.trans hσ)⟩
        ⟨hu.trans huσ.le, hσ⟩ (e.trans hz.symm)
      linarith [ht.2]
  · have : p.run '' Icc u σ ∩ (Oᶜ ∪ p.run '' Icc u v) = p.run '' Icc u v := by
      apply Subset.antisymm
      · rintro _ ⟨⟨t, ht, rfl⟩, h | h⟩
        · refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
          by_contra hn
          exact h (hvO t ⟨(not_le.1 hn).le, ht.2⟩)
        · exact h
      · exact subset_inter (image_mono (Icc_subset_Icc le_rfl hv.le)) subset_union_right
    rw [this]
    exact isPreconnected_Icc.image _ hc.continuousOn

/-- If the chart reads `A` on both flanks at zero, its image contains a whole
neighborhood of the tip off `A`. -/
theorem tip_locConn {f : SphereMap} {Ω : Region} (hf : Extended f half Ω) (hpole : pole ∉ Ω)
    {A : Set Sph} (hA : IsClosed A) (hAΩ : Disjoint A Ω) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hfl : ∀ t ∈ Icc (-l) 0, f (realPt t) ∈ A) (hfr : ∀ t ∈ Icc 0 r, f (realPt t) ∈ A)
    (hq : LocConn Aᶜ (f (pt 0))) : LocConn Ω (f (pt 0)) := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Ioo (-l) 0, f (realPt a) ≠ f (pt 0) := by
    by_contra h; push Not at h
    exact N77_3Fin.Sup.ext_const hf (neg_lt_zero.2 hl) _ h
  obtain ⟨b, hb, hfb⟩ : ∃ b ∈ Ioo 0 r, f (realPt b) ≠ f (pt 0) := by
    by_contra h; push Not at h
    exact N77_3Fin.Sup.ext_const hf hr _ h
  let c : ℂ := (((a + b) / 2 : ℝ) : ℂ)
  let ρ : ℝ := (b - a) / 2
  have hρ : 0 < ρ := by simp only [ρ]; linarith [ha.2, hb.1]
  have hHcl : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => by
    have h1 : z ∈ closure H := by
      have : H = {w : ℂ | 0 < w.im} := rfl
      rw [this, Complex.closure_setOfPred_lt_im]; exact hz
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, h1, rfl⟩
  have hreal : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z hz =>
    Complex.ext rfl (by simp [hz])
  have hq0 : f (pt 0) ∉ Ω := by
    refine disjoint_left.1 hAΩ (?_ : f (pt 0) ∈ A)
    have := hfl 0 ⟨by linarith, le_rfl⟩
    simpa [realPt] using this
  let W0 : Set ℂ := Metric.ball c ρ ∩ {z | 0 < z.im}
  let Kc : Set ℂ := Metric.sphere c ρ ∩ {z | 0 ≤ z.im}
  let W : Set Sph := f '' (pt '' W0)
  have hW0 : pt '' W0 ⊆ half := image_mono fun z hz => hz.2
  have hWΩ : W ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩; exact hf.1.2.2.1.mapsTo (hW0 hx)
  have hWo : IsOpen W := IGBlueprint.Lib.N11_4F.Room.chart_open_sph hf.1 hpole
    (OnePoint.isOpenEmbedding_coe.isOpenMap _
      (Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))) hW0
  have himc : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hcomp : ∀ S : Set ℂ, IsCompact S → S ⊆ {z | 0 ≤ z.im} → IsClosed (f '' (pt '' S)) :=
    fun S hS hS' => ((hS.image OnePoint.continuous_coe).image_of_continuousOn
      (hf.2.mono (by rintro _ ⟨z, hz, rfl⟩; exact hHcl z (hS' hz)))).isClosed
  have hKc : IsClosed (f '' (pt '' Kc)) :=
    hcomp _ ((isCompact_sphere c ρ).inter_right himc) inter_subset_right
  have habs : ∀ z : ℂ, z.im = 0 → dist z c = |z.re - (a + b) / 2| := by
    intro z hz
    rw [hreal z hz, Complex.dist_eq]
    simp only [c]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  have hqK : f (pt 0) ∉ f '' (pt '' Kc) := by
    rintro ⟨_, ⟨z, ⟨hz, hz'⟩, rfl⟩, e⟩
    rcases (show (0 : ℝ) ≤ z.im from hz').eq_or_lt with h | h
    · have h1 : |z.re - (a + b) / 2| = (b - a) / 2 := (habs z h.symm).symm.trans hz
      have h2 := hreal z h.symm
      rcases (abs_eq hρ.le).1 h1 with h3 | h3
      · have : z.re = b := by simp only [ρ] at h3; linarith
        rw [h2, this] at e; exact hfb e
      · have : z.re = a := by simp only [ρ] at h3; linarith
        rw [h2, this] at e; exact hfa e
    · exact hq0 (e ▸ hf.1.2.2.1.mapsTo ⟨z, h, rfl⟩)
  have hWcl : closure W ⊆ W ∪ (f '' (pt '' Kc) ∪ A) := by
    have h1 : closure W ⊆ f '' (pt '' (Metric.closedBall c ρ ∩ {z | 0 ≤ z.im})) :=
      closure_minimal (image_mono (image_mono fun z hz =>
        ⟨Metric.ball_subset_closedBall hz.1, (show (0 : ℝ) < z.im from hz.2).le⟩))
        (hcomp _ ((isCompact_closedBall c ρ).inter_right himc) inter_subset_right)
    refine h1.trans ?_
    rintro _ ⟨_, ⟨z, ⟨hz, hz'⟩, rfl⟩, rfl⟩
    rcases (show (0 : ℝ) ≤ z.im from hz').eq_or_lt with h | h
    · refine Or.inr (Or.inr ?_)
      have h1 : |z.re - (a + b) / 2| ≤ (b - a) / 2 := (habs z h.symm).symm.trans_le hz
      rw [abs_le] at h1
      rw [hreal z h.symm]
      rcases le_total z.re 0 with h2 | h2
      · exact hfl _ ⟨by linarith [ha.1], h2⟩
      · exact hfr _ ⟨h2, by linarith [hb.2]⟩
    · rcases (Metric.mem_closedBall.1 hz).eq_or_lt with h2 | h2
      · exact Or.inr (Or.inl ⟨_, ⟨z, ⟨h2, hz'⟩, rfl⟩, rfl⟩)
      · exact Or.inl ⟨_, ⟨z, ⟨h2, h⟩, rfl⟩, rfl⟩
  have hqW : f (pt 0) ∈ closure W := by
    have h0 : (0 : ℂ) ∈ closure W0 := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 2) (min (-a) b / 2)
      have hm : 0 < min (-a) b := lt_min (by linarith [ha.2]) hb.1
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have h1 : δ ≤ -a / 2 := (min_le_right _ _).trans (by linarith [min_le_left (-a) b])
      have h2 : δ ≤ b / 2 := (min_le_right _ _).trans (by linarith [min_le_right (-a) b])
      refine ⟨(δ : ℂ) * Complex.I, ⟨?_, by simpa using hδ⟩, ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) hρ.le,
          Complex.sq_norm, Complex.normSq_apply]
        simp only [c, ρ, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.mul_im]
        nlinarith [ha.2, hb.1, mul_pos (neg_pos.2 ha.2) hb.1, mul_le_mul h1 h2 hδ.le
          (by linarith [ha.2] : (0:ℝ) ≤ -a / 2)]
      · rw [Complex.dist_eq, zero_sub, norm_neg, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        exact (min_le_left _ _).trans_lt (by linarith)
    have h1 : pt 0 ∈ closure (pt '' W0) :=
      image_closure_subset_closure_image OnePoint.continuous_coe ⟨0, h0, rfl⟩
    exact ((hf.2 _ (closure_mono hW0 h1)).mono (hW0.trans subset_closure)).mem_closure_image h1
  -- a connected part of the complement near the tip lies in the image
  have key : ∀ S ∈ 𝓝[Aᶜ] (f (pt 0)), ∃ C ∈ 𝓝[Aᶜ] (f (pt 0)), C ⊆ S ∧ C ⊆ W ∧ IsPreconnected C := by
    intro S hS
    obtain ⟨C, h1, h2, h3⟩ := hq _ (inter_mem hS (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hKc.isOpen_compl.mem_nhds hqK))))
    obtain ⟨N, hN, hqN, hNC⟩ := mem_nhdsWithin.1 h1
    obtain ⟨y, hyN, hyW⟩ := mem_closure_iff.1 hqW N hN hqN
    refine ⟨C, h1, h2.trans inter_subset_left, ?_, h3⟩
    refine h3.subset_of_closure_inter_subset hWo
      ⟨y, hNC ⟨hyN, fun h => disjoint_left.1 hAΩ h (hWΩ hyW)⟩, hyW⟩ ?_
    rintro x ⟨hx, hxC⟩
    rcases hWcl hx with h | h | h
    · exact h
    · exact absurd h (h2 hxC).2.2
    · exact absurd h (h2 hxC).2.1
  have he : 𝓝[Ω] (f (pt 0)) = 𝓝[Aᶜ] (f (pt 0)) := by
    apply le_antisymm
    · exact nhdsWithin_mono _ fun x hx h => disjoint_left.1 hAΩ h hx
    · obtain ⟨C, h1, -, h2, -⟩ := key univ univ_mem
      exact nhdsWithin_le_iff.2 (mem_of_superset h1 (h2.trans hWΩ))
  intro S hS
  rw [he] at hS ⊢
  obtain ⟨C, h1, h2, -, h3⟩ := key S hS
  exact ⟨C, h1, h2, h3⟩

end CriticalFK.P225
