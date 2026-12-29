import CriticalFK.P1441Fibre
import CriticalFK.P541Plan

/-! P1441: `P541.Gap2`: limits of the charts on the plane (pp. 148--149). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1441

/-- If the inverse maps converge uniformly to h and the fibre of h over x is the point y, then the maps converge to y,
jointly in the index and the point; the same holds for every section of h. -/
theorem tendsto_joint {X : Type*} [MetricSpace X] [CompactSpace X] {F : ℕ → X ≃ₜ X} {h : C(X, X)}
    (hh : TendstoUniformly (fun n => (F n).symm) h atTop) {x y : X} (hy : ∀ y', h y' = x → y' = y) :
    Tendsto (fun q : ℕ × X => F q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 y) ∧
      ∀ W ∈ 𝓝 y, ∀ᶠ x' in 𝓝 x, ∀ y', h y' = x' → y' ∈ W := by
  have key : ∀ W ∈ 𝓝 y, ∃ ε > 0, ∀ y', dist (h y') x < ε → y' ∈ W := by
    intro W hW
    have hC : IsClosed (h '' (interior W)ᶜ) :=
      ((isOpen_interior.isClosed_compl.isCompact).image h.continuous).isClosed
    have hx : x ∉ h '' (interior W)ᶜ := by
      rintro ⟨y', h1, h2⟩
      exact h1 (hy y' h2 ▸ mem_interior_iff_mem_nhds.2 hW)
    obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 hC.isOpen_compl x hx
    refine ⟨ε, hε, fun y' h4 => ?_⟩
    by_contra h5
    exact h3 (Metric.mem_ball.2 h4) ⟨y', fun h6 => h5 (interior_subset h6), rfl⟩
  constructor
  · intro W hW
    obtain ⟨ε, hε, h1⟩ := key W hW
    have h2 := (Metric.tendstoUniformly_iff.1 hh (ε / 2) (by positivity)).prod_mk
      (Metric.ball_mem_nhds x (by positivity : 0 < ε / 2))
    change ∀ᶠ q : ℕ × X in atTop ×ˢ 𝓝 x, F q.1 q.2 ∈ W
    filter_upwards [h2] with q hq
    refine h1 _ ?_
    have h3 := hq.1 (F q.1 q.2)
    rw [Homeomorph.symm_apply_apply] at h3
    have h4 := dist_triangle (h (F q.1 q.2)) q.2 x
    have h5 := Metric.mem_ball.1 hq.2
    linarith
  · intro W hW
    obtain ⟨ε, hε, h1⟩ := key W hW
    filter_upwards [Metric.ball_mem_nhds x hε] with x' hx' y' hy'
    exact h1 y' (hy' ▸ hx')

theorem Gap2_of : CriticalFK.P541.Gap2 := by
  intro f a b hR hb ha hf
  obtain ⟨s, hs, h, hh⟩ := P350.exists_uniform_subseq
    (fun n => ⟨(f n).symm, (f n).symm.continuous⟩) (inverse_equicontinuous hR hb ha hf)
  have hh' : TendstoUniformly (fun n => (f (s n)).symm) h atTop := hh
  have hsu : Function.Surjective h := P350.surjective_of_uniform (f := fun n => (f (s n)).symm) hh'
  -- the section of h over the plane
  choose g hg using fun z : ℂ => hsu (pt z)
  have hfib : ∀ (z : ℂ) (y : ST2.Sphere), h y = pt z → y = g z := fun z y hy =>
    fibre_subsingleton hR hb ha hf s hs h hh' hy (hg z)
  have hpt : Continuous (pt : ℂ → ST2.Sphere) := OnePoint.continuous_coe
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun z W hW =>
    (hpt.continuousAt.eventually ((tendsto_joint hh' (hfib z)).2 W hW)).mono fun z' h1 => h1 _ (hg z')
  -- a point over the pole is missed by g
  obtain ⟨p, hp⟩ := hsu pole
  obtain ⟨N, hN, hNp⟩ := P541.exists_mobius_pole p
  have hne : ∀ z, N.symm (g z) ≠ pole := fun z e => by
    have h1 : g z = p := by rw [← hNp, ← e, Homeomorph.apply_symm_apply]
    exact OnePoint.coe_ne_infty z ((hg z).symm.trans ((congrArg h h1).trans hp))
  choose G hG using fun z => OnePoint.ne_infty_iff_exists.1 (hne z)
  replace hG : ∀ z, (pt (G z) : ST2.Sphere) = N.symm (g z) := hG
  refine ⟨s, hs, N.symm, G, P46.isMobius_symm _ hN, ?_, ?_, fun K hK => ?_, h, hh'⟩
  · refine OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 ?_
    exact (N.symm.continuous.comp hgc).congr fun z => (hG z).symm
  · intro z w e
    have h1 : g z = g w := N.symm.injective (by rw [← hG, ← hG, e])
    exact OnePoint.coe_injective ((hg z).symm.trans ((congrArg h h1).trans (hg w)))
  · have hl : TendstoLocallyUniformly (fun n z => N.symm (f (s n) (pt z)))
        (fun z => (pt (G z) : ST2.Sphere)) atTop := by
      rw [tendstoLocallyUniformly_iff_forall_tendsto]
      intro z
      have h1 : Tendsto (fun q : ℕ × ℂ => N.symm (f (s q.1) (pt q.2))) (atTop ×ˢ 𝓝 z) (𝓝 (N.symm (g z))) :=
        (N.symm.continuous.tendsto _).comp ((tendsto_joint hh' (hfib z)).1.comp
          (tendsto_id.prodMap (hpt.tendsto z)))
      have h2 : Tendsto (fun q : ℕ × ℂ => (pt (G q.2) : ST2.Sphere)) (atTop ×ˢ 𝓝 z) (𝓝 (N.symm (g z))) := by
        simp only [hG]
        exact ((N.symm.continuous.comp hgc).tendsto z).comp tendsto_snd
      exact (h2.prodMk_nhds h1).mono_right (nhds_le_uniformity _)
    exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 hl.tendstoLocallyUniformlyOn

end CriticalFK.P1441
#print axioms CriticalFK.P1441.Gap2_of
