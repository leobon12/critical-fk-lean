import CriticalFK.P225Growth
import CriticalFK.P225Tip
import CriticalFK.P225Lift

/-! U6.loewnerGrowth: the lift of the protected path to the prime coordinates of
the artificial domain exists and is admissible. -/
noncomputable section
open Set Topology Filter IGBlueprint
namespace CriticalFK.P225
open S11 Lib

theorem targetComponent_subset (W : Window) (f : SphereMap) (a : DirectedPortion) :
    targetComponent W f a ⊆ onSphere W := by
  intro x hx
  obtain ⟨N, hN⟩ := mem_iUnion.1 hx
  exact (connectedComponentIn_subset _ _ (mem_iInter₂.1 hN N le_rfl)).1

theorem closure_half_im {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  have h1 : z ∈ closure H := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact h
  have h2 : closure H = {w : ℂ | 0 ≤ w.im} := Complex.closure_setOfPred_lt_im 0
  rw [h2] at h1; exact h1

theorem real_mem_closure_half (t : ℝ) : realPt t ∈ closure half ∧ realPt t ∉ half := by
  constructor
  · have h1 : (t : ℂ) ∈ closure H := by
      have h2 : closure H = {w : ℂ | 0 ≤ w.im} := Complex.closure_setOfPred_lt_im 0
      rw [h2]; simp
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h1, rfl⟩
  · rintro ⟨w, hw, e⟩
    have h1 : w = (t : ℂ) := OnePoint.coe_injective e
    have h2 : 0 < w.im := hw
    rw [h1] at h2; simp at h2

theorem punctured_locConn {U : Region} (hU : JordanDisk U) (hUo : IsOpen U) {z : ℂ}
    (hq : pt z ∈ closure U) : LocConn (U \ {pt z}) (pt z) := by
  by_cases h : pt z ∈ U
  · have h1 : IsPreconnected ({pt z}ᶜ : Set Sph) := by
      obtain ⟨h, hh⟩ := SectorSeparation.exists_homeo_pole (pt z)
      have e : ({pt z}ᶜ : Set Sph) = h.symm '' (pt '' univ) := by
        ext x
        constructor
        · intro hx
          refine ⟨h x, ?_, h.symm_apply_apply x⟩
          have hne : h x ≠ pole := fun k => hx (h.injective (k.trans hh.symm))
          revert hne
          generalize h x = y
          intro hy
          induction y using OnePoint.rec with
          | infty => exact absurd rfl hy
          | coe w => exact ⟨w, mem_univ _, rfl⟩
        · rintro ⟨_, ⟨w, -, rfl⟩, rfl⟩ k
          have k' : h.symm (pt w) = pt z := k
          have : pt w = pole := by rw [← hh, ← k', h.apply_symm_apply]
          exact OnePoint.coe_ne_infty w this
      rw [e]
      exact (isPreconnected_univ.image _ OnePoint.continuous_coe.continuousOn).image _
        h.symm.continuous.continuousOn
    have h2 := compl_locConn (A := {pt z}) isClosed_singleton h1 (fun O hO hzO =>
      ⟨Oᶜ, hO.isClosed_compl, fun k => k hzO, Subset.rfl, by
        have : ({pt z} : Set Sph) ∩ Oᶜ = ∅ := by
          ext x; constructor
          · rintro ⟨rfl, k⟩; exact k hzO
          · exact fun k => k.elim
        rw [this]; exact isPreconnected_empty⟩)
    refine h2.congr hUo h ?_
    ext x; constructor
    · rintro ⟨a, b⟩; exact ⟨⟨b, a⟩, b⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨b, c⟩
  · rw [sdiff_singleton_eq_self h]
    exact jordan_locConn hU hq

theorem protected_lift {V U : Window} {f : SphereMap} {T : ProtectionCode}
    {p : DirectedPortion} {σ : ℝ} (hU : S10.IsJordanWindow U) (hfit : T.Fits V U f p σ)
    (hacc : ∀ t ∈ Ico σ 1, p.run t ∈ closure (targetComponent U f (p.part 0 t)))
    (hnb : ∀ s t, σ ≤ s → s < t → t ≤ protectionEnd U f T p σ 1 →
      ∃ u ∈ Ioo s t, p.run u ∈ onSphere T.domain) :
    ProtectedPrimeLift T p σ (protectionEnd U f T p σ 1) := by
  obtain ⟨hσ0, hσ1, hsimple, hsrc, hchord, -, hw, hrV, hmatch, -, -, -, htar, -, hinc⟩ := hfit
  obtain ⟨hf, hf0, hfp⟩ := hchord
  have hb := protectionEnd_bounds U f T p hσ1.le
  set e := protectionEnd U f T p σ 1 with he
  have hcr := N17_2Window.continuous_run p
  rcases hb.1.eq_or_lt with h0 | hlt
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · rw [← h0, sub_self]
      refine ⟨le_rfl, continuousOn_const, ?_, rfl, ?_, ?_, ?_⟩
      · intro a ha b hb _
        exact (le_antisymm ha.2 ha.1).trans (le_antisymm hb.2 hb.1).symm
      · intro _ _; exact (le_refl (0 : ℝ))
      · intro t ht; exact absurd ht.1 (not_lt.2 ht.2.le)
      · rw [show {t : ℝ | t ∈ Ioo (0 : ℝ) 0 ∧ ((0 : ℂ)).im = 0} = ∅ by simp]
        exact interior_empty
    · intro s hs
      rw [← h0, sub_self] at hs
      rw [le_antisymm hs.2 hs.1, add_zero, hf0, hsrc]
  -- positive duration
  have hΩo : IsOpen (onSphere T.domain) := hf.1.2.1.1
  have hVo : IsOpen (onSphere V) := OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen
  have hUo : IsOpen (onSphere U) := OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen
  have hpoleΩ : pole ∉ onSphere T.domain := by
    rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  have hcl : ∀ t ∈ Icc σ e, p.run t ∈ closure (onSphere T.domain) := fun t ht =>
    closure_mono (targetComponent_subset _ _ _)
      (protected_future_access hσ1.le hacc ⟨le_rfl, hlt⟩ ⟨t, ht, rfl⟩)
  have hpU : ∀ t ∈ Icc σ e, p.run t ∈ closure (onSphere U) := by
    have h1 : Ico σ 1 ⊆ p.run ⁻¹' closure (onSphere U) := fun t ht =>
      closure_mono (targetComponent_subset _ _ _) (hacc t ht)
    have h2 := closure_minimal h1 (isClosed_closure.preimage hcr)
    rw [closure_Ico hσ1.ne] at h2
    exact fun t ht => h2 ⟨ht.1, ht.2.trans hb.2⟩
  have hfin : ∀ t ∈ Icc σ e, ∃ z : ℂ, p.run t = pt z := by
    obtain ⟨R, hR⟩ := hU.2.subset_closedBall (0 : ℂ)
    have h1 : closure (onSphere U) ⊆ pt '' Metric.closedBall (0 : ℂ) R :=
      closure_minimal (image_mono hR)
        ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed
    intro t ht
    obtain ⟨z, -, hz⟩ := h1 (hpU t ht)
    exact ⟨z, hz.symm⟩
  have hran : ∀ t ∈ Icc σ e, p.run t ∈ closure (onSphere T.rangeWindow) := by
    have h1 : Ico σ e ⊆ p.run ⁻¹' closure (onSphere T.rangeWindow) := fun t ht =>
      subset_closure (protection_safe_before U f T p hσ1.le ht).1
    have h2 := closure_minimal h1 (isClosed_closure.preimage hcr)
    rw [closure_Ico hlt.ne] at h2
    exact h2
  have hpV : ∀ t ∈ Icc σ e, p.run t ∈ onSphere V := by
    intro t ht
    obtain ⟨z, hz⟩ := hfin t ht
    have h1 : z ∈ closure (points T.rangeWindow) := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact (hz ▸ hran t ht : pt z ∈ _)
    exact ⟨z, hrV h1, hz.symm⟩
  rw [trace_part p hσ0] at hmatch
  have hloc : ∀ t ∈ Icc σ e, LocConn (onSphere T.domain) (p.run t) := by
    intro t ht
    rcases ht.1.eq_or_lt with h1 | h1
    · subst h1
      rcases hi : T.incoming with _ | a
      · rw [hi] at hinc
        have hs0 : σ = 0 := hinc
        obtain ⟨z, hz⟩ := hfin σ ht
        have h2 := punctured_locConn hU.1 hUo (hz ▸ hpU σ ht)
        rw [hz]
        refine h2.congr hVo (hz ▸ hpV σ ht) ?_
        rw [← hmatch, hs0, Icc_self, image_singleton, ← hs0, hz]
      · rw [hi] at hinc
        obtain ⟨-, ⟨u, hu0, huσ, hua⟩, hflank, -⟩ := hinc
        have hA : a.trace = p.run '' Icc u σ := by rw [← hua, trace_part p huσ.le]
        have hfl := hflank .left
        have hfr := hflank .right
        simp only [Side.select, if_true] at hfl
        simp only [Side.select, reduceCtorEq, if_false] at hfr
        rw [hA] at hfl hfr
        have hd : Disjoint (p.run '' Icc u σ) (onSphere T.domain) := by
          rw [← hfl]
          refine disjoint_left.2 ?_
          rintro _ ⟨_, ⟨t, -, rfl⟩, rfl⟩ hm
          exact (real_mem_closure_half t).2
            (MoT.Items.Sup.half_of hf (real_mem_closure_half t).1 hm)
        obtain ⟨x, hx⟩ := hf.1.2.1.2.nonempty
        obtain ⟨z, hz⟩ := hfin σ ht
        have h2 := arc_locConn hsimple hu0 huσ hσ1.le
          (fun h => disjoint_left.1 hd h hx) hz
        have h3 : T.chart (pt 0) = pt z := by rw [hf0, hsrc, hz]
        rw [hz, ← h3]
        exact tip_locConn hf hpoleΩ (isClosed_run_image p u σ) hd (hw .left) (hw .right)
          (fun t ht => hfl ▸ ⟨_, ⟨t, ht, rfl⟩, rfl⟩) (fun t ht => hfr ▸ ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
          (h3 ▸ h2)
    · have hnt : p.run t ∉ p.run '' Icc 0 σ := by
        rintro ⟨s, hs, h⟩
        have := hsimple ⟨hs.1, hs.2.trans hσ1.le⟩ ⟨hσ0.trans ht.1, ht.2.trans hb.2⟩ h
        linarith [hs.2]
      refine (jordan_locConn hU.1 (hpU t ht)).congr
        (hVo.inter (isClosed_run_image p 0 σ).isOpen_compl) ⟨hpV t ht, hnt⟩ ?_
      ext x
      constructor
      · rintro ⟨h2, h3, h4⟩
        exact ⟨(hmatch.subset ⟨⟨h2, h4⟩, h3⟩).1, h3, h4⟩
      · rintro ⟨h2, h3, h4⟩
        exact ⟨(hmatch.symm.subset ⟨h2, h3⟩).1.1, h3, h4⟩
  obtain ⟨Γ, hΓc, hΓ⟩ := lift_exists hf hcr.continuousOn hcl hloc
  have hσe : σ ∈ Icc σ e := ⟨le_rfl, hlt.le⟩
  have hΓσ : Γ σ = pt 0 := by
    have h1 := real_mem_closure_half 0
    rw [show realPt 0 = pt 0 by simp [realPt]] at h1
    exact (inverse_limit_unique hf h1.1 (hf0.trans hsrc) (hΓ σ hσe).2.2).symm
  let γ : ℝ → ℂ := fun s => value (Γ (σ + s))
  have hm : ∀ s ∈ Icc 0 (e - σ), σ + s ∈ Icc σ e := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hγ : ∀ s ∈ Icc 0 (e - σ), pt (γ s) = Γ (σ + s) := by
    intro s hs
    have hne : Γ (σ + s) ≠ pole := by
      intro h
      have h1 := (hΓ _ (hm s hs)).2.1
      rw [h, hfp] at h1
      exact htar (h1 ▸ hran _ (hm s hs))
    simp only [γ]
    revert hne
    generalize Γ (σ + s) = y
    intro hy
    induction y using OnePoint.rec with
    | infty => exact absurd rfl hy
    | coe z => rfl
  have hmap : ∀ s ∈ Icc 0 (e - σ), T.chart (pt (γ s)) = p.run (σ + s) := fun s hs => by
    rw [hγ s hs]; exact (hΓ _ (hm s hs)).2.1
  have hS : 0 < e - σ := sub_pos.2 hlt
  have hγc : ContinuousOn γ (Icc 0 (e - σ)) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
    exact (hΓc.comp (by fun_prop : Continuous fun s : ℝ => σ + s).continuousOn
      (fun s hs => hm s hs)).congr fun s hs => hγ s hs
  refine ⟨γ, ⟨hS.le, hγc, ?_, ?_, ?_, ?_, ?_⟩, hmap⟩
  · intro s hs t ht hst
    have h1 : p.run (σ + s) = p.run (σ + t) := by rw [← hmap s hs, ← hmap t ht, hst]
    have h2 := hsimple ⟨by linarith [hs.1], (hm s hs).2.trans hb.2⟩
      ⟨by linarith [ht.1], (hm t ht).2.trans hb.2⟩ h1
    linarith
  · have h1 := hγ 0 ⟨le_rfl, hS.le⟩
    rw [add_zero, hΓσ] at h1
    exact OnePoint.coe_injective h1
  · intro s hs
    exact closure_half_im (hγ s hs ▸ (hΓ _ (hm s hs)).1)
  · intro t ht
    rintro _ ⟨s, hs, rfl⟩
    have hs' : s ∈ Icc 0 (e - σ) := ⟨(ht.1.trans hs.1).le, hs.2⟩
    have ht' : σ + t ∈ Ico σ e := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let K := γ '' Icc 0 t
    let X := QuantumZipper.H \ InteractingSLE.fillH K
    have hK : IsClosed K := (isCompact_Icc.image_of_continuousOn
      (hγc.mono (Icc_subset_Icc le_rfl ht.2.le))).isClosed
    let C := targetComponent T.domain T.chart (p.part σ (σ + t))
    have h1 : p.run (σ + s) ∈ closure C :=
      protected_future_access hσ1.le hacc ht' ⟨σ + s, ⟨by linarith [hs.1], (hm s hs').2⟩, rfl⟩
    have h2 : MapsTo (InverseOn T.chart half) C (pt '' X) := fun x hx => by
      refine component_lift hf hK ?_ hx
      rintro _ ⟨r, hr, rfl⟩
      rw [hmap r ⟨hr.1, hr.2.trans ht.2.le⟩, trace_part p ht'.1]
      exact ⟨σ + r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, rfl⟩
    have : NeBot (𝓝[C] (p.run (σ + s))) := mem_closure_iff_nhdsWithin_neBot.1 h1
    have h3 : Γ (σ + s) ∈ closure (pt '' X) :=
      mem_closure_of_tendsto ((hΓ _ (hm s hs')).2.2.mono_left
        (nhdsWithin_mono _ (targetComponent_subset _ _ _)))
        (eventually_mem_nhdsWithin.mono fun x hx => h2 hx)
    show γ s ∈ closure X
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact (hγ s hs' ▸ h3 : pt (γ s) ∈ _)
  · by_contra hne
    obtain ⟨t, ht⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior t ht
    have hsub := hball.trans interior_subset
    have hmem : ∀ s ∈ Ioo (t - ε / 2) (t + ε / 2), s ∈ Ioo 0 (e - σ) ∧ (γ s).im = 0 :=
      fun s hs => hsub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    have h1 := (hmem (t - ε / 4) ⟨by linarith, by linarith⟩).1
    have h2 := (hmem (t + ε / 4) ⟨by linarith, by linarith⟩).1
    obtain ⟨u, hu, huΩ⟩ := hnb (σ + (t - ε / 4)) (σ + (t + ε / 4))
      (by linarith [h1.1]) (by linarith) (by linarith [h2.2])
    have h3 := hmem (u - σ) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h4 : u - σ ∈ Icc 0 (e - σ) := ⟨h3.1.1.le, h3.1.2.le⟩
    have h5 := hΓ _ (hm _ h4)
    rw [← hγ _ h4] at h5
    have h6 : T.chart (pt (γ (u - σ))) ∈ onSphere T.domain := by
      rw [h5.2.1, add_sub_cancel]; exact huΩ
    obtain ⟨w, hw, e'⟩ := MoT.Items.Sup.half_of hf h5.1 h6
    have h7 : 0 < w.im := hw
    rw [OnePoint.coe_injective e', h3.2] at h7
    exact lt_irrefl _ h7

/-- **U6.loewnerGrowth**, without any hypothesis. -/
theorem U6_loewnerGrowth_of : S11.U6_loewnerGrowth := by
  intro V U f T p σ hU hfit hacc hnb
  exact U6_loewnerGrowth_withPrimeLift_of V U f T p σ hfit (protected_lift hU hfit hacc hnb)

#print axioms U6_loewnerGrowth_of
end CriticalFK.P225
