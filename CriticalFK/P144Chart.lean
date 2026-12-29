import CriticalFK.P144Label

/-! The side chart: a continuous map of the closed round disk which is a homeomorphism from
the open disk onto the half disk without the tangent disks, with explicit boundary labels. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P144
open Lam
namespace Comb
variable (C : Comb)

theorem isOpen_Reg : IsOpen C.Reg := by
  rw [Metric.isOpen_iff]
  intro w hw
  have hy := hw.2.1
  -- only finitely many disks reach the height of `w`
  have hfin : {n | w.im / 8 ≤ C.r n}.Finite := by
    have h1 := C.sr.tendsto_cofinite_zero.eventually_lt_const (show 0 < w.im / 8 by linarith)
    simpa only [Filter.Eventually, mem_cofinite, compl_ofPred, not_lt, mem_ofPred_eq] using h1
  let O : Set ℂ := {z | ‖z‖ < 1} ∩ ({z | w.im / 2 < z.im} ∩
    ⋂ n ∈ {n | w.im / 8 ≤ C.r n}, {z | n ∈ C.act → 2 * C.r n * z.im < ‖z - C.x n‖ ^ 2})
  have hO : IsOpen O := by
    refine (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (hfin.isOpen_biInter fun n _ => ?_))
    by_cases hn : n ∈ C.act
    · simp only [hn, true_imp_iff]
      exact isOpen_lt (by fun_prop) (by fun_prop)
    · simp [hn]
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hO w
    ⟨hw.1, show w.im / 2 < w.im by linarith, by
      simp only [mem_iInter]; exact fun n _ hn => hw.2.2 n hn⟩
  refine ⟨ε, hε, hb.trans fun z hz => ?_⟩
  have hz2 : w.im / 2 < z.im := hz.2.1
  refine ⟨hz.1, by linarith, fun n hn => ?_⟩
  by_cases h : w.im / 8 ≤ C.r n
  · exact mem_iInter₂.mp hz.2.2 n h hn
  · have h1 : z.im ≤ ‖z - C.x n‖ := by
      have := Complex.abs_im_le_norm (z - C.x n)
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
      exact (le_abs_self _).trans this
    have h2 := C.hr n hn
    have h3 : 0 < z.im := by linarith
    have h4 : 2 * C.r n < z.im := by linarith [not_le.mp h]
    calc 2 * C.r n * z.im < z.im * z.im := mul_lt_mul_of_pos_right h4 h3
      _ ≤ ‖z - C.x n‖ ^ 2 := by nlinarith

/-- **The side chart.** -/
theorem exists_chart : ∃ f : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧
    (∃ e : ball (0 : ℂ) 1 ≃ₜ C.Reg, ∀ z, f z.val = (e z).val) ∧
    f '' sphere 0 1 = frontier C.Reg ∧
    (∀ z ∈ sphere (0 : ℂ) 1, f z ∉ C.Reg) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, f (pt C.L u) = Complex.exp ((Real.pi * u : ℝ) * Complex.I)) ∧
    (∀ p ∈ C.Blow, p.1.im = 0 → C.U p ∈ Icc 1 C.L ∧ f (pt C.L (C.U p)) = C.F p) ∧
    ∀ u ∈ Icc 1 C.L, ∃ p ∈ C.Blow, p.1.im = 0 ∧ C.U p = u := by
  have hL := C.one_lt_L
  have hL0 : 0 < C.L := by linarith
  obtain ⟨N, hNc, hN, hNl, hNb⟩ := exists_halfDisk hL
  have hQc : ContinuousOn (N ∘ C.W) C.Blow :=
    hNc.comp continuousOn_W fun p hp => W_mem hp
  have hQi : ∀ p ∈ C.Blow, ∀ q ∈ C.Blow, (N ∘ C.W) p = (N ∘ C.W) q → p = q :=
    fun p hp q hq h => W_inj hp hq (hN.injOn (W_mem hp) (W_mem hq) h)
  obtain ⟨f, hfc, hf⟩ := compact_descend C.compact_blow hQc continuousOn_F
    fun p hp q hq h => by rw [hQi p hp q hq h]
  have himg : (N ∘ C.W) '' C.Blow = closedBall 0 1 := by
    rw [image_comp]
    have : C.W '' C.Blow = HD := Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact W_mem hp)
      fun w hw => by obtain ⟨p, hp, h⟩ := W_surj (C := C) hw; exact ⟨p, hp, h⟩
    rw [this]; exact hN.image_eq
  rw [himg] at hfc
  -- boundary points of the blown-up half disk are the boundary points of the disk
  have hbd : ∀ p ∈ C.Blow, ‖(N ∘ C.W) p‖ = 1 ↔ (‖p.1‖ = 1 ∨ p.1.im = 0) := by
    intro p hp
    constructor
    · intro h
      have h1 := hNb _ (W_mem hp) h
      rcases h1.2 with h2 | h2
      · left
        by_contra hne
        have := W_inner hp (lt_of_le_of_ne hp.1.1 hne)
        linarith
      · exact .inr h2
    · intro h
      have h1 : C.W p ∈ HB := by
        refine ⟨W_mem hp, ?_⟩
        rcases h with h | h
        · exact .inl (by rw [W_outer hp h]; exact h)
        · exact .inr h
      obtain ⟨u, hu, hu'⟩ := loop_surj hL h1
      simp only [Function.comp_apply, ← hu', hNl u hu, norm_pt]
  have hball : ∀ z ∈ ball (0 : ℂ) 1, ∃ p ∈ C.Blow, 0 < p.1.im ∧ ‖p.1‖ < 1 ∧ (N ∘ C.W) p = z := by
    intro z hz
    obtain ⟨p, hp, h⟩ : z ∈ (N ∘ C.W) '' C.Blow := himg ▸ ball_subset_closedBall hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have h1 := (hbd p hp).not.mp (by rw [h]; exact hz1.ne)
    have h2 := not_or.mp h1
    exact ⟨p, hp, lt_of_le_of_ne hp.1.2 (Ne.symm h2.2), lt_of_le_of_ne hp.1.1 h2.1, h⟩
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, f z ∉ C.Reg := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ : z ∈ (N ∘ C.W) '' C.Blow := himg ▸ sphere_subset_closedBall hz
    rw [hf p hp]
    exact F_boundary hp ((hbd p hp).mp (by simpa using hz))
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, f z ∈ C.Reg := by
    intro z hz
    obtain ⟨p, hp, h1, h2, rfl⟩ := hball z hz
    rw [hf p hp]; exact F_mem hp h1 h2
  have hinj : InjOn f (ball 0 1) := by
    intro z hz w hw h
    obtain ⟨p, hp, h1, h2, rfl⟩ := hball z hz
    obtain ⟨q, hq, h3, h4, rfl⟩ := hball w hw
    rw [hf p hp, hf q hq] at h
    rw [F_inj hp hq h1 h3 h]
  have hsurj : ∀ w ∈ C.Reg, ∃ z ∈ ball (0 : ℂ) 1, f z = w := by
    intro w hw
    obtain ⟨p, hp, h1, h2, h3⟩ := F_surj hw
    refine ⟨(N ∘ C.W) p, ?_, by rw [hf p hp, h3]⟩
    have h4 : (N ∘ C.W) p ∈ closedBall (0 : ℂ) 1 := himg ▸ mem_image_of_mem _ hp
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (by simpa using h4) fun h => ?_
    rcases (hbd p hp).mp h with h | h <;> linarith
  refine ⟨f, hfc, ?_, ?_, hsph, ?_, ?_, ?_⟩
  · let E : ball (0 : ℂ) 1 ≃ C.Reg := Equiv.ofBijective (fun z => ⟨f z.val, hmaps z z.2⟩)
      ⟨fun z w h => Subtype.ext (hinj z.2 w.2 (congrArg Subtype.val h)), fun w => by
        obtain ⟨z, hz, h⟩ := hsurj w w.2
        exact ⟨⟨z, hz⟩, Subtype.ext h⟩⟩
    have hE : Continuous E :=
      ((hfc.mono ball_subset_closedBall).domRestrict).subtype_mk _
    have hEs : Continuous E.symm := by
      rw [continuous_iff_isClosed]
      intro A hA
      obtain ⟨A', hA', rfl⟩ := isClosed_induced_iff.mp hA
      have hK : IsClosed (f '' (closedBall 0 1 ∩ A')) :=
        (((isCompact_closedBall _ _).inter_right hA').image_of_continuousOn
          (hfc.mono inter_subset_left)).isClosed
      refine isClosed_induced_iff.mpr ⟨_, hK, ?_⟩
      ext w
      constructor
      · rintro ⟨z, ⟨hz, hzA⟩, hzw⟩
        have hzb : z ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]
          refine lt_of_le_of_ne (by simpa using hz) fun h => ?_
          exact hsph z (by simpa using h) (by rw [hzw]; exact w.2)
        have : E.symm w = ⟨z, hzb⟩ := by
          rw [Equiv.symm_apply_eq]; exact Subtype.ext hzw.symm
        show (E.symm w).val ∈ A'
        rw [this]; exact hzA
      · intro h
        refine ⟨(E.symm w).val, ⟨ball_subset_closedBall (E.symm w).2, h⟩, ?_⟩
        exact congrArg Subtype.val (E.apply_symm_apply w)
    exact ⟨⟨E, hE, hEs⟩, fun z => rfl⟩
  · have hcl : closure C.Reg = f '' closedBall 0 1 := by
      apply Subset.antisymm
      · apply closure_minimal
        · intro w hw
          obtain ⟨z, hz, h⟩ := hsurj w hw
          exact ⟨z, ball_subset_closedBall hz, h⟩
        · exact ((isCompact_closedBall _ _).image_of_continuousOn hfc).isClosed
      · rw [← closure_ball (0 : ℂ) one_ne_zero]
        refine (ContinuousOn.image_closure (by rwa [closure_ball (0 : ℂ) one_ne_zero])).trans
          (closure_mono ?_)
        rintro _ ⟨z, hz, rfl⟩
        exact hmaps z hz
    rw [C.isOpen_Reg.frontier_eq, hcl]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz, rfl⟩, hsph z hz⟩
    · rintro ⟨⟨z, hz, rfl⟩, hn⟩
      refine ⟨z, ?_, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      by_contra h
      exact hn (hmaps z (by
        rw [mem_ball_zero_iff]; exact lt_of_le_of_ne (by simpa using hz) h))
  · intro u hu
    have huL : u ∈ Icc 0 C.L := ⟨hu.1, by linarith [hu.2]⟩
    have h1 := loop_mem hL huL
    have hn : ‖loop C.L u‖ = 1 := by rw [loop_arc hu.2]; exact Complex.norm_exp_ofReal_mul_I _
    have hp := C.lift_mem h1.1
    have h2 := hf _ hp
    rw [F_outer hn] at h2
    simp only [Function.comp_apply] at h2
    rw [W_outer hp hn] at h2
    rw [hNl u huL, loop_arc hu.2] at h2
    exact h2
  · intro p hp hi0
    obtain ⟨h1, h2⟩ := U_real hp hi0
    refine ⟨h1, ?_⟩
    have h3 := hf p hp
    simp only [Function.comp_apply] at h3
    rwa [h2, hNl _ ⟨by linarith [h1.1], h1.2⟩] at h3
  · intro u hu
    have huL : u ∈ Icc 0 C.L := ⟨by linarith [hu.1], hu.2⟩
    obtain ⟨p, hp, h⟩ := W_surj (C := C) (loop_mem hL huL).1
    have hi0 : p.1.im = 0 := by
      have : (C.W p).im = 0 := by rw [h, loop_diam hu.1, Complex.ofReal_im]
      exact this
    refine ⟨p, hp, hi0, ?_⟩
    obtain ⟨h1, h2⟩ := U_real hp hi0
    rw [h2, loop_diam h1.1, loop_diam hu.1] at h
    have h3 := Complex.ofReal_injective h
    have h4 : (0 : ℝ) < C.L - 1 := by linarith
    have h5 : 2 * (C.U p - 1) / (C.L - 1) = 2 * (u - 1) / (C.L - 1) := by linarith
    rw [div_left_inj' h4.ne'] at h5
    linarith

end Comb
end CriticalFK.P144
