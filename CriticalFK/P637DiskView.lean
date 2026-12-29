import CriticalFK.P637DiskChart
import CriticalFK.P635Record
import CriticalFK.P46PlanarCharts

/-! P637: the field of an embedded disk in a chart of its two boundary marks. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P637

theorem mobius_holo {M : Sph ≃ₜ Sph} (hM : ST2.IsMobius M)
    {z : ℂ} (hz : M (pt z) ≠ pole) : Lib.SphereRiemann.HoloAt M z := by
  have ho : IsOpen {w : ℂ | M (pt w) ≠ pole} :=
    isOpen_ne_fun (M.continuous.comp OnePoint.continuous_coe) continuous_const
  let W : Window := ⟨_, ho⟩
  have hc := P46.planeMap_conf M hM (U := W) (V := ⊤) (by
    intro w hw
    exact ⟨P46.planeMap M w, trivial, P46.planeMap_pt M hw⟩)
  exact hc.diff.differentiableAt (ho.mem_nhds hz)

theorem embedded_disk_extended {E : ℂ → Sph} {U : Set Sph}
    (hE : ContinuousOn E (closedBall 0 1)) (hEi : InjOn E (closedBall 0 1))
    (hEU : E '' ball 0 1 = U) (hU : IsRegion U)
    {M : Sph ≃ₜ Sph} (hM : ST2.IsMobius M) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (he : ∀ z ∈ ball (0 : ℂ) 1, E z = M (pt (φ z)))
    {x m : ℂ} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hi : 0 < m.im) :
    Extended (E ∘ moClosed x m) half U := by
  let g : SphereMap := E ∘ moClosed x m
  have hc : ContinuousOn g (closure half) :=
    hE.comp (moClosed_cont hx hm hi) (moClosed_maps hx hm hi)
  have hb : BijOn g half U := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [← hEU]
      exact ⟨_, (moClosed_image hx hm hi) ▸ mem_image_of_mem _ hp, rfl⟩
    · exact (hEi.comp (moClosed_inj hx hm hi)
        (moClosed_maps hx hm hi)).mono subset_closure
    · rw [← hEU, ← moClosed_image hx hm hi, image_image]
      exact surjOn_image _ _
  have hbase : Extended (M.symm ∘ g) half (M.symm '' U) := by
    refine ⟨⟨Lib.N1_2.isRegion_half,
      ⟨M.symm.isOpenMap _ hU.1, hU.2.image _ M.symm.continuous.continuousOn⟩,
      M.symm.injective.injOn.bijOn_image.comp hb,
      (M.symm.continuous.comp_continuousOn hc).mono subset_closure, ?_⟩,
      M.symm.continuous.comp_continuousOn hc⟩
    intro z hz _
    have hzH : z ∈ H := Lib.N11_4Tfc.pt_half.1 hz
    have hmo := conf_mo hx hm hi
    have hmb : MapsTo (P110.Mo x m) H (ball 0 1) := by
      intro w hw
      exact mem_ball_zero_iff.2 (P110.mo_lt hx hm hi hw)
    have hd := (hφ.comp hmo.diff hmb).differentiableAt
      (isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds hzH)
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds hzH]
      with w hw
    change value (M.symm (E (P110.Mo x m w))) = φ (P110.Mo x m w)
    rw [he _ (hmb hw), M.symm_apply_apply]
    rfl
  have hp := P642.half_post hbase (fun z hz => mobius_holo hM hz)
  have heq : M '' (M.symm '' U) = U := by
    rw [image_image]
    simp only [M.apply_symm_apply, image_id']
  rw [heq] at hp
  simpa only [g, Function.comp_def, M.apply_symm_apply] using hp

theorem embedded_disk_chart {E : ℂ → Sph} {U : Set Sph}
    (hE : ContinuousOn E (closedBall 0 1)) (hEi : InjOn E (closedBall 0 1))
    (hEU : E '' ball 0 1 = U) (hU : IsRegion U)
    {M : Sph ≃ₜ Sph} (hM : ST2.IsMobius M) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (he : ∀ z ∈ ball (0 : ℂ) 1, E z = M (pt (φ z)))
    {x b : ℂ} (h : P110.Marks x b) :
    ChordChart (E ∘ moClosed x (P110.mid x b)) U (E x) (E b) := by
  refine ⟨embedded_disk_extended hE hEi hEU hU hM hφ he
    h.hx (P110.mid_norm x b) h.im, ?_, ?_⟩
  · change E (P110.Mo x (P110.mid x b) 0) = E x
    simp [P110.Mo, P110.ne_zero_of_norm (P110.mid_norm x b)]
  · change E (x * P110.mid x b ^ 2) = E b
    rw [P110.mid_sq h.hx h.hb]

theorem cut_mo_surface {x : S08.PalmPoint} {s : Bool} {d : S04.DiskState}
    {e : S08.SphereClosureMap} (hcut : S08.InteriorCut 2 x s d e)
    {a b : ℂ} (hab : P110.Marks a b) :
    S50.SurfaceIn x.1 (S08.closureExtension e ∘ moClosed a (P110.mid a b))
      (chg 2 hWin (P110.Mo a (P110.mid a b)) (S09.unitChart d.1)) := by
  obtain ⟨M, φ, hM, hd, hi, _, he, hf, _⟩ := hcut
  have cφ : Conf φ dWin (⊤ : Window) := by
    refine ⟨?_, ?_, fun _ _ => trivial⟩
    · simpa only [P189.points_disk] using hd
    · simpa only [P189.points_disk] using hi
  have cm := conf_mo hab.hx (P110.mid_norm a b) hab.im
  have cc := cφ.comp cm
  refine ⟨M, φ ∘ P110.Mo a (P110.mid a b), hM, cc.diff, cc.inj, ?_, ?_⟩
  · intro z hz
    change S08.closureExtension e (P110.Mo a (P110.mid a b) z) = _
    exact he _ (mem_ball_zero_iff.2 (P110.mo_lt hab.hx (P110.mid_norm a b) hab.im hz))
  · rw [hf, P189.unitChart_chg cφ, chg_comp 2 cφ cm]
    norm_num [ST2.QGamma]

theorem cut_mo_chart {x : S08.PalmPoint} {s : Bool} {d : S04.DiskState}
    {e : S08.SphereClosureMap} (hcut : S08.InteriorCut 2 x s d e)
    (hinj : Function.Injective e) {a b : ℂ} (hab : P110.Marks a b) :
    ChordChart (S08.closureExtension e ∘ moClosed a (P110.mid a b))
      (S08.sideDomain x.2.1 s) (S08.closureExtension e a) (S08.closureExtension e b) := by
  have hE := P635.closure_cont e
  have hEi := P635.closure_inj hinj
  have hEU := P635.cut_image hcut
  have hU : IsRegion (S08.sideDomain x.2.1 s) := by
    refine ⟨P635.cut_open hcut, ?_⟩
    rw [← hEU]
    exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _
      (hE.mono ball_subset_closedBall)
  obtain ⟨M, φ, hM, hd, _, _, he, _⟩ := hcut
  exact embedded_disk_chart hE hEi hEU hU hM hd he hab

end CriticalFK.P637
