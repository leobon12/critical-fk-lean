import CriticalFK.P622Plan
import CriticalFK.P607Charts
import CriticalFK.P107Geo
import CriticalFK.P50FieldBasics
import MoT.S15O3D

/-! P903's two-step outline: finite covariance, then removal of one point. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P903
open S49 P622

/-- Remove the mark after passing to the full disk. A singleton is thin;
`S15O1.field_unique` and `S15O3.chg_neg` apply to the two transformed fields.
The rooted disk automorphism and the strip compactification are onto. -/
def RootedDetermination : Prop := ∀ (z : ℂ), ‖z‖ < 1 →
  ∀ h k : S04.StripField, NegSobolev (1 / 8) h → NegSobolev (1 / 8) k →
  chg 2 pWin (fun u => Complex.log (S04.uncayley (rootMap z u))) h =
    chg 2 pWin (fun u => Complex.log (S04.uncayley (rootMap z u))) k → h = k

/-- Apply `P65.recoordinate_chg` on the image of the finite chart, then
`StateOf` and `chg_comp`. The same argument covers both sides, regardless
of whether the closed chart contains the old pole. -/
def StatePullback : Prop := ∀ (h : CField) (a : ℂ) (x : ST2.State),
  StateOf h a x → ∀ (N : ST3.Sphere ≃ₜ ST3.Sphere), ST2.IsMobius N →
  ∀ (V : Window) (f b : ℂ → ℂ), Conf f V ⊤ → Conf b V deletedPlane →
  (∀ w ∈ points V, N (pt (f w)) = pt (b w / a)) →
  chg 2 V f (ST2.localField 2 (ST2.recoordinate 2 x.1 N)) =
    shift (chg 2 V b h) (-(Real.log (mass 2 h).toReal / 2))

theorem side_field_plan (hdet : RootedDetermination) (hstate : StatePullback)
    (v : ValidInput) {I : Core} {d : S04.DiskState} {Δ : ST3.LoopCollection}
    {z : ℂ} {u : ℝ} {b : ℂ → ℂ} {e : S08.SphereClosureMap}
    (hs : SideOf (areaOf v.r) I d Δ z u) (hb : Conf b pWin deletedPlane)
    (hf : I.1 = chg 2 pWin b v.r.1.1.1)
    (hv : ∀ w ∈ ring 0, S08.closureExtension e
      (rootMap z (w / label 2 I.1 u)) = v.M.symm (pt (b w)))
    (hd : NegSobolev (1 / 8) d.1)
    (N : ST3.Sphere ≃ₜ ST3.Sphere) (φ : ℂ → ℂ) (hN : ST2.IsMobius N)
    (hφ : Conf φ dWin ⊤)
    (he : ∀ w ∈ points dWin, S08.closureExtension e w = N (pt (φ w))) :
    d.1 = chg 2 quantumStrip (fun w => φ (S04.compactify w))
      (ST2.localField 2 (ST2.recoordinate 2 v.x.1 N)) := by
  let l := label 2 I.1 u
  have hl : ‖l‖ = 1 := P91.label_mem _ (by norm_num [S04.boundaryCircle]) u
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
  have hr := P603.conf_rot hl
  have hz := P607.conf_rootMap hs.mem
  have hbr := hb.comp hr
  have hvalues : ∀ w ∈ points pWin,
      N (pt (φ (rootMap z w))) = pt (b (l * w) / v.a) := by
    intro w hw
    have hw' : l * w ∈ ring 0 := P615.points_ringWin 0 ▸ hr.maps hw
    have hv' := hv (l * w) hw'
    rw [mul_div_cancel_left₀ w hl0, he _ (hz.maps hw)] at hv'
    rw [hv']
    apply v.M.injective
    rw [v.M.apply_symm_apply, v.dilation]
    congr 1
    exact (mul_div_cancel₀ (b (l * w)) v.state.1).symm
  have hfield := hstate v.r.1.1.1 v.a v.x v.state N hN pWin
    (φ ∘ rootMap z) (b ∘ fun w => l * w) (hφ.comp hz) hbr hvalues
  have hdisc : chg 2 pWin (fun w => Complex.log (S04.uncayley (rootMap z w))) d.1 =
      shift (chg 2 pWin (b ∘ fun w => l * w) v.r.1.1.1)
        (-(Real.log (mass 2 v.r.1.1.1).toReal / 2)) := by
    change discOf 2 (d, z) = _
    rw [hs.field]
    change shift (chg 2 pWin (fun w => l * w) I.1) _ = _
    exact (congrArg (fun k => shift (chg 2 pWin (fun w => l * w) k)
      (-(Real.log (areaOf v.r) / 2))) hf).trans
      (congrArg (fun k => shift k (-(Real.log (areaOf v.r) / 2)))
        (chg_comp 2 hb hr v.r.1.1.1))
  have hstrip := hφ.comp P107.conf_compactify
  apply hdet z hs.mem d.1 _ hd
    (S15O3.chg_neg 2 hstrip (by norm_num) (by norm_num) (v.regSphere N hN))
  rw [hdisc, ← hfield]
  symm
  exact (chg_comp 2 hstrip (P107.conf_expand.comp hz) _).trans
    (S03S2.chg_congr' 2 (fun w hw =>
      congrArg φ (P107.compactify_expand (hz.maps hw))) _)

theorem Gap2_plan (hdet : RootedDetermination) (hstate : StatePullback) : P622.Gap2 := by
  intro v c s N φ hN hd hi he
  have hφ : Conf φ dWin ⊤ :=
    ⟨by rwa [P189.points_disk], by rwa [P189.points_disk], fun _ _ => trivial⟩
  have he' : ∀ w ∈ points dWin, S08.closureExtension (c.e s) w = N (pt (φ w)) := by
    rwa [P189.points_disk]
  norm_num [ST2.QGamma]
  cases s
  · have hb : Conf c.b pWin deletedPlane := by
      refine ⟨?_, ?_, ?_⟩
      · rw [P615.points_ringWin]; exact c.inner.hol
      · rw [P615.points_ringWin]; exact c.inner.inj.mono subset_union_left
      · intro w hw
        have hm : c.b w ∈ inside v.r.1.2 := c.inner.image ▸
          mem_image_of_mem c.b (P615.points_ringWin 0 ▸ hw)
        exact (P50.mem_deleted _).2 hm.2
    exact side_field_plan hdet hstate v c.first hb c.innerField c.firstValues
      v.regFirst N φ hN hφ he'
  · have hb : Conf c.c pWin deletedPlane := by
      refine ⟨?_, ?_, ?_⟩
      · rw [P615.points_ringWin]; exact c.outer.hol
      · rw [P615.points_ringWin]; exact c.outer.inj.mono subset_union_left
      · intro w hw
        have hm : c.c w ∈ outside deletedPlane v.r.1.2 := c.outer.image ▸
          mem_image_of_mem c.c (P615.points_ringWin 0 ▸ hw)
        exact hm.1
    exact side_field_plan hdet hstate v c.second hb c.outerField c.secondValues
      v.regSecond N φ hN hφ he'

#print axioms Gap2_plan
end CriticalFK.P903
