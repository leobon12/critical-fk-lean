import CriticalFK.P466Samp

/-!
# The chart of the remaining domain between half-planes
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint Metric
open scoped NNReal Classical
namespace CriticalFK.P466
open S44 S07 S05
open P110 (Mo Mi)
open P106 (Gen drv dom)

local notation "QH" => QuantumZipper.H

theorem mi_contAt {x y : ℂ} (h : GoodMarks x y) {v : ℂ} (hv : v ≠ y) : ContinuousAt (Mi x (P101.mid x y)) v := by
  unfold Mi
  refine (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div (continuousAt_id.sub continuousAt_const) ?_
  show v - x * P101.mid x y ^ 2 ≠ 0
  rw [P101.mid_sq h.1 h.2.1]; exact sub_ne_zero.2 hv

theorem mi_mo {x y : ℂ} (h : GoodMarks x y) {z : ℂ} (hz : 0 ≤ z.im) : Mi x (P101.mid x y) (Mo x (P101.mid x y) z) = z :=
  mo_inj_iff h (mi_nonneg h (mo_closed h hz) (mo_not h hz)) hz (mi_back h (mo_not h hz))

theorem mo_cont' {x y : ℂ} (h : GoodMarks x y) : ContinuousOn (Mo x (P101.mid x y)) {z | 0 ≤ z.im} := fun _ hz =>
  (P110.mo_cont (P101.mid_im h.1 h.2.1 h.2.2) hz).continuousAt.continuousWithinAt

section
variable {x y : ℂ} {g : Geometry} (hd : GoodMarks x y) (hg : Gen g)
include hd hg

theorem rmap_cont (s : ℝ≥0) : ContinuousOn (rmap x y g s) {z | 0 ≤ z.im} := by
  have hr := (rest_marks hd hg s).1
  have h1 : ContinuousOn (fun z => restChart x y g s (Mo (restTip x y g s) (P101.mid (restTip x y g s) (restEnd x y g s)) z)) {z | 0 ≤ z.im} :=
    (rest_cht hd hg s).cont.comp (mo_cont' hr) fun z hz => mem_closedBall_zero_iff.2 (mo_closed hr hz)
  intro z hz
  refine ContinuousAt.comp_continuousWithinAt (g := Mi x (P101.mid x y)) (mi_contAt hd fun e => ?_) (h1 z hz)
  obtain ⟨k1, k2⟩ := rmap_spec hd hg s hz
  exact mo_not hd k1 (k2.trans e)

/-- On the open half-plane the chart is the inverse Loewner map up to a dilation. -/
theorem rmap_conf (s : ℝ≥0) : DifferentiableOn ℂ (rmap x y g s) QH ∧ InjOn (rmap x y g s) QH ∧ rmap x y g s '' QH = dom g s := by
  obtain ⟨g₁, ρ, h1, hρ, -, -, h2, -⟩ := rmap_lift hd hg s
  have hF := InteractingSLE.isConformalBijection_fwdMapInv hg.drv_cont hg.drv_zero s.coe_nonneg
  have hb := P114.dom_bij hg s
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hm : ∀ z ∈ QH, ((ρ⁻¹ : ℝ) : ℂ) * z ∈ QH := fun z hz => by
    show 0 < (((ρ⁻¹ : ℝ) : ℂ) * z).im; rw [Complex.im_ofReal_mul]; exact mul_pos (inv_pos.2 hρ) hz
  have hm' : ∀ z ∈ QH, (ρ : ℂ) * z ∈ QH := fun z hz => by
    show 0 < ((ρ : ℂ) * z).im; rw [Complex.im_ofReal_mul]; exact mul_pos hρ hz
  have he : ∀ z ∈ QH, rmap x y g s z = QuantumZipper.fwdMapInv (drv g) s (((ρ⁻¹ : ℝ) : ℂ) * z) := fun z hz => by
    rw [← h2 _ (hm z hz)]; congr 1; push_cast; field_simp
  refine ⟨?_, fun z hz w hw e => ?_, ?_⟩
  · refine (hF.1.comp (differentiableOn_id.const_mul _) hm).congr he
  · rw [he z hz, he w hw] at e
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_pos.2 hρ).ne') (hb.injOn (hm z hz) (hm w hw) e)
  · ext w; constructor
    · rintro ⟨z, hz, rfl⟩; rw [he z hz]; exact hb.mapsTo (hm z hz)
    · intro hw
      obtain ⟨z, hz, rfl⟩ := hb.surjOn hw
      exact ⟨_, hm' z hz, h2 z hz⟩

/-- The boundary goes to the past or to the real line. -/
theorem rmap_bdry (s : ℝ≥0) (u : ℝ) : (rmap x y g s u).im = 0 ∨ rmap x y g s u ∈ g.full '' Icc 0 s := by
  have hm : P112.Marks (geometricMarks x y) := hd
  have hr := (rest_marks hd hg s).1
  obtain ⟨k1, k2⟩ := rmap_spec hd hg s (z := u) (by simp)
  rcases (rest_cht hd hg s).onRim (P114.trk hg.tame s) (P112.target_spec hm hg.tame s).1 (mo_circle hr u) with h | h
  · left
    refine le_antisymm (not_lt.1 fun h' => ?_) k1
    have := mem_ball_zero_iff.1 (mo_ball hd h')
    rw [k2, mem_sphere_zero_iff_norm.1 h] at this; exact lt_irrefl _ this
  · right
    obtain ⟨r, hr, e⟩ := h
    refine ⟨r, hr, ?_⟩
    rw [← k2] at e
    refine mo_inj_iff hd (hg.tame.2 r) k1 ?_
    rw [← e]; exact (P114.ma_trace hm hg.tame r).symm

omit hd in
theorem dom_off (s : ℝ≥0) {w : ℂ} (hw : w ∈ dom g s) : 0 < w.im ∧ w ∉ g.full '' Icc 0 s := by
  have := P114.dom_component hg s hw
  have h1 : w ∈ connectedComponentIn (QH \ g.full '' Icc 0 s) w := by rw [this]; exact hw
  have h2 := connectedComponentIn_subset _ _ h1
  exact ⟨h2.1, h2.2⟩

theorem rmap_off (s : ℝ≥0) (u : ℝ) : rmap x y g s u ∉ dom g s := fun h => by
  obtain ⟨h1, h2⟩ := dom_off hg s h
  rcases rmap_bdry hd hg s u with k | k
  · exact h1.ne' k
  · exact h2 k

/-- The chart is constant on no part of the real line. -/
theorem rmap_thin (s : ℝ≥0) (p : ℂ) {a b : ℝ} (hab : a < b) : ∃ u ∈ Ioo a b, rmap x y g s (u : ℂ) ≠ p := by
  by_contra hn
  push Not at hn
  have hr := (rest_marks hd hg s).1
  set P := restTip x y g s
  set Q := restEnd x y g s
  set u₀ : ℝ := (a + b) / 2 with hu
  have h0 : u₀ ∈ Ioo a b := ⟨by rw [hu]; linarith, by rw [hu]; linarith⟩
  obtain ⟨θ, hθ⟩ := Lib.N49_3Fin.exists_cis (mo_circle hr u₀)
  have hne : cis θ ≠ Q := by rw [hθ]; exact mo_not hr (by simp)
  have hcc : Continuous (cis : ℝ → ℂ) := by unfold cis; fun_prop
  have h1 : Tendsto (fun t : ℝ => (Mi P (P101.mid P Q) (cis t)).re) (𝓝 θ) (𝓝 u₀) := by
    have h2 : Tendsto (fun t : ℝ => Mi P (P101.mid P Q) (cis t)) (𝓝 θ) (𝓝 (Mi P (P101.mid P Q) (cis θ))) :=
      (mi_contAt hr hne).tendsto.comp hcc.continuousAt
    rw [hθ, mi_mo hr (by simp)] at h2
    exact (Complex.continuous_re.tendsto _).comp h2
  have h3 : ∀ᶠ t in 𝓝 θ, (Mi P (P101.mid P Q) (cis t)).re ∈ Ioo a b ∧ cis t ≠ Q :=
    (h1.eventually (Ioo_mem_nhds h0.1 h0.2)).and (hcc.continuousAt.eventually_ne hne)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h3
  obtain ⟨t, ht, ne⟩ := (rest_cht hd hg s).free (show θ - δ < θ + δ by linarith) (Mo x (P101.mid x y) p)
  obtain ⟨k1, k2⟩ := hb t (by rw [Real.ball_eq_Ioo]; exact ht)
  have hn1 : ‖cis t‖ = 1 := Lib.N29_8Fin.norm_cis t
  have h4 : ((Mi P (P101.mid P Q) (cis t)).re : ℂ) = Mi P (P101.mid P Q) (cis t) := Complex.ext rfl (by
    rw [Complex.ofReal_im]
    exact (mi_self hr.1 (P101.mid_norm _ _) hn1 (by rw [P101.mid_sq hr.1 hr.2.1]; exact k2)).symm)
  have h5 := hn _ k1
  rw [h4] at h5
  obtain ⟨-, k3⟩ := rmap_spec hd hg s (z := Mi P (P101.mid P Q) (cis t)) (mi_nonneg hr hn1.le k2)
  rw [h5, mi_back hr k2] at k3
  exact ne k3.symm

theorem rmap_log (s : ℝ≥0) : ∃ A, InteractingSLE.IsDerivLog (rmap x y g s) A QH := by
  obtain ⟨h1, h2, -⟩ := rmap_conf hd hg s
  refine InteractingSLE.exists_isDerivLog QuantumZipper.isOpen_H ?_ h1 fun z hz =>
    Lib.N79_1Ring.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H h1 h2 hz
  exact InteractingSLE.isSimplyConnected_H

end
end CriticalFK.P466
