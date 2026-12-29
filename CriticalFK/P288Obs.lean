import CriticalFK.P288Pocket
import CriticalFK.S41DefsCut
import MoT.S12E1E
import MoT.S13S2F
import LQGMetric.Dimension.GMCMomentPosGreen
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

/-! P288, 14: the side of the pocket of `q` and its normalized chart, read off a stage. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace CriticalFK.P288.Geo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5ZE
open QuantumZipper (fwdHull fwdMap IsForwardSol)

theorem le_of_tanh {x y : ℝ} (h : Real.tanh x ≤ Real.tanh y) : x ≤ y := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)] at h
  have h1 : Real.sinh (x - y) ≤ 0 := by rw [Real.sinh_sub]; linarith
  have h2 := Real.sinh_nonpos_iff.1 h1
  linarith

/-- A point as a point of the half-plane (with a value for the other points). -/
def toH (z : ℂ) : UpperHalfPlane := if h : 0 < z.im then ⟨z, h⟩ else UpperHalfPlane.I

theorem toH_coe {z : ℂ} (h : 0 < z.im) : ((toH z : UpperHalfPlane) : ℂ) = z := by unfold toH; rw [dite_eq_left h]

/-- **Schwarz-Pick** for the hyperbolic distance. -/
theorem pick {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ QuantumZipper.H) (hm : MapsTo Φ QuantumZipper.H QuantumZipper.H) {u v : UpperHalfPlane} :
    dist (toH (Φ u)) (toH (Φ v)) ≤ dist u v := by
  have hu : (u : ℂ) ∈ QuantumZipper.H := u.im_pos
  have hv : (v : ℂ) ∈ QuantumZipper.H := v.im_pos
  have h := LQGMetric.GMCPos.pseudoHyp_le hd hm hv hu
  have h1 : 0 < (Φ u).im := hm hu
  have h2 : 0 < (Φ v).im := hm hv
  have key : ∀ {z w : ℂ}, 0 < z.im → 0 < w.im → 0 < ‖z - (starRingEnd ℂ) w‖ := fun {z w} hz hw => by
    refine norm_pos_iff.2 fun e => ?_
    have := congrArg Complex.im e
    simp at this
    linarith
  have h3 : dist (toH (Φ u)) (toH (Φ v)) / 2 ≤ dist u v / 2 := by
    refine le_of_tanh ?_
    rw [UpperHalfPlane.tanh_half_dist, UpperHalfPlane.tanh_half_dist, toH_coe h1, toH_coe h2, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      div_le_div_iff₀ (key h1 h2) (key u.im_pos v.im_pos)]
    exact h
  linarith

variable {l r : ℝ} {a : Stage} {p : Pocket} {q w : ℂ}

/-- The chart of a pocket gives a marked piece. -/
theorem InP.marked (h : Reg l r a) (hz : InP a p q w) : ∃ G : SphereMap, S41.MarkedAt a.path q p.side G ∧
    ∀ w', localCoord G w' = localCoord p.chart ((‖w‖ : ℂ) * w') := by
  obtain ⟨P, hP, -, hF, -⟩ := MoT.S13S2.piece_of (W := a.path) (s := p.side) h.gd hz.1 rfl
  have hw : (0 : ℝ) < w.im := hz.2.1
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun e => by simp [e] at hw
  have hw1 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
  refine ⟨p.chart ∘ dilation ‖w‖, ⟨MoT.S12E1.dil ‖w‖ P, MoT.S12E1.piece_dil (x := ⟨0, a.path, 0, 0⟩) (s := p.side) hw0 hP, ?_, w / ‖w‖, ?_, ?_, ?_⟩, fun w' => rfl⟩
  · show P.F ∘ dilation ‖w‖ = _
    rw [hF]
  · show 0 < (w / (‖w‖ : ℂ)).im
    rw [Complex.div_ofReal_im]; positivity
  · rw [norm_div, Complex.norm_real, norm_norm, div_self hw0.ne']
  · show p.chart (pt ((‖w‖ : ℂ) * (w / ‖w‖))) = pt q
    rw [mul_div_cancel₀ _ hw1]
    obtain ⟨⟨⟨⟨-, -, hbij, -, -⟩, -⟩, -, -⟩, -⟩ := hz.1.2.2.2.2.1
    obtain ⟨z, -, hz'⟩ := hbij.mapsTo ⟨w, hz.2.1, rfl⟩
    have e : q = z := by rw [hz.2.2]; show value (p.chart (pt w)) = z; rw [← hz']; rfl
    rw [e, hz']

/-- A choice of the pocket of `q` and of the coordinate of `q` in it. -/
def pk (a : Stage) (q : ℂ) : Pocket × ℂ := Classical.epsilon fun x => InP a x.1 q x.2

theorem pk_spec (h : ∃ p w, InP a p q w) : InP a (pk a q).1 q (pk a q).2 := by
  obtain ⟨p, w, h⟩ := h
  exact Classical.epsilon_spec (p := fun x : Pocket × ℂ => InP a x.1 q x.2) ⟨(p, w), h⟩

/-- **The observable**: the value of the normalized chart at `w'`, and the side. -/
def obs (a : Stage) (q : ℂ) (w' : UpperHalfPlane) : UpperHalfPlane × ℝ :=
  (toH (localCoord (pk a q).1.chart ((‖(pk a q).2‖ : ℂ) * w')), (pk a q).1.side.sign)

/-- The normalized chart is holomorphic on the half-plane. -/
theorem InP.norm_map (hz : InP a p q w) : DifferentiableOn ℂ (fun w' => localCoord p.chart ((‖w‖ : ℂ) * w')) QuantumZipper.H ∧
    MapsTo (fun w' => localCoord p.chart ((‖w‖ : ℂ) * w')) QuantumZipper.H QuantumZipper.H := by
  have hw : (0 : ℝ) < w.im := hz.2.1
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun e => by simp [e] at hw
  have hm : MapsTo (fun w' : ℂ => (‖w‖ : ℂ) * w') QuantumZipper.H QuantumZipper.H := fun x hx => by
    have hx' : 0 < x.im := hx
    show 0 < ((‖w‖ : ℂ) * x).im
    rw [Complex.im_ofReal_mul]; positivity
  obtain ⟨h1, h2, -⟩ := N4_5J.pocket_facts hz.1
  exact ⟨h1.comp (by fun_prop) hm, h2.comp hm⟩

variable {σ : Side} {t : ℝ≥0} {z : ℂ} {θ K M δ : ℝ}

/-- **What a good time says about the observable.** -/
theorem obs_near (h : Eqs l r a) (S : Start a σ t q θ K) (hq : ∃ p w, InP a p q w) (hz : ∃ p w, InP a p z w) (az : Al a t z) (w' : UpperHalfPlane)
    (hδ : 0 ≤ δ) (hM : ‖(w' : ℂ)‖ + δ ≤ M) (hM1 : 1 ≤ M) (hs : 576 * M ^ 2 * θ * K ≤ 1) (h1 : ‖pos a σ t z / ‖pos a σ t q‖ - σ.sign * w'‖ ≤ δ) :
    (obs a q w').2 = σ.sign ∧ ∃ w₂ : UpperHalfPlane, ‖(w₂ : ℂ) - w'‖ ≤ δ + 288 * M ^ 2 * θ * K ∧ dist (obs a q w').1 (toH z) ≤ dist w' w₂ := by
  have hQ := pk_spec hq
  obtain ⟨p', w'', hZ⟩ := hz
  have hσ : ‖(σ.sign : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_sign]
  have hn : 0 < ‖pos a σ t q‖ := norm_pos_iff.2 (pos_ne h.toReg σ hQ.im S.al)
  have h2 : ‖pos a σ t z‖ ≤ M * ‖pos a σ t q‖ := by
    have h3 := norm_le_norm_add_norm_sub' (pos a σ t z / ‖pos a σ t q‖) (σ.sign * w')
    rw [norm_mul, hσ, one_mul, norm_div, Complex.norm_real, norm_norm] at h3
    rw [← div_le_iff₀ hn]
    linarith
  obtain ⟨hs1, w₁, hw₁, e, h3⟩ := S.close h hQ hZ hM1 hs az h2
  have hw : (0 : ℝ) < (pk a q).2.im := hQ.2.1
  have hw0 : 0 < ‖(pk a q).2‖ := norm_pos_iff.2 fun e => by simp [e] at hw
  have hw1 : (‖(pk a q).2‖ : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
  have h4 : 0 < (w₁ / (‖(pk a q).2‖ : ℂ)).im := by rw [Complex.div_ofReal_im]; exact div_pos hw₁ hw0
  refine ⟨by rw [← hs1]; rfl, ⟨w₁ / (‖(pk a q).2‖ : ℂ), h4⟩, ?_, ?_⟩
  · have e1 : ‖w₁ / (‖(pk a q).2‖ : ℂ) - w'‖ = ‖(σ.sign : ℂ) * w₁ / ‖(pk a q).2‖ - σ.sign * w'‖ := by
      rw [mul_div_assoc, ← mul_sub, norm_mul, hσ, one_mul]
    show ‖w₁ / (‖(pk a q).2‖ : ℂ) - w'‖ ≤ _
    rw [e1]
    have h5 := norm_sub_le_norm_sub_add_norm_sub ((σ.sign : ℂ) * w₁ / ‖(pk a q).2‖) (pos a σ t z / ‖pos a σ t q‖) (σ.sign * w')
    rw [norm_sub_rev] at h3
    linarith
  · obtain ⟨d1, d2⟩ := hQ.norm_map
    have h6 := pick d1 d2 (u := w') (v := ⟨w₁ / (‖(pk a q).2‖ : ℂ), h4⟩)
    have e2 : (‖(pk a q).2‖ : ℂ) * (w₁ / (‖(pk a q).2‖ : ℂ)) = w₁ := mul_div_cancel₀ _ hw1
    have e3 : localCoord (pk a q).1.chart ((‖(pk a q).2‖ : ℂ) * ((⟨w₁ / (‖(pk a q).2‖ : ℂ), h4⟩ : UpperHalfPlane) : ℂ)) = z := by
      show localCoord (pk a q).1.chart ((‖(pk a q).2‖ : ℂ) * (w₁ / (‖(pk a q).2‖ : ℂ))) = z
      rw [e2, ← e]
    simp only [e3] at h6
    exact h6

/-- Constants for a given precision. -/
theorem exists_delta (w' : UpperHalfPlane) {η : ℝ} (hη : 0 < η) : ∃ δ, 0 < δ ∧ ∀ w₂ : UpperHalfPlane, ‖(w₂ : ℂ) - w'‖ ≤ δ → dist w' w₂ ≤ η := by
  have h1 : ∀ᶠ w₂ in 𝓝 w', dist w' w₂ < η := by
    filter_upwards [Metric.ball_mem_nhds w' hη] with x hx
    rw [dist_comm]; exact hx
  rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.nhds_eq_comap, Filter.eventually_comap] at h1
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ / 2, by positivity, fun w₂ h3 => (h2 (y := (w₂ : ℂ)) ?_ w₂ rfl).le⟩
  rw [dist_eq_norm]; linarith

end CriticalFK.P288.Geo
