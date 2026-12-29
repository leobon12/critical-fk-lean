import CriticalFK.P126CovB
import CriticalFK.P129WDist
import CriticalFK.P129Slab

/-! Weighted lengths and weighted distances through a chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.P126

variable {U V : Set ℂ} {D D' : ℂ → ℂ → ℝ≥0∞}

theorem ex_cont : Continuous ex := ENNReal.continuous_ofReal.comp Real.continuous_exp
theorem ex_ne_top (a : ℝ) : ex a ≠ ⊤ := ENNReal.ofReal_ne_top
theorem ex_ne_zero (a : ℝ) : ex a ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- Near a point the weighted distance is the distance times the weight. -/
theorem near_weight (hD : InteriorMetric U D) (hU : IsOpen U) {w : ℂ → ℝ} (hw : ContinuousOn w U) {z : ℂ} (hz : z ∈ U) :
    Near (length D) (length (weightedDistance U D fun x => ex (w x))) z (w z) := by
  intro ε hε
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.mem_nhds_iff.1 ((hw.continuousAt (hU.mem_nhds hz)).preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun p a b hab hp hpS => ?_⟩
  have hpU : ∀ t ∈ Icc a b, p t ∈ U := fun t ht => h1 (Metric.ball_subset_ball (min_le_left _ _) (hpS t ht))
  have hpw : ∀ t ∈ Icc a b, |w (p t) - w z| < ε := fun t ht => by
    have := h2 (Metric.ball_subset_ball (min_le_right _ _) (hpS t ht)); rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at this
  have hw' : ContinuousOn (fun x => ex (w x)) U := ex_cont.comp_continuousOn hw
  rcases hab.eq_or_lt with rfl | hab
  · rw [P126.length_self (isTri_of_interior hD) (hpU a (by simp)), P126.length_diag (c := p a) (const_weighted hD.1 (hpU a (by simp)))
      fun t ht => by rw [Icc_self, mem_singleton_iff] at ht; rw [ht]]
    simp
  obtain ⟨q, hq⟩ := exists_piece hab hp
  let q' : InteriorPath U := ⟨q, fun s hs => by rw [(hq s hs).2]; exact hpU _ (hq s hs).1⟩
  have e1 : ∀ E : ℂ → ℂ → ℝ≥0∞, length E p a b = length E q 0 1 := fun E => by
    rw [← length_affine E p hab]
    exact P126.length_congr fun s hs t ht _ => by rw [(hq s hs).2, (hq t ht).2]
  rw [e1, e1, length_weighted hD hU hw' q']
  constructor
  · refine le_trans (mul_le_mul_left ?_ _) (le_weightedLength_piece D _ q.1 (b := 1) (by simp))
    refine le_iInf₂ fun s hs => ex_mono ?_
    have := (abs_lt.1 (hpw _ (hq s hs).1)).1
    show _ ≤ w (q s)
    rw [(hq s hs).2]; linarith
  · refine weightedLength_le_length fun s hs => ex_mono ?_
    have := (abs_lt.1 (hpw _ (hq s hs).1)).2
    show w (q s) ≤ _
    rw [(hq s hs).2]; linarith

/-- **Weighted distances through a chart.** -/
theorem below_chart (hD : InteriorMetric V D) (hD' : InteriorMetric U D') (hV : IsOpen V) (hU : IsOpen U) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ V) (hm : MapsTo φ V U) {e : ℂ → ℝ} (he : ContinuousOn e V)
    (H : ∀ z ∈ V, Near (length D) (fun p a b => length D' (φ ∘ p) a b) z (e z)) {w : ℂ → ℝ} (hw : ContinuousOn w U) :
    Below V 1 (fun x y => weightedDistance U D' (fun x => ex (w x)) (φ x) (φ y))
      (weightedDistance V D fun x => ex (e x + w (φ x))) := by
  intro p
  rw [one_mul]
  set E := weightedDistance U D' fun x => ex (w x) with hE
  have hE' : P120.SemiMetric U E := semiMetric_wdist (P120.semiMetric_of_interior hD')
  have hc : ContinuousOn (fun x => e x + w (φ x)) V := he.add (hw.comp hφ hm)
  have hl : length (weightedDistance V D fun x => ex (e x + w (φ x))) p.1 0 1 = _ := length_weighted hD hV (ex_cont.comp_continuousOn hc) p
  rw [hl]
  refine le_of_eq ?_
  show length E (φ ∘ p.1) 0 1 = _
  rw [weightedLength_eq]
  refine weighted_of_near (φ := fun x => e x + w (φ x)) (isTri_of_interior hD) (C' := U) ⟨hE'.1, hE'.2.1, hE'.2.2⟩
    p.1.continuous.continuousOn p.2 (fun t ht => hm (p.2 t ht)) hc fun t ht ε hε => ?_
  have hz := p.2 t ht
  obtain ⟨ρ₀, hρ₀, hs⟩ := Metric.isOpen_iff.1 hV _ hz
  have n1 := (near_weight hD' hU hw (hm hz)).comp hρ₀ (hφ.mono hs)
  obtain ⟨ρ, hρ, N⟩ := ((H _ hz).trans n1) ε hε
  exact ⟨ρ, hρ, fun a b _ hab _ hpS => N p.1 a b hab p.1.continuous.continuousOn hpS⟩

end CriticalFK.P129
