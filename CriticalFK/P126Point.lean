import CriticalFK.P126Versions
import QuantumZipper.Proofs.Complex.BasicsMontel
import SmallGammaGeodesics.CC.Pullback

/-! From lengths of short paths to distances of near points and back; the comparison of distances as a
countable, measurable condition. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P126
open CriticalFK.S06 MoT.Anc MoT.S03S2

/-- The distance of the end points. -/
def Pt (D : ℂ → ℂ → ℝ≥0∞) : (ℝ → ℂ) → ℝ → ℝ → ℝ≥0∞ := fun p a b => D (p a) (p b)

theorem near_pt {D D' : ℂ → ℂ → ℝ≥0∞} {z : ℂ} {e : ℝ} : Near (Pt D) (Pt D') z e ↔
    ∀ ε > 0, ∃ ρ > 0, ∀ x ∈ Metric.ball z ρ, ∀ y ∈ Metric.ball z ρ, ex (e - ε) * D x y ≤ D' x y ∧ D' x y ≤ ex (e + ε) * D x y := by
  refine forall₂_congr fun ε hε => exists_congr fun ρ => and_congr_right fun hρ => ⟨fun H x hx y hy => ?_, fun H p a b hab hp hpS =>
    H _ (hpS a ⟨le_rfl, hab⟩) _ (hpS b ⟨hab, le_rfl⟩)⟩
  have := H (AffineMap.lineMap x y) 0 1 zero_le_one (AffineMap.lineMap_continuous.continuousOn) fun t ht =>
    (convex_ball z ρ).lineMap_mem hx hy ht
  simpa [Pt] using this

theorem len_of_pt {D D' : ℂ → ℂ → ℝ≥0∞} {z : ℂ} {e : ℝ} (h : Near (Pt D) (Pt D') z e) : Near (length D) (length D') z e := by
  intro ε hε
  obtain ⟨ρ, hρ, H⟩ := near_pt.1 h ε hε
  refine ⟨ρ, hρ, fun p a b hab hp hpS => ⟨?_, length_le_mul fun s hs t ht _ => (H _ (hpS s hs) _ (hpS t ht)).2⟩⟩
  have h1 : length D p a b ≤ ex (-(e - ε)) * length D' p a b := length_le_mul fun s hs t ht _ => by
    have := mul_le_mul_right (H _ (hpS s hs) _ (hpS t ht)).1 (ex (-(e - ε)))
    refine le_trans (le_of_eq ?_) this
    have := ex_mul_neg (-(e - ε)) (D (p s) (p t)); rw [neg_neg] at this; exact this.symm
  exact (mul_le_mul_right h1 _).trans (le_of_eq (ex_mul_neg _ _))

theorem ex_pos (a : ℝ) : ex a ≠ 0 := by simp [ex, Real.exp_pos]
theorem ex_top (a : ℝ) : ex a ≠ ⊤ := ENNReal.ofReal_ne_top

theorem lt_ex {a : ℝ} {x y : ℝ≥0∞} (h : x < ex (-a) * y) : ex a * x < y := by
  have := ENNReal.mul_lt_mul_right (ex_pos a) (ex_top a) h
  rwa [ex_mul_neg] at this

/-- Near points are joined by almost shortest paths in a small ball. -/
theorem confine {W : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (h : InteriorMetric W D) {x₀ : ℂ} {r : ℝ} (hr : 0 < r) (hb : Metric.ball x₀ r ⊆ W) :
    ∃ ρ > 0, ρ ≤ r ∧ ∀ x ∈ Metric.ball x₀ ρ, ∀ y ∈ Metric.ball x₀ ρ, ∀ M, D x y < M →
      ∃ p : C(ℝ, ℂ), p 0 = x ∧ p 1 = y ∧ (∀ t ∈ Icc (0 : ℝ) 1, p t ∈ Metric.ball x₀ r) ∧ length D p 0 1 < M := by
  have hT := isTri_of_interior h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hx₀ : x₀ ∈ W := hb (Metric.mem_ball_self hr)
  obtain ⟨δ, hδ, hδs⟩ := h6 x₀ hx₀ r hr
  have hc : ContinuousAt (fun p : ℂ × ℂ => D p.1 p.2) (x₀, x₀) := h5.continuousAt
    (prod_mem_nhds (mem_of_superset (Metric.ball_mem_nhds _ hr) hb) (mem_of_superset (Metric.ball_mem_nhds _ hr) hb))
  have h0 : ∀ᶠ p in 𝓝 (x₀, x₀), D p.1 p.2 < ENNReal.ofReal (δ / 2) := hc.eventually_lt_const (by
    simp only [h1 x₀ hx₀]; exact ENNReal.ofReal_pos.2 (half_pos hδ))
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.1 h0
  have hin : ∀ x ∈ Metric.ball x₀ (min ρ r), ∀ y ∈ Metric.ball x₀ (min ρ r), D x y < ENNReal.ofReal (δ / 2) := fun x hx y hy =>
    hρs (x, y) (by
      rw [← ball_prod_same]
      exact ⟨Metric.ball_subset_ball (min_le_left _ _) hx, Metric.ball_subset_ball (min_le_left _ _) hy⟩)
  refine ⟨min ρ r, lt_min hρ hr, min_le_right _ _, fun x hx y hy M hM => ?_⟩
  have hxW := hb (Metric.ball_subset_ball (min_le_right _ _) hx)
  have hyW := hb (Metric.ball_subset_ball (min_le_right _ _) hy)
  have hlt : D x y < min M (ENNReal.ofReal (δ / 2)) := lt_min hM (hin x hx y hy)
  rw [h7 x hxW y hyW] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨p, p0, p1, hp⟩ := hlt
  refine ⟨p.1, p0, p1, fun t ht => ?_, hp.trans_le (min_le_left _ _)⟩
  have hpt := p.2 t ht
  rw [Metric.mem_ball, dist_comm]
  refine hδs _ hpt ?_
  have a1 : D x (p.1 t) ≤ length D p.1 0 1 := by
    rw [← length_add hT ht.1 ht.2 p.2, ← p0]
    exact (le_length D p.1 ht.1).trans le_self_add
  calc D x₀ (p.1 t) ≤ D x₀ x + D x (p.1 t) := h4 _ hx₀ _ hxW _ hpt
    _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
      ENNReal.add_lt_add (hin _ (Metric.mem_ball_self (lt_min hρ hr)) _ hx) (a1.trans_lt (hp.trans_le (min_le_right _ _)))
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

/-- **From lengths to distances**, for a conformal map. -/
theorem pt_of_len {C U : Window} {D D' : ℂ → ℂ → ℝ≥0∞} (h : InteriorMetric (points C) D) (h' : InteriorMetric (points U) D')
    {φ : ℂ → ℂ} (hφ : Conf φ C U) {z : ℂ} (hz : z ∈ points C) {e : ℝ}
    (H : Near (length D) (fun p a b => length D' (φ ∘ p) a b) z e) : Near (Pt D) (fun p a b => Pt D' (φ ∘ p) a b) z e := by
  refine near_pt (D' := fun x y => D' (φ x) (φ y)).2 fun ε hε => ?_
  obtain ⟨ρ₁, hρ₁, H1⟩ := H ε hε
  obtain ⟨σ, hσ, hσs⟩ := Metric.isOpen_iff.1 C.isOpen z hz
  set r := min ρ₁ σ
  have hr : 0 < r := lt_min hρ₁ hσ
  have hrC : Metric.ball z r ⊆ points C := (Metric.ball_subset_ball (min_le_right _ _)).trans hσs
  have hrρ : Metric.ball z r ⊆ Metric.ball z ρ₁ := Metric.ball_subset_ball (min_le_left _ _)
  obtain ⟨ρ₂, hρ₂, hρ₂r, K⟩ := confine h hr hrC
  have ho := SmallGammaGeodesics.CC.isOpen_image_conf Metric.isOpen_ball (hφ.diff.mono hrC) (hφ.inj.mono hrC)
  obtain ⟨r', hr', hr's⟩ := Metric.isOpen_iff.1 ho (φ z) (mem_image_of_mem _ (Metric.mem_ball_self hr))
  obtain ⟨ρ₃, hρ₃, -, K'⟩ := confine h' hr' (hr's.trans ((image_mono hrC).trans hφ.maps.image_subset))
  have hca : ContinuousAt φ z := hφ.diff.continuousOn.continuousAt (C.isOpen.mem_nhds hz)
  obtain ⟨ρ₄, hρ₄, hρ₄s⟩ := Metric.mem_nhds_iff.1 (hca.preimage_mem_nhds (Metric.ball_mem_nhds _ hρ₃))
  refine ⟨min ρ₂ ρ₄, lt_min hρ₂ hρ₄, fun x hx y hy => ⟨?_, ?_⟩⟩
  · by_contra hlt
    obtain ⟨q, q0, q1, hq, hql⟩ := K' _ (hρ₄s (Metric.ball_subset_ball (min_le_right _ _) hx)) _
      (hρ₄s (Metric.ball_subset_ball (min_le_right _ _) hy)) _ (not_le.1 hlt)
    set ψ := Function.invFunOn φ (Metric.ball z r)
    have hψ : ∀ w ∈ Metric.ball z r, ψ (φ w) = w := fun w hw => (hφ.inj.mono hrC).leftInvOn_invFunOn hw
    have hψc : ContinuousOn ψ (φ '' Metric.ball z r) :=
      SmallGammaGeodesics.CC.continuousOn_leftInv Metric.isOpen_ball (hφ.diff.mono hrC) (hφ.inj.mono hrC) hψ
    have hqi : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ φ '' Metric.ball z r := fun t ht => hr's (hq t ht)
    have hψm : ∀ t ∈ Icc (0 : ℝ) 1, ψ (q t) ∈ Metric.ball z r := fun t ht => by
      obtain ⟨w, hw, e⟩ := hqi t ht; rw [← e, hψ w hw]; exact hw
    have hψr : ∀ t ∈ Icc (0 : ℝ) 1, φ (ψ (q t)) = q t := fun t ht => by
      obtain ⟨w, hw, e⟩ := hqi t ht; rw [← e, hψ w hw]
    have h1 : ex (e - ε) * length D (fun t => ψ (q t)) 0 1 ≤ length D' (φ ∘ fun t => ψ (q t)) 0 1 := (H1 (fun t => ψ (q t)) 0 1 zero_le_one (hψc.comp q.continuous.continuousOn hqi) fun t ht => hrρ (hψm t ht)).1
    have h2 : length D' (φ ∘ fun t => ψ (q t)) 0 1 = length D' q 0 1 := length_congr fun s hs t ht _ => by
      simp only [Function.comp, hψr s hs, hψr t ht]
    have h3 := le_length D (fun t => ψ (q t)) (zero_le_one (α := ℝ))
    have ex2 : ∀ w ∈ Metric.ball z (min ρ₂ ρ₄), ψ (φ w) = w := fun w hw =>
      hψ w (Metric.ball_subset_ball ((min_le_left _ _).trans hρ₂r) hw)
    simp only [q0, q1, ex2 x hx, ex2 y hy] at h3
    rw [h2] at h1
    exact absurd (((mul_le_mul_right h3 _).trans h1).trans_lt hql) (lt_irrefl _)
  · by_contra hlt
    have hlt := not_le.1 hlt
    have h1 : D x y < ex (-(e + ε)) * D' (φ x) (φ y) := by
      by_contra hn
      have := mul_le_mul_right (not_lt.1 hn) (ex (e + ε))
      rw [ex_mul_neg] at this
      exact absurd hlt (not_lt.2 this)
    obtain ⟨p, p0, p1, hp, hpl⟩ := K x (Metric.ball_subset_ball (min_le_left _ _) hx) y (Metric.ball_subset_ball (min_le_left _ _) hy) _ h1
    have h2 := (H1 p 0 1 zero_le_one p.continuous.continuousOn fun t ht => hrρ (hp t ht)).2
    have h3 := le_length D' (φ ∘ p) (zero_le_one (α := ℝ))
    simp only [Function.comp, p0, p1] at h3
    exact absurd ((h3.trans h2).trans_lt (lt_ex hpl)) (lt_irrefl _)

end CriticalFK.P126
