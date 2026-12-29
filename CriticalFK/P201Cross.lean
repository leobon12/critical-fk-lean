import CriticalFK.P201Disj
import CriticalFK.P201Near

/-! P201: a cell of a layer with a constant boundary value crosses a half-annulus with a small
probability. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore)
open IGBlueprint.Lib.N6_6Region (closed_cases)
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

/-- A cell with a point near to `x` and a point far from `x`. -/
def Cross (D : Set ℂ) (x : ℂ) (ρ R : ℝ) : Prop :=
  ∃ u ∈ D, ∃ v ∈ connectedComponentIn D u, dist u x < ρ ∧ R < dist v x

/-- A cell with points near to `1` and to `-1`. -/
def NB (D : Set ℂ) (h : ℝ) : Prop :=
  ∃ u ∈ D, ∃ v ∈ connectedComponentIn D u, dist u 1 < h ∧ dist v (-1) < h

/-- A half-disc at a boundary point which the line does not meet lies on the side of this point. -/
theorem near_side {l r : ℝ} {i : Ix} {c : Curve} (hi : c ∈ oks l r i) {s : Side} {X : ℝ} (hX : 0 < s.sign * X)
    {h : ℝ} (hn : c ∉ N10_6.nearPoint X h) {u : ℂ} (hu : u ∈ V (kd l r i c)) (hd : dist u X < h) : i.1 = s := by
  by_contra hne
  have h0 : 0 < h := dist_nonneg.trans_lt hd
  have hp := hi.1.1
  have hs : (pk l r i.1 i.2 c).side = i.1 := hi.1.2.1
  rw [V_kd hi] at hu
  set p := pk l r i.1 i.2 c with hpd
  have hoff : ∀ q : ℂ, dist q X < h → IGBlueprint.pt q ∉ c.trace := fun q hq hc =>
    hn ⟨q, hc, by rw [← dist_eq_norm]; exact hq.le⟩
  -- the half-disc lies in the pocket
  have hsub : ball (X : ℂ) h ∩ H ⊆ points p.dom := by
    obtain ⟨z, hz, e⟩ := hp.2.2.2.1
    have huH := N9_8.dom_subset hp hu
    have h1 : points p.dom = connectedComponentIn (H \ c.finiteTrace) u := by
      rw [e] at hu ⊢; exact connectedComponentIn_eq hu
    rw [h1]
    refine IsPreconnected.subset_connectedComponentIn ?_ ⟨mem_ball.2 hd, huH.1⟩ fun q hq => ⟨hq.2, ?_⟩
    · exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    · exact hoff q hq.1
  have hcl : IGBlueprint.pt X ∈ closure (onSphere p.dom) := by
    have h2 : (X : ℂ) ∈ closure (ball (X : ℂ) h ∩ H) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set δ := min (ε / 2) (h / 2) with hδ
      have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
      have e : dist (X : ℂ) (X + δ * Complex.I) = δ := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hδ0]
      refine ⟨X + δ * Complex.I, ⟨mem_ball.2 ?_, show 0 < (X + δ * Complex.I : ℂ).im by simpa⟩, ?_⟩
      · rw [dist_comm, e]; linarith [min_le_right (ε / 2) (h / 2)]
      · rw [e]; linarith [min_le_left (ε / 2) (h / 2)]
    have h3 := mem_closure_image OnePoint.continuous_coe.continuousAt h2
    exact closure_mono (image_mono hsub) h3
  have hray : IGBlueprint.pt X ∈ s.physicalRay := ⟨X, hX, rfl⟩
  rcases closed_cases hp hcl with h1 | h1 | ⟨t, -, h1⟩
  · exact MoT.S12G.shore_not_half (subset_closure hray : _ ∈ shore s) (N6_6Region.dom_in hp h1).1
  · have h2 := hp.2.2.2.2.2.1 h1
    rw [hs] at h2
    have h3 : s = i.1.opp := by
      revert hne; cases s <;> cases i.1 <;> simp [Side.opp]
    exact ray_opp h2 (subset_closure (h3 ▸ hray))
  · exact hoff X (by rw [dist_self]; exact h0) (h1 ▸ N9_8.run_mem_trace c t)

theorem nb_sub {T : Tr} {B : ℝ} {p : Ps} {τ : Nd → Ty} (h : T.Ok B) {l r : ℝ}
    (hS : ¬ p.Leaf (τ [])) (hk : ∀ i, (T.S []).kid i = kd l r i) (ho : ∀ i, (T.S []).ok i = oks l r i)
    {ω : Om} {e : ℝ} (hω : NB (T.rg (Typed.Nf p τ 0) ω) e) :
    ω [] ∈ N10_6.nearPoint 1 (e * |(1 : ℝ)|) ∪ N10_6.nearPoint (-1) (e * |(-1 : ℝ)|) := by
  by_contra hcon
  rw [abs_neg, abs_one, mul_one] at hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨u, hu, v, hv, hu1, hv1⟩ := hω
  obtain ⟨ν, hν, hzν⟩ := h.mem_cl hu
  rw [Tr.cl_eq hν] at hzν
  rw [cc_rg h hν hzν] at hv
  rcases List.eq_nil_or_concat ν with rfl | ⟨κ, i, rfl⟩
  · exact hS (Typed.mem_nf.1 hν.1.2)
  rw [List.concat_eq_append] at hν hzν hv
  have o1 : T.on u [i] ω := on_sub h ⟨hν.2, hzν⟩
  have o2 : T.on v [i] ω := on_sub h ⟨hν.2, hv⟩
  have hok : ω [] ∈ oks l r i := by rw [← ho]; exact o1.1.2
  have e1 : T.ch [i] ω = kd l r i (ω []) := by rw [← hk]; rfl
  have g1 := near_side hok (s := .right) (X := 1) (by simp [Side.sign]) hcon.1 (e1 ▸ o1.2)
    (by rw [Complex.ofReal_one]; exact hu1)
  have g2 := near_side hok (s := .left) (X := -1) (by simp [Side.sign]) hcon.2 (e1 ▸ o2.2)
    (by rw [Complex.ofReal_neg, Complex.ofReal_one]; exact hv1)
  rw [g1] at g2; exact absurd g2 (by simp)

theorem Mb.comp {Ψ Φ : Sph ≃ₜ Sph} {ψ φ : ℂ → ℂ} (h1 : Mb Ψ ψ) (h2 : Mb Φ φ) : Mb (Φ.trans Ψ) (ψ ∘ φ) :=
  ⟨Lib.N9_5Fin.comp_bij h1.conf h2.conf, fun z hz => by
    show Ψ (Φ (IGBlueprint.pt z)) = _
    rw [h2.coe z hz, h1.coe _ (h2.conf.2.mapsTo hz)]; rfl⟩

/-- The Möbius map which sends the neighbourhood of `x` to `1` and the outside of a large disc to `-1`. -/
theorem exists_mb (x : ℝ) {s : ℝ} (hs : 0 < s) : ∃ (Ψ : Sph ≃ₜ Sph) (ψ : ℂ → ℂ), Mb Ψ ψ ∧
    ∀ z, ψ z = 2 * s * (-(z - x - s)⁻¹) - 1 := by
  refine ⟨_, _, ((mb_aff (2 * s) (-1) (by positivity)).comp mb_ex).comp (mb_aff 1 (-x - s) one_pos), fun z => ?_⟩
  show ((2 * s : ℝ) : ℂ) * (-(((1 : ℝ) : ℂ) * z + ((-x - s : ℝ) : ℂ))⁻¹) + ((-1 : ℝ) : ℂ) = _
  push_cast
  rw [show (1 * z + (-x - s) : ℂ) = z - x - s by ring]; ring

/-- The readings of a crossing. -/
theorem cross_iff {s : ℕ → ℂ} (hs : Dq s) {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (x : ℂ) (ρ R : ℝ) :
    Cross D x ρ R ↔ ∃ i j, (dist (s i) x < ρ ∧ R < dist (s j) x) ∧ s j ∈ connectedComponentIn D (s i) := by
  constructor
  · rintro ⟨u, hu, v, hv, h1, h2⟩
    have hC : IsOpen (connectedComponentIn D u) := hD.connectedComponentIn
    have hCH := (connectedComponentIn_subset D u).trans hDH
    obtain ⟨i, hi1, hi2⟩ := hs.dense (connectedComponentIn D u ∩ ball x ρ) (hC.inter isOpen_ball)
      (inter_subset_left.trans hCH) ⟨u, mem_connectedComponentIn hu, h1⟩
    obtain ⟨j, hj1, hj2⟩ := hs.dense (connectedComponentIn D u ∩ {v | R < dist v x})
      (hC.inter (isOpen_lt continuous_const (continuous_id.dist continuous_const)))
      (inter_subset_left.trans hCH) ⟨v, hv, h2⟩
    exact ⟨i, j, ⟨hi2, hj2⟩, by rwa [← connectedComponentIn_eq hi1]⟩
  · rintro ⟨i, j, ⟨h1, h2⟩, h3⟩
    exact ⟨s i, connectedComponentIn_nonempty_iff.1 ⟨_, h3⟩, s j, h3, h1, h2⟩

section
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {a b : ℝ} {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ}
  {Ω' : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {D' : Ω' → Set ℂ} {m' : Ω' → ℂ → ℝ}

/-- From crossings to cells near `1` and `-1`. -/
theorem cross_le (hR : Rgn P a b D m) (hR' : Rgn P' a b D' m') (ha : 0 < a) (hb : 0 < b)
    (hab : 2 * lm4 ≤ a + b) (x : ℝ) {ρ R : ℝ} (hρ : 0 < ρ) (h4 : 4 * ρ ≤ R) :
    P {ω | Cross (D ω) x ρ R} ≤ P' {ω | NB (D' ω) (4 * √(ρ / R))} := by
  have hR0 : 0 < R := by linarith
  obtain ⟨s, hs, -⟩ := exists_dq I_mem_H
  set t := √(ρ * R) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have htt : t * t = ρ * R := Real.mul_self_sqrt (by positivity)
  have e0 : √(ρ / R) = ρ / t := by
    rw [eq_div_iff ht0.ne', ht, ← Real.sqrt_mul (by positivity), show ρ / R * (ρ * R) = ρ ^ 2 by field_simp,
      Real.sqrt_sq hρ.le]
  have e1 : ρ / t = t / R := by rw [div_eq_div_iff ht0.ne' hR0.ne', htt]
  have g1 : 2 * ρ ≤ t := by nlinarith
  have g2 : 2 * t ≤ R := by nlinarith
  obtain ⟨Ψ, ψ, hΨ, hψ⟩ := exists_mb x ht0
  let S : Set Reading := ⋃ (i : ℕ) (j : ℕ), ({_r | dist (s i) (x : ℂ) < ρ ∧ R < dist (s j) (x : ℂ)} ∩ {r | r.1 i j})
  have hS : MeasurableSet S := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (MeasurableSet.const _).inter (meas_r1 i j)
  have h := read_mb hR hR' ha hb hab hΨ hs.mem (v := 0) hS
  have e2 : {ω | Cross (D ω) x ρ R} = {ω | Cd s 0 (D ω) (m ω) ∈ S} := by
    ext ω
    rw [mem_ofPred_eq, cross_iff hs (hR.op ω) (hR.sub ω)]
    simp only [S, mem_iUnion]; rfl
  rw [e2, h]
  refine measure_mono fun ω hω => ?_
  simp only [S, mem_ofPred_eq, mem_iUnion] at hω
  obtain ⟨i, j, ⟨h1, h2⟩, h3⟩ := hω
  have h3 : ψ (s j) ∈ connectedComponentIn (D' ω) (ψ (s i)) := h3
  refine ⟨ψ (s i), connectedComponentIn_nonempty_iff.1 ⟨_, h3⟩, ψ (s j), h3, ?_, ?_⟩
  · rw [dist_eq_norm] at h1
    set u := s i - x with hu
    have k1 : t - ρ < ‖u - t‖ := by
      have := norm_sub_norm_le (t : ℂ) u
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, norm_sub_rev (t : ℂ) u] at this
      linarith
    have k2 : u - t ≠ 0 := norm_pos_iff.1 (by linarith)
    have k3 : ψ (s i) - 1 = 2 * u * (-(u - t)⁻¹) := by rw [hψ, ← hu]; field_simp; ring
    rw [dist_eq_norm, k3, norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_two, ← div_eq_mul_inv, e0,
      div_lt_iff₀ (by linarith)]
    have : 2 * ρ ≤ 4 * (ρ / t) * (t - ρ) := by
      rw [show 4 * (ρ / t) * (t - ρ) = 4 * ρ * (t - ρ) / t by ring, le_div_iff₀ ht0]; nlinarith
    have : 4 * (ρ / t) * (t - ρ) ≤ 4 * (ρ / t) * ‖u - t‖ := by gcongr
    linarith
  · rw [dist_eq_norm] at h2
    set u := s j - x with hu
    have k1 : R - t < ‖u - t‖ := by
      have := norm_sub_norm_le u (t : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at this
      linarith
    have k2 : u - t ≠ 0 := norm_pos_iff.1 (by linarith)
    have k3 : ψ (s j) - -1 = 2 * t * (-(u - t)⁻¹) := by rw [hψ, ← hu]; ring
    rw [dist_eq_norm, k3, norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_two, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht0, ← div_eq_mul_inv, e0, e1, div_lt_iff₀ (by linarith)]
    have : 2 * t ≤ 4 * (t / R) * (R - t) := by
      rw [show 4 * (t / R) * (R - t) = 4 * t * (R - t) / R by ring, le_div_iff₀ hR0]; nlinarith
    have : 4 * (t / R) * (R - t) < 4 * (t / R) * ‖u - t‖ := by
      have : 0 < t / R := by positivity
      gcongr
    linarith

end
end CriticalFK.P201
