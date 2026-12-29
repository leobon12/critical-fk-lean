import CriticalFK.P215Arcs
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N15_3G1Cut
import Mathlib.Topology.MetricSpace.Thickening

/-! Uniform protection of a compact set under ordered curve approximation.
The perturbation radius is chosen before the winding point and the integer. -/
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P215
open IGBlueprint.Lib

/-- A Fréchet bound gives one-sided trace proximity. -/
theorem trace_near_of_fd {a b : Curve} {δ : ℝ} (h : a.fd b < δ) :
    ∀ y ∈ b.trace, ∃ x ∈ a.trace, sdist x y < δ := by
  have h' : dist (Curve.ofRaw a.rep) b < δ := by
    rw [N17_2Chart.ofRaw_rep, CurveBorel.dist_eq_fd]
    exact h
  obtain ⟨g, hg, hd⟩ := CurveBorel.exists_close a.rep b δ h'
  rw [← hg, N15_3G1Cut.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  refine ⟨a.rep u, ?_, hd u⟩
  rw [N15_3G1Cut.trace_eq_range]
  exact mem_range_self u

/-- Arbitrarily thin prescribed open neighborhoods follow from Fréchet
proximity to a fixed compact trace. -/
theorem trace_subset_of_fd {a : Curve} {N : Region}
    (hN : IsOpen N) (ha : a.trace ⊆ N) :
    ∃ δ > 0, ∀ b : Curve, a.fd b < δ → b.trace ⊆ N := by
  have hc : IsCompact a.trace := by
    rw [N15_3G1Cut.trace_eq_range]
    exact isCompact_range a.rep.continuous
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_thickening_subset_open hN ha
  refine ⟨δ, hδ, fun b hb y hy => hsub ?_⟩
  obtain ⟨x, hx, hxy⟩ := trace_near_of_fd hb y hy
  apply Metric.mem_thickening_iff.mpr
  refine ⟨x, hx, ?_⟩
  change sdist y x < δ
  rwa [CurveBorel.sdist_comm]

/-- The elementary argument-ratio calculation. It is pointwise in the
protected point, and makes no choice of winding number. -/
theorem rw_of_planar_close {p q : unitInterval → Sph} {w : ℂ} {n : ℤ}
    (hp : WindSwap.RW p w n) (hqc : Continuous q) (hq01 : q 0 = q 1)
    (hqp : ∀ u, q u ≠ pole)
    (hc : ∀ u, ‖value (q u) - value (p u)‖ < ‖value (p u) - w‖)
    (hpc : Continuous p) : WindSwap.RW q w n := by
  obtain ⟨h01, hpole, a, ha, hA, he⟩ := hp
  have hvp := WindSwap.continuous_value_comp hpc hpole
  have hvq := WindSwap.continuous_value_comp hqc hqp
  have hne : ∀ u, value (p u) - w ≠ 0 := fun u => (hA u).1
  let ρ : unitInterval → ℂ := fun u => (value (q u) - w) / (value (p u) - w)
  have hρ : ∀ u, 0 < (ρ u).re := by
    intro u
    have h1 : ρ u = 1 + (value (q u) - value (p u)) / (value (p u) - w) := by
      dsimp [ρ]; field_simp [hne u]; ring
    rw [h1, Complex.add_re, Complex.one_re]
    have h2 : ‖(value (q u) - value (p u)) / (value (p u) - w)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 (hne u))]
      exact hc u
    have := Complex.abs_re_le_norm ((value (q u) - value (p u)) / (value (p u) - w))
    linarith [neg_abs_le ((value (q u) - value (p u)) / (value (p u) - w)).re]
  have hρc : Continuous ρ := (hvq.sub continuous_const).div (hvp.sub continuous_const) hne
  let b : unitInterval → ℝ := fun u => a u + Complex.arg (ρ u)
  have hb : Continuous b := ha.add (continuous_iff_continuousAt.2 fun u =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hρ u)))).comp hρc.continuousAt)
  refine ⟨hq01, hqp, b, hb, fun u => ?_, ?_⟩
  · have hρ0 : ρ u ≠ 0 := fun h => by
      have := hρ u; rw [h, Complex.zero_re] at this; linarith
    have hq : value (q u) - w = ρ u * (value (p u) - w) := by
      dsimp [ρ]; field_simp [hne u]
    refine ⟨by rw [hq]; exact mul_ne_zero hρ0 (hne u), ?_⟩
    have e1 := Complex.norm_mul_exp_arg_mul_I (ρ u)
    have e2 := (hA u).2
    rw [hq]
    calc ρ u * (value (p u) - w) =
          ((‖ρ u‖ : ℝ) * Complex.exp ((Complex.arg (ρ u) : ℂ) * Complex.I)) *
          ((‖value (p u) - w‖ : ℝ) * cis (a u)) := by rw [e1, ← e2]
      _ = _ := by
        simp only [b, cis, norm_mul, Complex.ofReal_mul, Complex.ofReal_add,
          add_mul, Complex.exp_add]
        ring
  · have h1 : ρ 1 = ρ 0 := by dsimp [ρ]; rw [h01, hq01]
    dsimp [b]
    rw [h1]
    linarith

/-- A common positive planar clearance for all points of a protected compact
set. The parameter space of a raw curve is compact. -/
theorem planar_clearance {p : unitInterval → Sph} (hpc : Continuous p)
    (hp : ∀ u, p u ≠ pole) {Z : Set ℂ} (hZ : IsCompact Z)
    (hd : ∀ u z, z ∈ Z → pt z ≠ p u) :
    ∃ r > 0, ∀ u z, z ∈ Z → r ≤ ‖value (p u) - z‖ := by
  have hv := WindSwap.continuous_value_comp hpc hp
  have hdis : Disjoint (range (fun u => value (p u))) Z := by
    rw [Set.disjoint_left]
    rintro z ⟨u, rfl⟩ hz
    apply hd u _ hz
    generalize he : p u = x at hp ⊢
    cases x using OnePoint.rec with
    | infty => exact (hp u he).elim
    | coe w => simp only [he]; rfl
  obtain ⟨r, hr, hsep⟩ := hdis.exists_thickenings (isCompact_range hv) hZ.isClosed
  refine ⟨r, hr, fun u z hz => ?_⟩
  by_contra hn
  apply Set.disjoint_left.mp hsep
    (Metric.self_subset_thickening hr _ (mem_range_self u))
  apply Metric.mem_thickening_iff.mpr
  exact ⟨z, hz, by simpa only [dist_eq_norm] using not_le.mp hn⟩

/-- The radius works simultaneously for every protected point and every
winding integer, and preserves both directions of the winding predicate. -/
theorem winding_compact_stability {a : Curve} (ha : a.start = a.finish)
    (hp : pole ∉ a.trace) {Z : Set ℂ} (hZ : IsCompact Z)
    (hd : Disjoint (pt '' Z) a.trace) :
    ∃ δ > 0, ∀ b : Curve, a.fd b < δ → b.start = b.finish →
      ∀ z ∈ Z, ∀ n : ℤ, a.winds z n ↔ b.winds z n := by
  have hp' : ∀ u, a.rep u ≠ pole := fun u he => hp (by
    rw [N15_3G1Cut.trace_eq_range]; exact ⟨u, he⟩)
  obtain ⟨r, hr, hsep⟩ := planar_clearance a.rep.continuous hp' hZ
    (fun u z hz he => Set.disjoint_left.mp hd ⟨z, hz, rfl⟩ (by
      rw [he, N15_3G1Cut.trace_eq_range]; exact mem_range_self u))
  have hK : IsCompact (range a.rep) := isCompact_range a.rep.continuous
  have hu := hK.uniformContinuousAt_of_continuousAt value
    (fun x ⟨u, hu⟩ => WindSwap.continuousAt_value (hu ▸ hp' u))
    (Metric.dist_mem_uniformity (show 0 < r / 3 by positivity))
  obtain ⟨d, hd0, hdu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨e, he0, heu⟩ := trace_subset_of_fd (isOpen_compl_singleton (x := pole))
    (show a.trace ⊆ {pole}ᶜ from fun _ hx he => hp (he ▸ hx))
  refine ⟨min d e, lt_min hd0 he0, fun b hb hb01 z hz n => ?_⟩
  have hbp : pole ∉ b.trace := fun h => heu b (hb.trans_le (min_le_right _ _)) h rfl
  have hb' : dist (Curve.ofRaw a.rep) b < d := by
    rw [N17_2Chart.ofRaw_rep, CurveBorel.dist_eq_fd]
    exact hb.trans_le (min_le_left _ _)
  obtain ⟨q, hq, hclose⟩ := CurveBorel.exists_close a.rep b d hb'
  have hqp : ∀ u, q u ≠ pole := fun u he => hbp (by
    rw [← hq, N15_3G1Cut.trace_ofRaw]; exact ⟨u, he⟩)
  have hq01 : q 0 = q 1 := by
    rw [← N4_3Rep.start_ofRaw q, ← N4_3Rep.finish_ofRaw q, hq]
    exact hb01
  have ha01 : a.rep 0 = a.rep 1 := by
    rw [← N4_3Rep.start_ofRaw a.rep, ← N4_3Rep.finish_ofRaw a.rep,
      N17_2Chart.ofRaw_rep]
    exact ha
  have hv : ∀ u, ‖value (q u) - value (a.rep u)‖ < r / 3 := by
    intro u
    have h := hdu (show dist (a.rep u) (q u) < d from hclose u) (mem_range_self u)
    change dist (value (a.rep u)) (value (q u)) < r / 3 at h
    rwa [dist_eq_norm, norm_sub_rev] at h
  have hbwind : b.winds z n ↔ WindSwap.RW q z n := by
    rw [WindSwap.winds_iff, ← hq]
    have hm := N17_2Rev.matchCost_rep_ofRaw q
    exact ⟨WindSwap.rw_of_matchCost hm,
      WindSwap.rw_of_matchCost (by rw [matchCost_comm]; exact hm)⟩
  rw [WindSwap.winds_iff, hbwind]
  constructor
  · intro hw
    exact rw_of_planar_close hw q.continuous hq01 hqp
      (fun u => (hv u).trans_le (by linarith [hsep u z hz])) a.rep.continuous
  · intro hw
    apply rw_of_planar_close hw a.rep.continuous ha01 hp' _ q.continuous
    intro u
    have htri := norm_add_le (value (a.rep u) - value (q u)) (value (q u) - z)
    rw [sub_add_sub_cancel] at htri
    rw [norm_sub_rev (value (a.rep u)) (value (q u))] at htri ⊢
    linarith [hv u, hsep u z hz]

end CriticalFK.P215
