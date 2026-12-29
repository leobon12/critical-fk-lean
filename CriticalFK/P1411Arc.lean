import CriticalFK.P02CompactGeodesics
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Compact attainment from a strict exit bound. A path of `W` which starts at
`x` and is shorter than the exit distance of `K` stays in `K`; the minimizer in
the compact set `K` is therefore an internal geodesic of `W`. It is then
parametrized by arclength and extended by constants. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P1411
open LQGMetric.MetricGeometry

variable {X : Type*} [EMetricSpace X]

/-- An internal distance is at most the length of a piece of a curve. -/
theorem internal_le_curveLength {W : Set X} {P : ℝ → X} (hP : Continuous P)
    (hW : ∀ t, P t ∈ W) {a b : ℝ} (hab : a ≤ b) :
    internalEDist W (P a) (P b) ≤ curveLength P a b := by
  obtain ⟨p, hp, hr⟩ := exists_path_of_curve hab hP.continuousOn
  rw [← hp]
  refine internalEDist_le_pathLength p fun t => ?_
  obtain ⟨s, _, hs⟩ := hr (mem_range_self t)
  exact hs ▸ hW s

/-- Below the exit distance the constraint `K` costs nothing. -/
theorem internal_eq_of_exit {W K : Set X} (hKW : K ⊆ W) {x y : X}
    (hexit : internalEDist W x y < ⨅ q ∈ W \ K, internalEDist W x q) :
    internalEDist K x y = internalEDist W x y := by
  apply le_antisymm _ (internalEDist_anti hKW x y)
  apply le_of_forall_gt
  intro b hb
  obtain ⟨p, hp⟩ : ∃ p : {p : Path x y // ∀ t, p t ∈ W},
      pathLength p.1 < min b (⨅ q ∈ W \ K, internalEDist W x q) :=
    iInf_lt_iff.mp (lt_min hb hexit)
  have hK (t : unitInterval) : p.1 t ∈ K := by
    by_contra hn
    have h1 : internalEDist W x (p.1 t) ≤ pathLength p.1 := by
      have h := internal_le_curveLength (W := W) p.1.continuous_extend
        (fun s => p.2 _) t.2.1
      rw [Path.extend_zero, Path.extend_extends'] at h
      exact h.trans (curveLength_mono p.1.extend le_rfl t.2.2)
    have h2 : (⨅ q ∈ W \ K, internalEDist W x q) ≤ internalEDist W x (p.1 t) :=
      iInf₂_le _ ⟨p.2 t, hn⟩
    exact absurd (hp.trans_le (min_le_right _ _)) (not_lt.mpr (h2.trans h1))
  exact (internalEDist_le_pathLength p.1 hK).trans_lt (hp.trans_le (min_le_left _ _))

/-- Equality in the triangle inequality for a curve of speed at most one. -/
theorem unit_speed {W : Set X} {γ : ℝ → X} (hγ : LipschitzWith 1 γ)
    (hW : ∀ t, γ t ∈ W) {L : ℝ}
    (hL : internalEDist W (γ 0) (γ L) = ENNReal.ofReal L) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
    internalEDist W (γ s) (γ t) = ENNReal.ofReal (t - s) := by
  have hle {a b : ℝ} (hab : a ≤ b) :
      internalEDist W (γ a) (γ b) ≤ ENNReal.ofReal (b - a) := by
    refine (internal_le_curveLength hγ.continuous hW hab).trans ?_
    have hv := (hγ.lipschitzOnWith (s := Icc a b)).comp_eVariationOn_le
      (g := id) (s := Icc a b) (fun _ h => h)
    simpa only [curveLength, Function.comp_id, eVariationOn_id_Icc,
      ENNReal.coe_one, one_mul] using hv
  apply le_antisymm (hle hst)
  have htri : ENNReal.ofReal L ≤ ENNReal.ofReal s +
      (internalEDist W (γ s) (γ t) + ENNReal.ofReal (L - t)) := by
    rw [← hL]
    refine (internalEDist_triangle W _ (γ s) _).trans (add_le_add ?_ ?_)
    · simpa only [sub_zero] using hle hs
    · exact (internalEDist_triangle W _ (γ t) _).trans (add_le_add le_rfl (hle ht))
  have hfin : internalEDist W (γ s) (γ t) ≠ ∞ :=
    ((hle hst).trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_toReal hfin] at htri ⊢
  have h0 : 0 ≤ (internalEDist W (γ s) (γ t)).toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_add h0 (by linarith), ← ENNReal.ofReal_add hs (by linarith),
    ENNReal.ofReal_le_ofReal_iff (by linarith)] at htri
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem exists_arc {W K : Set X} (hK : IsCompact K) (hKW : K ⊆ W) {x y : X}
    (hpos : 0 < internalEDist W x y) (hfin : internalEDist W x y < ∞)
    (hexit : internalEDist W x y < ⨅ q ∈ W \ K, internalEDist W x q) :
    ∃ γ : C(ℝ, X), (∀ t, γ t ∈ K) ∧
      (∀ t ≤ 0, γ t = x) ∧ (∀ t, (internalEDist W x y).toReal ≤ t → γ t = y) ∧
      ∀ s ∈ Icc 0 (internalEDist W x y).toReal, ∀ t ∈ Icc 0 (internalEDist W x y).toReal,
        internalEDist W (γ s) (γ t) = ENNReal.ofReal |s - t| := by
  have heq := internal_eq_of_exit hKW hexit
  obtain ⟨p, hpK, hp⟩ := P02.exists_compact_minimizer hK (heq.symm ▸ hfin)
  rw [heq] at hp
  obtain ⟨q, -, hqr, hq⟩ := exists_lipschitz_path p (hp.symm ▸ hfin.ne)
  rw [hp] at hq
  have hqK (t : unitInterval) : q t ∈ K := by
    obtain ⟨s, hs⟩ := hqr (mem_range_self t)
    exact hs ▸ hpK s
  set L : ℝ := (internalEDist W x y).toReal with hLdef
  have hL : 0 < L := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hLof : ENNReal.ofReal L = internalEDist W x y := ENNReal.ofReal_toReal hfin.ne
  let g : ℝ → X := fun t => q.extend (t / L)
  have hg : LipschitzWith 1 g := by
    intro s t
    have h1 := hq (projIcc 0 1 zero_le_one (s / L)) (projIcc 0 1 zero_le_one (t / L))
    have h2 := (LipschitzWith.projIcc (zero_le_one' ℝ)) (s / L) (t / L)
    rw [ENNReal.coe_one, one_mul] at h2 ⊢
    refine h1.trans ((mul_le_mul' le_rfl h2).trans (le_of_eq ?_))
    rw [ENNReal.coe_toNNReal hfin.ne, ← hLof, edist_dist, edist_dist, Real.dist_eq,
      Real.dist_eq, ← sub_div, abs_div, abs_of_pos hL, ← ENNReal.ofReal_mul hL.le,
      mul_div_cancel₀ _ hL.ne']
  have hgK (t : ℝ) : g t ∈ K := hqK _
  have hg0 : ∀ t ≤ 0, g t = x := fun t ht =>
    q.extend_of_le_zero (div_nonpos_of_nonpos_of_nonneg ht hL.le)
  have hg1 : ∀ t, L ≤ t → g t = y := fun t ht =>
    q.extend_of_one_le ((one_le_div hL).mpr ht)
  have hend : internalEDist W (g 0) (g L) = ENNReal.ofReal L := by
    rw [hg0 0 le_rfl, hg1 L le_rfl, hLof]
  refine ⟨⟨g, hg.continuous⟩, hgK, hg0, hg1, fun s hs t ht => ?_⟩
  change internalEDist W (g s) (g t) = _
  rcases le_total s t with hst | hst
  · rw [unit_speed hg (fun t => hKW (hgK t)) hend hs.1 hst ht.2, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hst)]
  · rw [internalEDist_comm, unit_speed hg (fun t => hKW (hgK t)) hend ht.1 hst hs.2,
      abs_of_nonneg (sub_nonneg.mpr hst)]

end CriticalFK.P1411
