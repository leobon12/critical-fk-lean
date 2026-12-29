import CriticalFK.P03EssentialMinimum
import Mathlib.Topology.Subpath

/-! Cutting a constant-speed shortest essential loop at a repeated point. -/
noncomputable section
open Set Filter Topology unitInterval
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry QuantumZipper.CA.Topo
namespace CriticalFK.P03

theorem path_curveLength_le_of_lipschitz
    {X : Type*} [MetricSpace X] {x y : X} (γ : Path x y) {C : ℝ≥0}
    (hC : LipschitzWith C γ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    curveLength γ.extend a b ≤ ENNReal.ofReal ((C : ℝ) * (b - a)) := by
  have hlip : LipschitzOnWith C γ.extend (Icc a b) := by
    intro s hs t ht
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hs.1, hs.2.trans hb⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans hb⟩
    rw [Path.extend_apply γ hsI, Path.extend_apply γ htI]
    exact hC ⟨s, hsI⟩ ⟨t, htI⟩
  have hv := hlip.comp_eVariationOn_le (g := id) (fun _ h => h)
  rw [eVariationOn_id_Icc] at hv
  exact hv.trans_eq (by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (ENNReal.ofReal_mul (p := (C : ℝ)) (q := b - a) C.property).symm)

theorem pathLength_subpath_of_le {X : Type*} [PseudoEMetricSpace X]
    {x y : X} (γ : Path x y) (s t : I) (hst : s ≤ t) :
    pathLength (γ.subpath s t) = curveLength γ.extend s t := by
  let a : ℝ → ℝ := fun u => (1-u)*s+u*t
  have ha (u : I) : a u ∈ Icc (0 : ℝ) 1 := (Icc.convexComb s t u).2
  unfold pathLength
  rw [curveLength_congr (Q := γ.extend ∘ a) (fun u hu => by
    rw [Path.extend_apply _ hu]
    change γ (Icc.convexComb s t ⟨u, hu⟩) = γ.extend (a u)
    exact (Path.extend_apply γ (ha ⟨u, hu⟩)).symm)]
  rw [curveLength_comp_of_continuousOn_monotoneOn _ zero_le_one (by fun_prop)
    (fun u _ v _ huv => by dsimp [a]; nlinarith [show (s : ℝ) ≤ t from hst])]
  simp [a]

theorem essentialLoop_of_log_jump {X : Type*} [TopologicalSpace X]
    {K : Set X} (f : C(X, ℂ)) (c : C(I, X)) (hcK : range c ⊆ K)
    (hc : c 0 = c 1) (L : C(I, ℂ)) (hL : ∀ t, Complex.exp (L t) = f (c t))
    (hjump : L 1 ≠ L 0) : EssentialLoop K f c := by
  have hne : ∀ t, (f.comp c) t ≠ 0 := fun t => hL t ▸ Complex.exp_ne_zero _
  refine ⟨hcK, hc, hne, ?_⟩
  intro hz
  have he := loopDeg_eq_of_lift (f.comp c) hne (congrArg f hc) L.continuous hL
  rw [hz, Int.cast_zero, zero_mul] at he
  exact hjump (sub_eq_zero.mp he)

theorem injective_Iio_of_shortest_essential
    {X : Type*} [MetricSpace X] {K : Set X} (f : C(X, ℂ))
    {x : X} (c : Path x x) (hc : EssentialLoop K f c.toContinuousMap)
    (hcfin : pathLength c < ∞)
    (hmin : ∀ q : C(I, X), EssentialLoop K f q →
      pathLength c ≤ eVariationOn q univ)
    (hlip : LipschitzWith (pathLength c).toNNReal c) :
    InjOn c (Iio (1 : I)) := by
  have hLpos : 0 < (pathLength c).toReal := ENNReal.toReal_pos
    (by rw [PositiveQMetric.pathLength_eq_variation_univ]; exact (essentialLoop_length_pos hc).ne')
    hcfin.ne
  obtain ⟨L, hL⟩ := exists_lift_exp (f.comp c.toContinuousMap) hc.2.2.choose
  have hjump : L 1 ≠ L 0 := by
    intro he
    apply hc.2.2.choose_spec
    exact loopDeg_unique _ _ (congrArg f hc.2.1) L.continuous hL (by simp [he])
  have hsubK (s t : I) : range (c.subpath s t) ⊆ K := by
    rw [Path.range_subpath]
    exact (image_subset_range _ _).trans hc.1
  have hshort (s t : I) (hst : s < t) (ht : t < 1) (he : c s = c t) : False := by
    have hstR : (s : ℝ) < t := hst
    have htR : (t : ℝ) < 1 := ht
    by_cases heL : L s = L t
    · let α : Path x (c s) := (c.subpath 0 s).cast c.source.symm rfl
      let β : Path (c s) x := (c.subpath t 1).cast he c.target.symm
      let q := α.trans β
      let l : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
      let lα := l.subpath 0 s
      let lβ : Path (L s) (L 1) := (l.subpath t 1).cast heL rfl
      let Q := lα.trans lβ
      have hQ : ∀ u, Complex.exp (Q u) = f (q u) := by
        intro u
        simp only [Q, q, Path.trans_apply]
        split_ifs <;> exact hL _
      have hq : EssentialLoop K f q.toContinuousMap := essentialLoop_of_log_jump f _
        (by change range (α.trans β) ⊆ K
            rw [Path.trans_range]
            exact union_subset (hsubK 0 s) (hsubK t 1))
        (q.source.trans q.target.symm) Q.toContinuousMap hQ
        (by change Q 1 ≠ Q 0
            simpa only [Path.target, Path.source] using hjump)
      have hbound := hmin _ hq
      change pathLength c ≤ eVariationOn q univ at hbound
      rw [← PositiveQMetric.pathLength_eq_variation_univ q, pathLength_trans] at hbound
      have hα : pathLength α = curveLength c.extend 0 s :=
        pathLength_subpath_of_le c 0 s bot_le
      have hβ : pathLength β = curveLength c.extend t 1 :=
        pathLength_subpath_of_le c t 1 le_top
      rw [hα, hβ] at hbound
      have hsum := add_le_add
        (path_curveLength_le_of_lipschitz c hlip (a := 0) (b := s) le_rfl s.2.2)
        (path_curveLength_le_of_lipschitz c hlip (a := t) (b := 1) t.2.1 le_rfl)
      have heq : ENNReal.ofReal ((pathLength c).toReal * ((s : ℝ) - 0)) +
          ENNReal.ofReal ((pathLength c).toReal * (1 - (t : ℝ))) =
          ENNReal.ofReal ((pathLength c).toReal * ((s : ℝ) + (1 - t))) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hLpos.le (by simpa using s.2.1))
          (mul_nonneg hLpos.le (sub_nonneg.mpr t.2.2))]
        congr 1
        ring
      change _ ≤ ENNReal.ofReal ((pathLength c).toReal * ((s : ℝ) - 0)) +
        ENNReal.ofReal ((pathLength c).toReal * (1 - (t : ℝ))) at hsum
      rw [heq] at hsum
      have hlt : ENNReal.ofReal ((pathLength c).toReal * ((s : ℝ) + (1 - t))) <
          pathLength c := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hcfin.ne]
        apply (ENNReal.ofReal_lt_ofReal_iff hLpos).mpr
        nlinarith
      exact (not_lt_of_ge hbound) (hsum.trans_lt hlt)
    · let q := c.subpath s t
      let Q : C(I, ℂ) := ⟨fun u => L (Icc.convexComb s t u), by fun_prop⟩
      have hq : EssentialLoop K f q.toContinuousMap := essentialLoop_of_log_jump f _
        (hsubK s t) (q.source.trans (he.trans q.target.symm)) Q (fun u => hL _)
        (by simpa only [Q, ContinuousMap.coe_mk, Icc.convexComb_zero, Icc.convexComb_one]
          using Ne.symm heL)
      have hbound := hmin _ hq
      change pathLength c ≤ eVariationOn q univ at hbound
      rw [← PositiveQMetric.pathLength_eq_variation_univ q,
        pathLength_subpath_of_le c s t hst.le] at hbound
      have hle := path_curveLength_le_of_lipschitz c hlip s.2.1 t.2.2
      have hlt : ENNReal.ofReal ((pathLength c).toReal * ((t : ℝ) - s)) <
          pathLength c := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hcfin.ne]
        apply (ENNReal.ofReal_lt_ofReal_iff hLpos).mpr
        nlinarith [s.2.1]
      exact (not_lt_of_ge hbound) (hle.trans_lt hlt)
  intro s hs t ht he
  rcases lt_trichotomy s t with hst | hst | hts
  · exact (hshort s t hst ht he).elim
  · exact hst
  · exact (hshort t s hts hs he.symm).elim

end CriticalFK.P03
