import PositiveQMetric.Appendix.A12Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Compact constraints admit shortest paths. Only local compactness is needed
for the subsequent local geodesic application; global properness is not used. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P02
open LQGMetric.MetricGeometry

theorem pathLength_le_speed {X : Type*} [EMetricSpace X] {x y : X}
    (p : Path x y) {c : ℝ≥0} (hc : LipschitzWith c p) : pathLength p ≤ c := by
  have h : LipschitzOnWith c p.extend (Icc (0 : ℝ) 1) := by
    intro s hs t ht
    simpa only [p.extend_apply hs, p.extend_apply ht, Subtype.edist_eq] using
      hc ⟨s, hs⟩ ⟨t, ht⟩
  have hv := h.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (fun _ h => h)
  simpa only [pathLength, curveLength, Function.comp_id, eVariationOn_id_Icc,
    sub_zero, ENNReal.ofReal_one, mul_one] using hv

theorem exists_compact_minimizer {X : Type*} [EMetricSpace X]
    {K : Set X} (hK : IsCompact K) {x y : X}
    (hfin : internalEDist K x y < ∞) :
    ∃ p : Path x y, (∀ t, p t ∈ K) ∧ pathLength p = internalEDist K x y := by
  let L := internalEDist K x y
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let c : ℕ → ℝ≥0∞ := fun n => L + ENNReal.ofReal (δ n)
  let A : ℕ → Set (unitInterval → K) := fun n =>
    {P | (P 0 : X) = x ∧ (P 1 : X) = y ∧ ∀ s t, edist (P s : X) (P t) ≤ c n * edist s t}
  have hclosed : ∀ n, IsClosed (A n) := by
    intro n
    refine (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter ?_)
    change IsClosed {P : unitInterval → K | ∀ s t, edist (P s : X) (P t) ≤ c n * edist s t}
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_le (by fun_prop) continuous_const
  have hne : ∀ n, (A n).Nonempty := by
    intro n
    have hless : L < c n := ENNReal.lt_add_right hfin.ne
      (ENNReal.ofReal_pos.mpr (show 0 < δ n by dsimp [δ]; positivity)).ne'
    change internalEDist K x y < c n at hless
    rw [← PositiveQMetric.Appendix.constrainedSpeedInf_eq_internalEDist K x y] at hless
    obtain ⟨b, P, h0, h1, hP, hb⟩ : ∃ (b : ℝ≥0) (P : unitInterval → K),
        (P 0 : X) = x ∧ (P 1 : X) = y ∧
        (∀ s t, edist (P s : X) (P t) ≤ b * edist s t) ∧ (b : ℝ≥0∞) < c n := by
      simpa only [PositiveQMetric.Appendix.constrainedSpeedInf, iInf_lt_iff, exists_prop] using hless
    exact ⟨P, h0, h1, fun s t => (hP s t).trans (mul_le_mul' hb.le le_rfl)⟩
  have hdec : ∀ n, A (n + 1) ⊆ A n := by
    intro n P hP
    refine ⟨hP.1, hP.2.1, fun s t => (hP.2.2 s t).trans ?_⟩
    apply mul_le_mul' _ le_rfl
    apply add_le_add le_rfl
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A hdec hne (hclosed 0).isCompact hclosed
  have hPn : ∀ n, P ∈ A n := mem_iInter.mp hP
  have hspeed (s t : unitInterval) : edist (P s : X) (P t) ≤ L * edist s t := by
    have hδ : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
      simpa [δ] using ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hc : Tendsto c atTop (𝓝 L) := by
      simpa [c] using tendsto_const_nhds.add hδ
    exact ge_of_tendsto (ENNReal.Tendsto.mul_const hc (Or.inr (by simp)))
      (Eventually.of_forall fun n => (hPn n).2.2 s t)
  have hlip : LipschitzWith L.toNNReal (fun t => (P t : X)) := by
    intro s t
    rw [ENNReal.coe_toNNReal hfin.ne]
    exact hspeed s t
  let p : Path x y := ⟨⟨fun t => P t, hlip.continuous⟩, (hPn 0).1, (hPn 0).2.1⟩
  refine ⟨p, fun t => (P t).2, le_antisymm ?_ (internalEDist_le_pathLength p (fun t => (P t).2))⟩
  exact (pathLength_le_speed p hlip).trans_eq (ENNReal.coe_toNNReal hfin.ne)

/-- The finite-component length axiom suffices for the usual locality lemma. -/
theorem internalEDist_eq_edist_in_ball {X : Type*} [EMetricSpace X]
    (hl : ∀ x y : X, internalEDist univ x y = edist x y)
    {A : Set X} {x y : X} {r : ℝ≥0∞}
    (hball : Metric.eball x r ⊆ A) (hxy : edist x y < r) :
    internalEDist A x y = edist x y := by
  apply le_antisymm _ (edist_le_internalEDist A x y)
  apply le_of_forall_gt
  intro b hb
  have hc : internalEDist univ x y < min b r := by rw [hl]; exact lt_min hb hxy
  obtain ⟨p, hp⟩ : ∃ p : {p : Path x y // ∀ t, p t ∈ (univ : Set X)},
      pathLength p.1 < min b r := iInf_lt_iff.mp hc
  have hA (t : unitInterval) : p.1 t ∈ A := by
    apply hball
    rw [Metric.mem_eball, edist_comm]
    have h1 := edist_le_curveLength p.1.extend t.2.1
    rw [Path.extend_zero, Path.extend_extends'] at h1
    exact (h1.trans (curveLength_mono p.1.extend le_rfl t.2.2)).trans_lt
      (hp.trans_le (min_le_right _ _))
  exact (internalEDist_le_pathLength p.1 hA).trans_lt (hp.trans_le (min_le_left _ _))

/-- Every point of a locally compact length space has a neighborhood whose
pairs admit finite minimizing paths. Infinite distances between components
are allowed throughout. -/
theorem exists_local_minimizers {X : Type*} [EMetricSpace X] [LocallyCompactSpace X]
    (hl : ∀ x y : X, internalEDist univ x y = edist x y) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, ∀ z ∈ V,
      ∃ p : Path y z, pathLength p = edist y z ∧ edist y z < ∞ := by
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨ε, hε, hball⟩ := EMetric.mem_nhds_iff.mp hKx
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  let δ : ℝ≥0∞ := (r : ℝ≥0∞) / 4
  have hδ : 0 < δ := ENNReal.div_pos hr.ne' (by norm_num)
  have h3δ : δ + δ + δ < (r : ℝ≥0∞) := by
    dsimp [δ]
    have ht : r / 4 + r / 4 + r / 4 < r := by
      apply NNReal.coe_lt_coe.mp
      simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat]
      have : (0 : ℝ) < r := by exact_mod_cast hr
      linarith
    exact_mod_cast ht
  refine ⟨Metric.eball x δ, Metric.isOpen_eball, Metric.mem_eball_self hδ, ?_⟩
  intro y hy z hz
  have hxy : edist x y < δ := by simpa only [Metric.mem_eball, edist_comm] using hy
  have hxz : edist x z < δ := by simpa only [Metric.mem_eball, edist_comm] using hz
  have hyz : edist y z < δ + δ := (edist_triangle y x z).trans_lt
    (ENNReal.add_lt_add (by rwa [edist_comm]) hxz)
  have hsub : Metric.eball y (δ + δ) ⊆ K := by
    intro w hw
    apply hball
    rw [Metric.mem_eball, edist_comm]
    exact (edist_triangle x y w).trans_lt
      ((ENNReal.add_lt_add hxy (by simpa only [Metric.mem_eball, edist_comm] using hw)).trans
        (by simpa only [add_assoc] using h3δ.trans hrε))
  have heq := internalEDist_eq_edist_in_ball hl hsub hyz
  have hfin : edist y z < ∞ := hyz.trans
    ((le_add_right le_rfl).trans_lt h3δ |>.trans ENNReal.coe_lt_top)
  obtain ⟨p, _, hp⟩ := exists_compact_minimizer hK (heq.symm ▸ hfin)
  exact ⟨p, hp.trans heq, hfin⟩

end CriticalFK.P02
