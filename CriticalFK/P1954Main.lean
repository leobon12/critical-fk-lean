import CriticalFK.P1954
import CriticalFK.P1877Plan

/-! P1954: the proof of `P1877.Gap4` from the excursions of `P1954`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1954
open I01 P567 H20 P1877

/-- First time at height at most 2. -/
theorem first_low {f : ℝ → ℝ} (hf : Continuous f) {L : ℝ} (h0 : 2 < f 0) (h : ∃ t ∈ Icc 0 L, f t ≤ 2) :
    ∃ c ∈ Icc 0 L, f c = 2 ∧ ∀ t ∈ Icc 0 L, f t ≤ 2 → c ≤ t := by
  obtain ⟨t₀, ht₀, ht₀'⟩ := h
  obtain ⟨c, ⟨hc, hc2⟩, hmin⟩ := (isCompact_Icc.inter_right (isClosed_le hf continuous_const)).exists_isLeast
    (⟨t₀, ht₀, ht₀'⟩ : (Icc 0 L ∩ {t | f t ≤ 2}).Nonempty)
  have hc2 : f c ≤ 2 := hc2
  refine ⟨c, hc, ?_, fun t ht ht' => hmin ⟨ht, ht'⟩⟩
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' hc.1 hf.continuousOn (show (2:ℝ) ∈ Icc _ _ from ⟨hc2, h0.le⟩)
  have : c ≤ u := hmin ⟨⟨hu.1, hu.2.trans hc.2⟩, hu'.le⟩
  rw [← hu', le_antisymm this hu.2]

theorem last_low {f : ℝ → ℝ} (hf : Continuous f) {L : ℝ} (h0 : 2 < f L) (h : ∃ t ∈ Icc 0 L, f t ≤ 2) :
    ∃ c ∈ Icc 0 L, f c = 2 ∧ ∀ t ∈ Icc 0 L, f t ≤ 2 → t ≤ c := by
  obtain ⟨t₀, ht₀, ht₀'⟩ := h
  obtain ⟨c, hc, h1, h2⟩ := first_low (f := fun t => f (L - t)) (L := L) (hf.comp (by fun_prop)) (by simpa using h0)
    ⟨L - t₀, ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩, by simpa using ht₀'⟩
  refine ⟨L - c, ⟨by linarith [hc.2], by linarith [hc.1]⟩, h1, fun t ht ht' => ?_⟩
  linarith [h2 (L - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by simpa using ht')]

theorem Gap4_of : CriticalFK.P1877.Gap4 := by
  intro ξ lo hi r x t d δ₀ ε b T Lam τ q I a hξ hmod hr hx hd hq ha hT hLam hτ hsmall hjoin hn J hJ s w m m' hs hw hm hf hW V p hV
    hdisk hout hhit hbdd hold hnew L γ hγ
  have hl := (hmod 0).1
  have hc := shift_continuous ha J s
  have hm' := weighted_metric hc hm hW
  have tri := P46.internalDistance_triangle m hm V
  obtain ⟨n, hn1, hn2⟩ := hjoin
  have rn := rad_pos n
  have hF : Continuous fun y => ‖coord s (γ y)‖ := (path_continuous s γ).norm
  have hL : 0 ≤ L := hγ.1
  have g0 : γ 0 = p 0 := hγ.2.1
  have g1 : γ L = p 1 := hγ.2.2.1
  -- the two entries as real numbers
  have hfin : entry s m V (p 0) + entry s m V (p 1) ≠ ∞ := ne_top_of_le_ne_top hbdd (le_self_add.trans hold)
  obtain ⟨f0, f1⟩ := ENNReal.add_ne_top.1 hfin
  obtain ⟨e₀, he₀, E0⟩ : ∃ e : ℝ, 0 ≤ e ∧ entry s m V (p 0) = ENNReal.ofReal e := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal f0).symm⟩
  obtain ⟨e₁, he₁, E1⟩ : ∃ e : ℝ, 0 ≤ e ∧ entry s m V (p 1) = ENNReal.ofReal e := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal f1).symm⟩
  have hlw : 0 < lo 0 * w := mul_pos hl hw
  have hLw : 0 < Lam * w := mul_pos hLam hw
  have hτw : 0 < τ * w := mul_pos hτ hw
  have hrw : 0 < rad n * w := mul_pos rn hw
  have hrw' : rad n * w ≤ lo 0 * w / 8 := by nlinarith
  have hsm : Lam * w + 2 * (τ * w) ≤ lo 0 * w / 2 := by nlinarith
  have hL1 : L ≤ e₀ + e₁ + Lam * w := by
    have h := hnew
    rw [hγ.2.2.2.2.2.2.2, E0, E1, ← ENNReal.ofReal_add he₀ he₁, ← ENNReal.ofReal_add (by positivity) hLw.le] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have hD : ∀ c : ℝ, 0 ≤ c → P02.internalDistance m V (p 0) (p 1) ≤ ENNReal.ofReal c → e₀ + e₁ + 2 * (lo 0 * w) ≤ c := by
    intro c hc0 h
    have h := hold.trans h
    rw [E0, E1, ← ENNReal.ofReal_add he₀ he₁, ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    have := (ENNReal.ofReal_le_ofReal_iff hc0).1 h
    linarith
  have old := fun {u v : ℝ} => cost_zero (u := u) (v := v) hξ.le hc hm hW hm' hγ
  have hflat : ∀ y, 2 ≤ ‖coord s (γ y)‖ → 0 ≤ (a.recipe J).placed s (γ y).1 := fun y hy => (flat ha J hy).ge
  -- the path meets the circle
  have hmeet : ∃ y ∈ Icc 0 L, ‖coord s (γ y)‖ ≤ 2 := by
    by_contra hh
    push Not at hh
    have h := old le_rfl hL le_rfl fun y hy => hflat y (hh y hy).le
    rw [g0, g1] at h
    linarith [hD _ (by linarith) h]
  obtain ⟨σ, hσ, hσ2, hσm⟩ := first_low hF (L := L) (by simp only [g0]; linarith [hout 0]) hmeet
  obtain ⟨σ', hσ', hσ2', hσm'⟩ := last_low hF (L := L) (by simp only [g1]; linarith [hout 1]) hmeet
  have hσσ : σ ≤ σ' := hσm _ hσ' hσ2'.le
  have b0 : ∀ y ∈ Icc 0 σ, 0 ≤ (a.recipe J).placed s (γ y).1 := fun y hy => hflat y (by
    rcases hy.2.eq_or_lt with h | h
    · rw [h]; exact hσ2.ge
    · by_contra hh
      exact absurd (hσm y ⟨hy.1, hy.2.trans hσ.2⟩ (not_le.1 hh).le) (not_le.2 h))
  have b1 : ∀ y ∈ Icc σ' L, 0 ≤ (a.recipe J).placed s (γ y).1 := fun y hy => hflat y (by
    rcases hy.1.eq_or_lt with h | h
    · rw [← h]; exact hσ2'.ge
    · by_contra hh
      exact absurd (hσm' y ⟨hσ'.1.trans hy.1, hy.2⟩ (not_le.1 hh).le) (not_le.2 h))
  have hσe : e₀ ≤ σ := by
    have h := old le_rfl hσ.1 hσ.2 b0
    rw [g0, sub_zero] at h
    have h := (entry_le hσ2).trans h
    rw [E0] at h
    exact (ENNReal.ofReal_le_ofReal_iff hσ.1).1 h
  have hσe' : e₁ ≤ L - σ' := by
    have h := old hσ'.1 hσ'.2 le_rfl b1
    rw [g1, internal_symm hm] at h
    have h := (entry_le hσ2').trans h
    rw [E1] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hσ'.2])).1 h
  have hB : σ' - σ ≤ Lam * w := by linarith
  -- the times in the tubes
  have hclN : ∀ j, IsClosed {y : ℝ | coord s (γ y) ∈ a.N j} := fun j => isClosed_closure.preimage (path_continuous s γ)
  have hclK : IsClosed {y : ℝ | ∃ j, coord s (γ y) ∈ a.N j} := by
    simp only [ofPred_exists]; exact isClosed_iUnion_of_finite hclN
  rcases (Icc σ σ' ∩ {y : ℝ | ∃ j, coord s (γ y) ∈ a.N j}).eq_empty_or_nonempty with hK | hK
  · -- no tube
    exfalso
    have hmid : ∀ y ∈ Icc σ σ', 0 ≤ (a.recipe J).placed s (γ y).1 := by
      rcases hσσ.eq_or_lt with h | h
      · intro y hy
        rw [← h, Icc_self, mem_singleton_iff] at hy
        rw [hy]; exact hflat _ hσ2.ge
      · have hoff : ∀ y ∈ Ioo σ σ', ∀ j, coord s (γ y) ∉ a.N j := fun y hy j hj =>
          (hK ▸ ⟨Ioo_subset_Icc_self hy, j, hj⟩ : y ∈ (∅ : Set ℝ))
        exact nonneg_O ha h hoff
          (from_circle ha hT hξ.le hw hq hm hf hW hγ hn hσ.1 h hσ'.2 hB hoff ⟨le_rfl, hσσ⟩ hσ2)
    have h := old le_rfl hL le_rfl fun y hy => by
      rcases le_total y σ with h1 | h1
      · exact b0 y ⟨hy.1, h1⟩
      · rcases le_total y σ' with h2 | h2
        · exact hmid y ⟨h1, h2⟩
        · exact b1 y ⟨h2, hy.2⟩
    rw [g0, g1] at h
    linarith [hD _ (by linarith) h]
  have hKc : IsCompact (Icc σ σ' ∩ {y : ℝ | ∃ j, coord s (γ y) ∈ a.N j}) := isCompact_Icc.inter_right hclK
  obtain ⟨u, ⟨hu, i, hi⟩, humin⟩ := hKc.exists_isLeast hK
  obtain ⟨v, ⟨hv, j, hj⟩, hvmax⟩ := hKc.exists_isGreatest hK
  have huv : u ≤ v := humin ⟨hv, j, hj⟩
  have hσu : σ < u := hu.1.lt_of_ne fun h => by have := (tube_ring ha hi).2; rw [← h, hσ2] at this; exact lt_irrefl _ this
  have hvσ : v < σ' := hv.2.lt_of_ne fun h => by have := (tube_ring ha hj).2; rw [h, hσ2'] at this; exact lt_irrefl _ this
  have hu0 : 0 ≤ u := hσ.1.trans hu.1
  have hvL : v ≤ L := hv.2.trans hσ'.2
  have o1 : ∀ y ∈ Ioo σ u, ∀ k, coord s (γ y) ∉ a.N k := fun y hy k hk =>
    absurd (humin ⟨⟨hy.1.le, hy.2.le.trans hu.2⟩, k, hk⟩) (not_le.2 hy.2)
  have o2 : ∀ y ∈ Ioo v σ', ∀ k, coord s (γ y) ∉ a.N k := fun y hy k hk =>
    absurd (hvmax ⟨⟨hv.1.trans hy.1.le, hy.2.le⟩, k, hk⟩) (not_le.2 hy.1)
  have O1 := from_circle ha hT hξ.le hw hq hm hf hW hγ hn hσ.1 hσu (huv.trans hvL) (by linarith [hu.2]) o1 ⟨le_rfl, hσu.le⟩ hσ2
  have O2 := from_circle ha hT hξ.le hw hq hm hf hW hγ hn (hu0.trans huv) hvσ hσ'.2 (by linarith [hv.1]) o2 ⟨hvσ.le, le_rfl⟩ hσ2'
  have hzone : ∀ {y k}, coord s (γ y) ∈ a.N k → coord s (γ y) ∈ zone := fun h => by
    have := tube_ring ha h; exact ⟨this.1.le, by linarith [this.2]⟩
  by_cases hij : i = j
  · -- one tube only at the ends
    exfalso
    subst hij
    have c1 := Metric.mem_closedBall.1 (ha.cap_out i ⟨hi, closed_side hσu O1 u ⟨hσu.le, le_rfl⟩⟩)
    have c2 := Metric.mem_closedBall.1 (ha.cap_out i ⟨hj, closed_side hvσ O2 v ⟨le_rfl, hvσ.le⟩⟩)
    have d1 := old le_rfl hu0 (huv.trans hvL) fun y hy => by
      rcases le_total y σ with h | h
      · exact b0 y ⟨hy.1, h⟩
      · exact nonneg_O ha hσu o1 O1 y ⟨h, hy.2⟩
    have d2 := old (hu0.trans huv) hvL le_rfl fun y hy => by
      rcases le_total y σ' with h | h
      · exact nonneg_O ha hvσ o2 O2 y ⟨hy.1, h⟩
      · exact b1 y ⟨h, hy.2⟩
    have d3 := join_in (z := γ v) hf hdisk (hzone hi) (((dist_triangle_right _ _ (x i)).trans (by linarith)).trans hn2)
    rw [g0] at d1
    rw [g1] at d2
    have h := (tri (p 0) (γ u) (p 1)).trans (add_le_add d1 ((tri _ (γ v) _).trans (add_le_add d3 d2)))
    rw [← ENNReal.ofReal_add hrw.le (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)] at h
    linarith [hD _ (by linarith) h]
  -- an excursion between the two tubes
  obtain ⟨v', ⟨hv', hvN⟩, hv'min⟩ := (isCompact_Icc.inter_right (hclN j)).exists_isLeast
    (⟨v, ⟨huv, le_rfl⟩, hj⟩ : (Icc u v ∩ {y : ℝ | coord s (γ y) ∈ a.N j}).Nonempty)
  obtain ⟨u', ⟨hu', huN⟩, hu'max⟩ := (isCompact_Icc.inter_right (hclN i)).exists_isGreatest
    (⟨u, ⟨le_rfl, hv'.1⟩, hi⟩ : (Icc u v' ∩ {y : ℝ | coord s (γ y) ∈ a.N i}).Nonempty)
  have huN : coord s (γ u') ∈ a.N i := huN
  have hvN : coord s (γ v') ∈ a.N j := hvN
  have hlt : u' < v' := hu'.2.lt_of_ne fun h => by
    rw [← h] at hvN
    have hz : ∀ y, y ∈ a.N 0 → y ∈ a.N 1 → False := fun y h0 h1 => by
      have := ha.far y h0 y h1; rw [dist_self] at this; linarith
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hz _ huN hvN
    · exact hz _ hvN huN
    · exact hij rfl
  have o3 : ∀ y ∈ Ioo u' v', ∀ k, coord s (γ y) ∉ a.N k := by
    intro y hy k hk
    have hk' : k = i ∨ k = j := by omega
    rcases hk' with rfl | rfl
    · exact absurd (hu'max ⟨⟨hu'.1.trans hy.1.le, hy.2.le⟩, hk⟩) (not_le.2 hy.1)
    · exact absurd (hv'min ⟨⟨hu'.1.trans hy.1.le, hy.2.le.trans hv'.2⟩, hk⟩) (not_le.2 hy.2)
  have hu'0 : 0 ≤ u' := hu0.trans hu'.1
  have hv'L : v' ≤ L := hv'.2.trans hvL
  have hB' : v' - u' ≤ Lam * w := by linarith [hu'.1, hv'.2, hu.1, hv.2]
  rcases side ha hT hξ.le hw hq hm hf hW hγ hn hu'0 hlt hv'L hB' o3 (Or.inl ⟨i, j, hij, huN, hvN⟩) with hO | hS
  swap
  · exact ⟨u', v', hu'0, hlt.le, hv'L, hB', ⟨i, j, hij, huN, hvN⟩, closed_side hlt hS, o3⟩
  exfalso
  have c1 := Metric.mem_closedBall.1 (ha.cap_out i ⟨huN, closed_side hlt hO u' ⟨le_rfl, hlt.le⟩⟩)
  have c2 := Metric.mem_closedBall.1 (ha.cap_out j ⟨hvN, closed_side hlt hO v' ⟨hlt.le, le_rfl⟩⟩)
  have d3 := (old hu'0 hlt.le hv'L (nonneg_O ha hlt o3 hO)).trans (ENNReal.ofReal_le_ofReal hB')
  have arrive : ∀ k y, coord s y ∈ zone → dist (coord s y) (x k) ≤ 3 * d →
      P02.internalDistance m V (p k) y ≤ entry s m V (p k) + ENNReal.ofReal (τ * w) + ENNReal.ofReal (rad n * w) := by
    intro k y hy hyd
    obtain ⟨η, a0, a1, a2, a3, -, a5⟩ := hhit k
    have h := internal_le (d := m) η a3
    rw [a0] at h
    refine (tri _ (η 1) _).trans (add_le_add (h.trans a5) ?_)
    exact join_in hf hdisk ⟨by linarith, by linarith⟩ (((dist_triangle_right _ _ (x k)).trans (by linarith)).trans hn2)
  have fin : ∀ y₀ y₁, coord s y₀ ∈ zone → coord s y₁ ∈ zone → dist (coord s y₀) (x 0) ≤ 3 * d → dist (coord s y₁) (x 1) ≤ 3 * d →
      P02.internalDistance m V y₀ y₁ ≤ ENNReal.ofReal (Lam * w) → False := by
    intro y₀ y₁ z0 z1 k0 k1 h
    have h := (tri (p 0) y₀ (p 1)).trans (add_le_add (arrive 0 y₀ z0 k0) ((tri _ y₁ _).trans (add_le_add h
      ((internal_symm hm _ _ _).le.trans (arrive 1 y₁ z1 k1)))))
    rw [E0, E1, ← ENNReal.ofReal_add he₀ hτw.le, ← ENNReal.ofReal_add he₁ hτw.le, ← ENNReal.ofReal_add (by linarith) hrw.le,
      ← ENNReal.ofReal_add (by linarith) hrw.le, ← ENNReal.ofReal_add hLw.le (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith)] at h
    linarith [hD _ (by linarith) h]
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact fin _ _ (hzone huN) (hzone hvN) c1 c2 d3
  · exact fin _ _ (hzone hvN) (hzone huN) c2 c1 ((internal_symm hm _ _ _).le.trans d3)
  · exact hij rfl

end CriticalFK.P1954

#print axioms CriticalFK.P1954.Gap4_of
