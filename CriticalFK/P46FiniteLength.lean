import CriticalFK.P46LocalLength
import Mathlib.Topology.Order.Compact

/-! A finite set of exceptional image points does not affect comparison of lengths.
A path is split at its first and last visit to each exceptional point. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P46

open LQGMetric.MetricGeometry

theorem endpoint_le_length_of_local {X : Type*} (A : PseudoEMetricSpace X)
    (d : X → X → ℝ≥0∞) (hd0 : ∀ x, d x x = 0)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z)
    (P : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ t ∈ Icc a b, ∃ ε > 0, ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b,
      dist s t < ε → dist s' t < ε → d (P s) (P s') = @edist X A.toEDist (P s) (P s')) :
    d (P a) (P b) ≤ @curveLength X A P a b := by
  let B := PseudoEMetricSpace.ofEDist (fun x y => max (d x y) (d y x))
    (fun x => by simp [hd0]) (fun x y => max_comm _ _) (fun x y z => by
      apply max_le
      · exact (hdt x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
      · exact (hdt z y x).trans (by
          rw [add_comm]
          exact add_le_add (le_max_right _ _) (le_max_right _ _)))
  have he : @curveLength X B P a b = @curveLength X A P a b := by
    apply @curveLength_comp_eq_of_locally X A X B (id : X → X) P a b
    intro t ht
    obtain ⟨ε, hε, hh⟩ := hloc t ht
    refine ⟨ε, hε, fun s hs s' hs' hst hs't => ?_⟩
    change max (d (P s) (P s')) (d (P s') (P s)) = _
    rw [hh s hs s' hs' hst hs't, hh s' hs' s hs hs't hst, A.edist_comm (P s') (P s)]
    exact max_self _
  have h := @edist_le_curveLength X B P a b hab
  rw [he] at h
  exact (le_max_left _ _).trans h

theorem endpoint_le_length_off_finite {X : Type*} [TopologicalSpace X] [T2Space X]
    (A : PseudoEMetricSpace X) (d : C(X × X, ℝ≥0∞))
    (hd0 : ∀ x, d (x, x) = 0)
    (hdt : ∀ x y z, d (x, z) ≤ d (x, y) + d (y, z))
    (P : ℝ → X) (hP : Continuous P) (F : Finset X) {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ t ∈ Icc a b, P t ∉ F → ∃ ε > 0,
      ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b,
      dist s t < ε → dist s' t < ε → d (P s, P s') = @edist X A.toEDist (P s) (P s')) :
    d (P a, P b) ≤ @curveLength X A P a b := by
  induction F using Finset.induction_on generalizing a b with
  | empty =>
    exact endpoint_le_length_of_local A (fun x y => d (x, y)) hd0 hdt P hab
      (fun t ht => hloc t ht (Finset.notMem_empty _))
  | @insert x F hx ih =>
    let T : Set ℝ := Icc a b ∩ P ⁻¹' {x}
    have hTc : IsCompact T := isCompact_Icc.inter_right (isClosed_singleton.preimage hP)
    by_cases hT : T.Nonempty
    · obtain ⟨u, hu⟩ := hTc.exists_isLeast hT
      obtain ⟨v, hv⟩ := hTc.exists_isGreatest hT
      have hua : a ≤ u := hu.1.1.1
      have hub : u ≤ b := hu.1.1.2
      have hva : a ≤ v := hv.1.1.1
      have hvb : v ≤ b := hv.1.1.2
      have huv : u ≤ v := hu.2 hv.1
      have hux : P u = x := hu.1.2
      have hvx : P v = x := hv.1.2
      have hleft : d (P a, P u) ≤ @curveLength X A P a u := by
        by_cases hau : a = u
        · simp [hau, hd0]
        · have hc : IsClosed {t : ℝ | d (P a, P t) ≤ @curveLength X A P a u} :=
            isClosed_le (d.continuous.comp (continuous_const.prodMk hP)) continuous_const
          apply closure_minimal (t := {t : ℝ | d (P a, P t) ≤ @curveLength X A P a u}) ?_ hc
            (by rw [closure_Ico hau]; exact ⟨hua, le_rfl⟩)
          intro s hs
          apply (ih hs.1 ?_).trans (@curveLength_mono X A P a s a u le_rfl hs.2.le)
          intro t ht htF
          have htx : P t ≠ x := by
            intro he
            have hut := hu.2 ⟨⟨ht.1, ht.2.trans hs.2.le |>.trans hub⟩, he⟩
            exact (not_lt_of_ge hut) (ht.2.trans_lt hs.2)
          obtain ⟨ε, hε, hh⟩ := hloc t ⟨ht.1, ht.2.trans hs.2.le |>.trans hub⟩
            (by simpa only [Finset.mem_insert, not_or] using And.intro htx htF)
          exact ⟨ε, hε, fun r hr r' hr' => hh r ⟨hr.1, hr.2.trans hs.2.le |>.trans hub⟩
            r' ⟨hr'.1, hr'.2.trans hs.2.le |>.trans hub⟩⟩
      have hright : d (P v, P b) ≤ @curveLength X A P v b := by
        by_cases hvbe : v = b
        · simp [hvbe, hd0]
        · have hc : IsClosed {t : ℝ | d (P t, P b) ≤ @curveLength X A P v b} :=
            isClosed_le (d.continuous.comp (hP.prodMk continuous_const)) continuous_const
          apply closure_minimal (t := {t : ℝ | d (P t, P b) ≤ @curveLength X A P v b}) ?_ hc
            (by rw [closure_Ioc hvbe]; exact ⟨le_rfl, hvb⟩)
          intro s hs
          apply (ih hs.2 ?_).trans (@curveLength_mono X A P s b v b hs.1.le le_rfl)
          intro t ht htF
          have htx : P t ≠ x := by
            intro he
            have htv := hv.2 ⟨⟨hva.trans (hs.1.le.trans ht.1), ht.2⟩, he⟩
            exact (not_lt_of_ge htv) (hs.1.trans_le ht.1)
          obtain ⟨ε, hε, hh⟩ := hloc t ⟨hva.trans (hs.1.le.trans ht.1), ht.2⟩
            (by simpa only [Finset.mem_insert, not_or] using And.intro htx htF)
          exact ⟨ε, hε, fun r hr r' hr' => hh r ⟨hva.trans (hs.1.le.trans hr.1), hr.2⟩
            r' ⟨hva.trans (hs.1.le.trans hr'.1), hr'.2⟩⟩
      calc
        d (P a, P b) ≤ d (P a, P u) + d (P u, P b) := hdt _ _ _
        _ = d (P a, P u) + d (P v, P b) := by rw [hux, hvx]
        _ ≤ @curveLength X A P a u + @curveLength X A P v b := add_le_add hleft hright
        _ ≤ @curveLength X A P a u + @curveLength X A P u b :=
          add_le_add le_rfl (@curveLength_mono X A P v b u b huv le_rfl)
        _ = @curveLength X A P a b := @curveLength_add X A P a u b hua hub
    · apply ih hab
      intro t ht htF
      apply hloc t ht
      have htx : P t ≠ x := fun he => hT ⟨t, ht, he⟩
      simpa only [Finset.mem_insert, not_or] using And.intro htx htF

open P02 IGBlueprint

theorem distance_le_curveLength_off_finite {U : Window}
    (d e : Distance U) (hd0 : ∀ x, d (x, x) = 0)
    (hdt : ∀ x y z, d (x, z) ≤ d (x, y) + d (y, z))
    (he : SupercriticalLQGUniqueness.IsExtMetric e) (F : Finset U)
    (hloc : ∀ x : U, x ∉ F → ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N, d (y, z) ≤ e (y, z))
    (p : C(unitInterval, U)) : d (p 0, p 1) ≤ P02.curveLength e p := by
  let A := PseudoEMetricSpace.ofEDist (fun x y : U => e (x, y))
    he.1 he.2.2.1 he.2.2.2
  let f : Distance U := ⟨fun xy => max (d xy) (e xy), d.continuous.max e.continuous⟩
  have hf0 : ∀ x, f (x, x) = 0 := fun x => by simp [f, hd0, he.1]
  have hft : ∀ x y z, f (x, z) ≤ f (x, y) + f (y, z) := by
    intro x y z
    exact max_le
      ((hdt x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((he.2.2.2 x y z).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  have H := endpoint_le_length_off_finite A f hf0 hft (extendCurve p)
    (continuous_extendCurve p) F zero_le_one (by
      intro t ht htF
      obtain ⟨N, hN, hn⟩ := hloc (extendCurve p t) htF
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        ((continuous_extendCurve p).continuousAt.preimage_mem_nhds hN)
      exact ⟨ε, hε, fun s _ s' _ hs hs' => max_eq_right (hn _ (hball hs) _ (hball hs'))⟩)
  have heq : P02.curveLength e p = @LQGMetric.MetricGeometry.curveLength U A (extendCurve p) 0 1 := by
    rw [curveLength_eq_curveLengthWith]
    exact @HigherDimLQGMetric.curveLengthWith_edist U A (extendCurve p) 0 1
  rw [← heq] at H
  exact (le_max_left _ _).trans (by simpa [f, extendCurve] using H)

end CriticalFK.P46
