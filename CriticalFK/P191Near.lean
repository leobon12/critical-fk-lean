import CriticalFK.P191Comparison
import CriticalFK.P190Countable

/-! One finite marked sphere is `ε`-close to a marked continuum sphere. The marked comparison is
closeness with errors tending to zero, along one and the same sample; no presentation is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P191
open S09

/-- A placement, and simple tours of all interfaces of one finite sphere. -/
def Placed (x : FiniteSample) (H : Source x ≃ₜ ST3.Sphere) (η : SourceLoop x → ST3.ParametrizedLoop) :
    Prop :=
  PositivePlacement x H ∧ ∀ i, Function.Injective (η i) ∧ Set.range (η i) = H ''
    ST1.interfaceTrace (ST1.representative x.2.1).1.val (ST1.representative x.2.1).2 i

/-- The numerical part of closeness. -/
def NearBy (ε : ℝ) (x : FiniteMarked) (y : SphereMarked) (H : Source x.1 ≃ₜ ST3.Sphere)
    (η : SourceLoop x.1 → ST3.ParametrizedLoop) : Prop :=
    (∀ t : ST1.Flag x.1.1, ∀ p q : ST1.Triangle,
      ST3.rho (H (ST1.flagInclusion _ t p)) (H (ST1.flagInclusion _ t q)) < ε) ∧
    (∀ F : Set ST3.Sphere, IsClosed F → placedArea x.1 H F ≤
      (y.1.1.1.2 : Measure ST3.Sphere) (Metric.thickening ε F) + ENNReal.ofReal ε) ∧
    (∃ (A : Set (SourceLoop x.1)) (B : Set (ST3.Occurrence y.1.1.2)) (e : A ≃ B),
      (∀ i : A,
        ST3.dLoop (ST3.loopOf (η i.val)) (ST3.occurrenceLoop (e i).val) < ε ∧
        |(S03.bluePerimeter (ST1.representative x.1.2.1) i.val : ℝ) /
          S03.B x.1.1 - intrinsicLength y.1.1.1 (ST3.occurrenceLoop (e i).val)| < ε ∧
        |(S03.redPerimeter (ST1.representative x.1.2.1) i.val : ℝ) /
          S03.B x.1.1 - intrinsicLength y.1.1.1 (ST3.occurrenceLoop (e i).val)| < ε) ∧
      (∀ i, i ∉ A → (ST3.loopOf (η i)).diameter ≤ ε) ∧
      (∀ j, j ∉ B → (ST3.occurrenceLoop j).diameter ≤ ε)) ∧
    ST3.dLoop (ST3.loopOf (η x.2.1)) y.2.1 < ε ∧
    (∀ i : Fin 3, dist (H (x.1.2.2.val i)) (y.1.2 i) < ε) ∧
    (∀ flip : Bool, |markedFillingArea x (if flip then !x.2.2 else x.2.2) -
      ((y.1.1.1.2 : Measure ST3.Sphere)
        (S08.sideDomain y.2.1 (if flip then !y.2.2 else y.2.2))).toReal| < ε) ∧
    |(markedDegree x : ℝ) / S03.B x.1.1 - intrinsicLength y.1.1.1 y.2.1| < ε

/-- One finite marked sphere is `ε`-close to the marked continuum sphere. Areas are compared one-sided
in the sense of Prokhorov; the areas of the two sides of the placed central loop are a consequence. -/
def Near (ε : ℝ) (x : FiniteMarked) (y : SphereMarked) : Prop :=
  ∃ (H : Source x.1 ≃ₜ ST3.Sphere) (η : SourceLoop x.1 → ST3.ParametrizedLoop),
    Placed x.1 H η ∧ NearBy ε x y H η

theorem Near.mono {ε δ : ℝ} (h : ε ≤ δ) {x : FiniteMarked} {y : SphereMarked} (hn : Near ε x y) :
    Near δ x y := by
  obtain ⟨H, η, h0, h1, h2, ⟨A, B, e, a1, a2, a3⟩, h4, h5, h6, h7⟩ := hn
  exact ⟨H, η, h0, fun t p q => (h1 t p q).trans_le h,
    fun F hF => (h2 F hF).trans (add_le_add (measure_mono (Metric.thickening_mono h F))
      (ENNReal.ofReal_le_ofReal h)),
    ⟨A, B, e, fun i => ⟨(a1 i).1.trans_le h, (a1 i).2.1.trans_le h, (a1 i).2.2.trans_le h⟩,
      fun i hi => (a2 i hi).trans h, fun j hj => (a3 j hj).trans h⟩,
    h4.trans_le h, fun i => (h5 i).trans_le h, fun f => (h6 f).trans_le h, h7.trans_le h⟩

/-- Errors which tend to zero, chosen on one sequence. -/
theorem exists_errors {P : ℝ → ℕ → Prop} (h : ∀ ε > 0, ∀ᶠ n in atTop, P ε n) :
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, P (e n) n := by
  have h' (k : ℕ) : ∀ᶠ n in atTop, P (1 / ((k : ℝ) + 1)) n := h _ Nat.one_div_pos_of_nat
  choose N hN using fun k => eventually_atTop.1 (h' k)
  -- the largest level `k ≤ n` which is reached at `n`
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => N k ≤ n) n
  have hK : Tendsto K atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (max k (N k))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  refine ⟨fun n => 1 / ((K n : ℝ) + 1), fun n => Nat.one_div_pos_of_nat,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hK, ?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  exact hN _ _ (Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hn)

/-- One-sided Prokhorov closeness gives weak convergence. -/
theorem weakly_of_thickening {μ : ℕ → Measure ST3.Sphere} {ν : Measure ST3.Sphere}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν] {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (h0 : ∀ n, 0 < e n)
    (h : ∀ᶠ n in atTop, ∀ F : Set ST3.Sphere, IsClosed F →
      μ n F ≤ ν (Metric.thickening (e n) F) + ENNReal.ofReal (e n)) : FiniteWeakly μ ν := by
  refine P190.finiteWeakly_of_open (fun _ => inferInstance) inferInstance (by simp) fun G hG => ?_
  have hF : IsClosed Gᶜ := hG.isClosed_compl
  have h1 : Tendsto (fun n => ν (Metric.thickening (e n) Gᶜ) + ENNReal.ofReal (e n)) atTop
      (𝓝 (ν Gᶜ + ENNReal.ofReal 0)) := by
    refine Tendsto.add ?_ ((ENNReal.continuous_ofReal.tendsto 0).comp he)
    have h2 := tendsto_measure_thickening_of_isClosed (μ := ν) ⟨1, one_pos, measure_ne_top _ _⟩ hF
    exact h2.comp (tendsto_nhdsWithin_iff.2 ⟨he, Eventually.of_forall h0⟩)
  rw [ENNReal.ofReal_zero, add_zero] at h1
  have total (m : Measure ST3.Sphere) [IsProbabilityMeasure m] : m G + m Gᶜ = 1 := by
    rw [measure_add_measure_compl hG.measurableSet, measure_univ]
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨d, hd1, hd2⟩ := exists_between hc
  have h3 : ν Gᶜ < 1 - d := by
    refine lt_tsub_iff_right.2 ?_
    calc ν Gᶜ + d < ν Gᶜ + ν G := ENNReal.add_lt_add_left (measure_ne_top _ _) hd2
      _ = 1 := by rw [add_comm]; exact total ν
  refine hd1.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [h, h1.eventually_lt_const h3] with n hn h4
  have h5 := lt_tsub_iff_right.1 ((hn _ hF).trans_lt h4)
  rw [← total (μ n), add_comm (μ n G)] at h5
  exact (lt_of_add_lt_add_left h5).le

/-- **The marked comparison is closeness with vanishing errors.** -/
theorem comparison_of_near (h0 : ∀ x : FiniteSample, ∃ H η, Placed x H η) {x : ℕ → FiniteMarked}
    {y : SphereMarked} (hy : RegularLoop y) (h : ∀ ε > 0, ∀ᶠ n in atTop, Near ε (x n) y) :
    MarkedComparison x y := by
  obtain ⟨e, he0, he, hne⟩ := exists_errors h
  -- a placement at every index, the close one where there is one
  have hall : ∀ n, ∃ p : (Source (x n).1 ≃ₜ ST3.Sphere) × (SourceLoop (x n).1 → ST3.ParametrizedLoop),
      Placed (x n).1 p.1 p.2 ∧ (Near (e n) (x n) y → NearBy (e n) (x n) y p.1 p.2) := fun n => by
    by_cases hn : Near (e n) (x n) y
    · obtain ⟨H, η, hp, hr⟩ := id hn
      exact ⟨(H, η), hp, fun _ => hr⟩
    · obtain ⟨H, η, hp⟩ := h0 (x n).1
      exact ⟨(H, η), hp, fun h => absurd h hn⟩
  choose p hp hq using hall
  have hq' := hne.mono fun n hn => hq n hn
  have small : ∀ ε > 0, ∀ᶠ n in atTop, e n < ε := fun ε hε => he.eventually_lt_const hε
  have : IsProbabilityMeasure (y.1.1.1.2 : Measure ST3.Sphere) := inferInstance
  have hw : FiniteWeakly (fun n => placedArea (x n).1 (p n).1) (y.1.1.1.2 : Measure ST3.Sphere) :=
    weakly_of_thickening he he0 (hq'.mono fun n hn => hn.2.1)
  have hl : Tendsto (fun n => ST3.loopOf ((p n).2 (x n).2.1)) atTop (𝓝 y.2.1) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hq', small ε hε] with n h1 h2
    exact h1.2.2.2.1.trans h2
  refine ⟨fun n => (p n).1, fun n => (p n).2 (x n).2.1, fun n => (hp n).1, ?_, hw,
    ⟨fun n => (p n).2, fun n => (hp n).2, ?_⟩, fun n => (hp n).2 _,
    tendsto_iff_dist_tendsto_zero.1 hl, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    filter_upwards [hq', small ε hε] with n h1 h2 t a b
    exact (h1.1 t a b).trans h2
  · intro ε hε
    filter_upwards [hq', small ε hε] with n h1 h2
    obtain ⟨A, B, f, a1, a2, a3⟩ := h1.2.2.1
    exact ⟨A, B, f, fun i => ⟨(a1 i).1.trans h2, (a1 i).2.1.trans h2, (a1 i).2.2.trans h2⟩,
      fun i hi => (a2 i hi).trans h2.le, fun j hj => (a3 j hj).trans h2.le⟩
  · exact fun side => side_areas hw (fun n => ⟨_, rfl, ((hp n).2 _).1⟩) hy.1 hy.2.1 hy.2.2 hl side
  · refine fun i => Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hq', small ε hε] with n h1 h2
    exact (h1.2.2.2.2.1 i).trans h2
  · refine fun f => Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hq', small ε hε] with n h1 h2
    exact (h1.2.2.2.2.2.1 f).trans h2
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hq', small ε hε] with n h1 h2
    exact h1.2.2.2.2.2.2.trans h2

#print axioms comparison_of_near
end CriticalFK.P191
