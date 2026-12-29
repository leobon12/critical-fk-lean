import CriticalFK.P192Relabel
import CriticalFK.P192Push
import CriticalFK.P192Intrinsic
import CriticalFK.P70InterfaceCircle
import CriticalFK.S09DefsMarked

/-! P192: the comparison of spheres is a property of the tail of the sequence, once the
first few samples have a placement. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P192
open S09

theorem ordinary_comp {z : ℕ → FiniteSample} {y : SphereSample} (h : OrdinaryComparison z y)
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) : OrdinaryComparison (fun j => z (t j)) y := by
  obtain ⟨H, hp, hm, hw, ⟨η, hη, hmatch⟩, hmark⟩ := h
  refine ⟨fun j => H (t j), fun j => hp _, fun ε hε => ht.eventually (hm ε hε),
    ⟨fun j => hw.1 _, hw.2.1, fun f hf hb => (hw.2.2 f hf hb).comp ht⟩,
    ⟨fun j => η (t j), fun j => hη _, fun ε hε => ht.eventually (hmatch ε hε)⟩,
    fun i => (hmark i).comp ht⟩

/-- Comparison along the tail. -/
def TailComparison (x : ℕ → FiniteSample) (y : SphereSample) : Prop :=
  ∃ z : ℕ → FiniteSample, (∀ᶠ j in atTop, z j = x j) ∧ OrdinaryComparison z y

theorem tailComparison_tail : TailGood TailComparison := by
  rintro x y ⟨z, hz, h⟩ t ht x' hx'
  refine ⟨fun j => z (t j), ?_, ordinary_comp h ht⟩
  filter_upwards [ht.eventually hz, hx'] with j h1 h2
  rw [h1, h2]

/-- A placement of one sample together with its loops. -/
structure Placed (w : FiniteSample) where
  H : Source w ≃ₜ ST3.Sphere
  pos : PositivePlacement w H
  tour : SourceLoop w → ST3.ParametrizedLoop
  tour_spec : ∀ i, Function.Injective (tour i) ∧ Set.range (tour i) = H '' srcTrace w i

theorem placed_of_placeable {w : FiniteSample}
    (h : Placeable (ST1.representative w.2.1).1.val) : Nonempty (Placed w) := by
  obtain ⟨H, hH⟩ := (placeable_iff w).1 h
  let C := P70.interfaceCircle (ST1.representative w.2.1)
  refine ⟨⟨H, hH, fun i => ⟨fun t => H (C i t).1, H.continuous.comp
    (continuous_subtype_val.comp (C i).continuous)⟩, fun i => ⟨?_, ?_⟩⟩⟩
  · intro s t hst
    exact (C i).injective (Subtype.ext (H.injective hst))
  · ext p
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, (C i t).2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(C i).symm ⟨q, hq⟩, ?_⟩
      change H ((C i) ((C i).symm ⟨q, hq⟩)).1 = H q
      rw [Homeomorph.apply_symm_apply]

/-- The first few samples get any placement. -/
theorem TailComparison.fill {x : ℕ → FiniteSample} {y : SphereSample} (h : TailComparison x y)
    (hx : ∀ j, Placeable (ST1.representative (x j).2.1).1.val) : OrdinaryComparison x y := by
  obtain ⟨z, hz, H, hp, hm, hw, ⟨η, hη, hmatch⟩, hmark⟩ := h
  let d (j : ℕ) : Placed (z j) := ⟨H j, hp j, η j, hη j⟩
  have hD (j : ℕ) : ∃ D : Placed (x j), z j = x j →
      (⟨x j, D⟩ : Σ w, Placed w) = ⟨z j, d j⟩ := by
    by_cases e : z j = x j
    · have : ∀ w, z j = w → ∃ D : Placed w, (⟨w, D⟩ : Σ w, Placed w) = ⟨z j, d j⟩ := by
        rintro _ rfl; exact ⟨d j, rfl⟩
      obtain ⟨D, hD⟩ := this _ e
      exact ⟨D, fun _ => hD⟩
    · exact ⟨(placed_of_placeable (hx j)).some, fun h => absurd h e⟩
  choose D hD using hD
  have key : ∀ᶠ j in atTop, (⟨x j, D j⟩ : Σ w, Placed w) = ⟨z j, d j⟩ := hz.mono hD
  have transfer (Φ : (Σ w, Placed w) → Prop) (h : ∀ᶠ j in atTop, Φ ⟨z j, d j⟩) :
      ∀ᶠ j in atTop, Φ ⟨x j, D j⟩ := by
    filter_upwards [h, key] with j h1 h2
    rw [h2]; exact h1
  refine ⟨fun j => (D j).H, fun j => (D j).pos, fun ε hε => ?_, ⟨fun j => ?_, hw.2.1, ?_⟩,
    ⟨fun j => (D j).tour, fun j => (D j).tour_spec, fun ε hε => ?_⟩, fun i => ?_⟩
  · exact transfer (fun S => ∀ t : ST1.Flag S.1.1, ∀ p q : ST1.Triangle,
      ST3.rho (S.2.H (ST1.flagInclusion _ t p)) (S.2.H (ST1.flagInclusion _ t q)) < ε) (hm ε hε)
  · have := placedArea_prob (x j) (D j).H
    infer_instance
  · intro f hf hb
    refine (hw.2.2 f hf hb).congr' ?_
    filter_upwards [key] with j h2
    exact (congrArg (fun S : Σ w, Placed w => ∫ p, f p ∂placedArea S.1 S.2.H) h2).symm
  · exact transfer (fun S => ∃ (A : Set (SourceLoop S.1)) (B : Set (ST3.Occurrence y.1.2)) (e : A ≃ B),
        (∀ i : A,
          ST3.dLoop (ST3.loopOf (S.2.tour i.val)) (ST3.occurrenceLoop (e i).val) < ε ∧
          |(S03.bluePerimeter (ST1.representative S.1.2.1) i.val : ℝ) /
            S03.B S.1.1 - intrinsicLength y.1.1 (ST3.occurrenceLoop (e i).val)| < ε ∧
          |(S03.redPerimeter (ST1.representative S.1.2.1) i.val : ℝ) /
            S03.B S.1.1 - intrinsicLength y.1.1 (ST3.occurrenceLoop (e i).val)| < ε) ∧
        (∀ i, i ∉ A → (ST3.loopOf (S.2.tour i)).diameter ≤ ε) ∧
        (∀ j, j ∉ B → (ST3.occurrenceLoop j).diameter ≤ ε)) (hmatch ε hε)
  · refine (hmark i).congr' ?_
    filter_upwards [key] with j h2
    exact (congrArg (fun S : Σ w, Placed w => S.2.H (S.1.2.2.val i)) h2).symm

/-- Forget the central mark. -/
theorem ordinary_of_marked {x : ℕ → FiniteMarked} {y : SphereMarked} (h : MarkedComparison x y) :
    TailComparison (fun j => (x j).1) y.1 := by
  obtain ⟨H, _, h1, h2, h3, h4, -, -, -, h5, -⟩ := h
  exact ⟨_, .of_forall fun _ => rfl, H, h1, h2, h3, h4, h5⟩

#print axioms TailComparison.fill
end CriticalFK.P192
