import CriticalFK.P191Near
import CriticalFK.P191Glue
import CriticalFK.P191Disjoint
import CriticalFK.P191AreaMarks

/-! Closeness on each side of the marked loop separately, with matching seams, gives closeness of the
whole marked sphere. Each side has its own placement; the two are glued along the loop. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P191
open S09

/-- The trace of an interface of the finite sample. -/
abbrev sourceTrace (x : FiniteSample) (i : SourceLoop x) : Set (Source x) :=
  ST1.interfaceTrace (ST1.representative x.2.1).1.val (ST1.representative x.2.1).2 i

/-- Closeness inside one closed side `S` of the marked loop, for a placement which need not be good
elsewhere: flags, area, all loops of that side with both perimeters, and the marks of that side. -/
def SideNear (ε : ℝ) (x : FiniteMarked) (y : SphereMarked) (S : Set ST3.Sphere)
    (H : Source x.1 ≃ₜ ST3.Sphere) (η : SourceLoop x.1 → ST3.ParametrizedLoop) : Prop :=
  (∀ t : ST1.Flag x.1.1, ∀ p q : ST1.Triangle, H (ST1.flagInclusion _ t p) ∈ S →
    H (ST1.flagInclusion _ t q) ∈ S →
      dist (H (ST1.flagInclusion _ t p)) (H (ST1.flagInclusion _ t q)) < ε) ∧
  (∀ F : Set ST3.Sphere, IsClosed F → placedArea x.1 H (F ∩ S) ≤
    (y.1.1.1.2 : Measure ST3.Sphere) (Metric.thickening ε F ∩ S) + ENNReal.ofReal ε) ∧
  (∃ (A : Set (SourceLoop x.1)) (B : Set (ST3.Occurrence y.1.1.2)),
    (∀ i ∈ A, i ≠ x.2.1 ∧ H '' sourceTrace x.1 i ⊆ S) ∧
    (∀ j ∈ B, ST3.occurrenceLoop j ≠ y.2.1 ∧ (ST3.occurrenceLoop j).trace ⊆ S) ∧
    (∃ e : A ≃ B, ∀ i : A,
      ST3.dLoop (ST3.loopOf (η i.val)) (ST3.occurrenceLoop (e i).val) < ε ∧
      |(S03.bluePerimeter (ST1.representative x.1.2.1) i.val : ℝ) /
        S03.B x.1.1 - intrinsicLength y.1.1.1 (ST3.occurrenceLoop (e i).val)| < ε ∧
      |(S03.redPerimeter (ST1.representative x.1.2.1) i.val : ℝ) /
        S03.B x.1.1 - intrinsicLength y.1.1.1 (ST3.occurrenceLoop (e i).val)| < ε) ∧
    (∀ i, i ≠ x.2.1 → H '' sourceTrace x.1 i ⊆ S → i ∉ A → (ST3.loopOf (η i)).diameter ≤ ε) ∧
    (∀ j, ST3.occurrenceLoop j ≠ y.2.1 → (ST3.occurrenceLoop j).trace ⊆ S → j ∉ B →
      (ST3.occurrenceLoop j).diameter ≤ ε)) ∧
  ∀ i : Fin 3, H (x.1.2.2.val i) ∈ S → dist (H (x.1.2.2.val i)) (y.1.2 i) < ε

/-- The numbers of the marked loop. -/
def NumbersNear (ε : ℝ) (x : FiniteMarked) (y : SphereMarked) : Prop :=
  (∀ flip : Bool, |markedFillingArea x (if flip then !x.2.2 else x.2.2) -
    ((y.1.1.1.2 : Measure ST3.Sphere)
      (S08.sideDomain y.2.1 (if flip then !y.2.2 else y.2.2))).toReal| < ε) ∧
  |(S03.bluePerimeter (ST1.representative x.1.2.1) x.2.1 : ℝ) / S03.B x.1.1 -
    intrinsicLength y.1.1.1 y.2.1| < ε ∧
  |(S03.redPerimeter (ST1.representative x.1.2.1) x.2.1 : ℝ) / S03.B x.1.1 -
    intrinsicLength y.1.1.1 y.2.1| < ε

/-- **Closeness side by side.** Two placements, which carry the marked interface onto the marked loop
and are `ε`-close along it; the first is good outside, the second inside of the loop. -/
def SidesNear (ε : ℝ) (x : FiniteMarked) (y : SphereMarked) : Prop :=
  ∃ (H H' : Source x.1 ≃ₜ ST3.Sphere) (η η' : SourceLoop x.1 → ST3.ParametrizedLoop),
    Placed x.1 H η ∧ Placed x.1 H' η' ∧ H '' sourceTrace x.1 x.2.1 = y.2.1.trace ∧
    (∀ u, H u ∈ y.2.1.trace ↔ H' u ∈ y.2.1.trace) ∧
    (∀ u, H u ∈ ST3.loopInterior y.2.1 ↔ H' u ∈ ST3.loopInterior y.2.1) ∧
    (∀ u, H u ∈ y.2.1.trace → dist (H u) (H' u) < ε) ∧
    SideNear ε x y (ST3.loopInterior y.2.1)ᶜ H η ∧
    SideNear ε x y (ST3.loopInterior y.2.1 ∪ y.2.1.trace) H' η' ∧ NumbersNear ε x y

theorem SideNear.mono {ε δ : ℝ} (h : ε ≤ δ) {x : FiniteMarked} {y : SphereMarked} {S : Set ST3.Sphere}
    {H : Source x.1 ≃ₜ ST3.Sphere} {η : SourceLoop x.1 → ST3.ParametrizedLoop}
    (hn : SideNear ε x y S H η) : SideNear δ x y S H η := by
  obtain ⟨h1, h2, ⟨A, B, a1, a2, ⟨e, a3⟩, a4, a5⟩, h3⟩ := hn
  exact ⟨fun t p q hp hq => (h1 t p q hp hq).trans_le h,
    fun F hF => (h2 F hF).trans (add_le_add
      (measure_mono (inter_subset_inter_left _ (Metric.thickening_mono h F))) (ENNReal.ofReal_le_ofReal h)),
    ⟨A, B, a1, a2, ⟨e, fun i => ⟨(a3 i).1.trans_le h, (a3 i).2.1.trans_le h, (a3 i).2.2.trans_le h⟩⟩,
      fun i h1 h2 h3 => (a4 i h1 h2 h3).trans h, fun j h1 h2 h3 => (a5 j h1 h2 h3).trans h⟩,
    fun i hi => (h3 i hi).trans_le h⟩

theorem SidesNear.mono {ε δ : ℝ} (h : ε ≤ δ) {x : FiniteMarked} {y : SphereMarked}
    (hn : SidesNear ε x y) : SidesNear δ x y := by
  obtain ⟨H, H', η, η', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hn
  exact ⟨H, H', η, η', a1, a2, a3, a4, a5, fun u hu => (a6 u hu).trans_le h, a7.mono h, a8.mono h,
    fun f => (a9 f).trans_le h, a10.trans_le h, a11.trans_le h⟩

/-- A connected set which misses the loop lies on one side. -/
theorem one_side {η : ST3.Loop} (hs : η.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace)
    {C : Set ST3.Sphere} (hC : IsPreconnected C) (hd : Disjoint C η.trace) :
    C ⊆ ST3.loopInterior η ∨ C ⊆ (ST3.loopInterior η ∪ η.trace)ᶜ := by
  have ho : IsOpen (ST3.loopInterior η) := P192.isOpen_jordan_inner.preimage
    ((continuous_const (y := (⟨η, hs, hi⟩ : P192.JordanLoop))).prodMk continuous_id)
  have he : (ST3.loopInterior η ∪ η.trace)ᶜ = connectedComponentIn η.traceᶜ OnePoint.infty := by
    ext z
    have h0 : z ∈ connectedComponentIn η.traceᶜ OnePoint.infty → z ∉ η.trace := fun hz =>
      connectedComponentIn_subset _ _ hz
    simp only [ST3.loopInterior, mem_union, mem_compl_iff]
    tauto
  have ho' : IsOpen (ST3.loopInterior η ∪ η.trace)ᶜ := by
    rw [he]; exact (P170.trace_isClosed η).isOpen_compl.connectedComponentIn
  refine hC.subset_or_subset ho ho' (Set.disjoint_left.2 fun z h1 h2 => h2 (Or.inl h1)) fun z hz => ?_
  by_cases h : z ∈ ST3.loopInterior η
  · exact Or.inl h
  · exact Or.inr fun h' => h'.elim h (Set.disjoint_left.1 hd hz)

/-- A connected set which is small on both closed sides of the loop is small. -/
theorem crossing {η : ST3.Loop} (hs : η.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace)
    {T : Type} [TopologicalSpace T] [PreconnectedSpace T] {f : T → ST3.Sphere} (hf : Continuous f)
    {a : ℝ} (ha : 0 < a)
    (h1 : ∀ p q, f p ∉ ST3.loopInterior η → f q ∉ ST3.loopInterior η → dist (f p) (f q) < a)
    (h2 : ∀ p q, f p ∈ ST3.loopInterior η ∪ η.trace → f q ∈ ST3.loopInterior η ∪ η.trace →
      dist (f p) (f q) < a) (p q : T) : dist (f p) (f q) < 2 * a := by
  have key : ∀ p q, f p ∈ ST3.loopInterior η → f q ∉ ST3.loopInterior η → dist (f p) (f q) < 2 * a := by
    intro p q hp hq
    obtain ⟨r, hr⟩ : ∃ r, f r ∈ η.trace := by
      by_contra hn
      push Not at hn
      have hd : Disjoint (range f) η.trace := Set.disjoint_left.2 fun z ⟨r, hr⟩ hz => hn r (hr ▸ hz)
      rcases one_side hs hi (isPreconnected_range hf) hd with h | h
      · exact hq (h ⟨q, rfl⟩)
      · exact h ⟨p, rfl⟩ (Or.inl hp)
    have h3 := h2 p r (Or.inl hp) (Or.inr hr)
    have h4 := h1 r q (fun h => h (Or.inl hr)) hq
    linarith [dist_triangle (f p) (f r) (f q)]
  by_cases hp : f p ∈ ST3.loopInterior η <;> by_cases hq : f q ∈ ST3.loopInterior η
  · linarith [h2 p q (Or.inl hp) (Or.inl hq)]
  · exact key p q hp hq
  · rw [dist_comm]; exact key q p hq hp
  · linarith [h1 p q hp hq]

#print axioms crossing
end CriticalFK.P191
