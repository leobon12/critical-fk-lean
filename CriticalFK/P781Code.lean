import CriticalFK.P189Borel

/-! P781, part 1: projections of Borel sets along standard Borel spaces, as a calculus of
predicates; a set with coded complement and coded itself is Borel (Suslin). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace CriticalFK.P781

variable {X Y W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]

/-- `A` is the projection of a Borel set along the Baire space. -/
def Cod (A : Set X) : Prop :=
  ∃ Q : Set (X × (ℕ → ℕ)), MeasurableSet Q ∧ ∀ x, x ∈ A ↔ ∃ w, (x, w) ∈ Q

/-- Any standard Borel space of witnesses may be used. -/
theorem Cod.mk [StandardBorelSpace W] {A : Set X} {Q : Set (X × W)} (hQ : MeasurableSet Q)
    (h : ∀ x, x ∈ A ↔ ∃ w, (x, w) ∈ Q) : Cod A := by
  rcases isEmpty_or_nonempty W with hW | hW
  · exact ⟨∅, MeasurableSet.empty, fun x => by simp [h]⟩
  · let _ := upgradeStandardBorel W
    obtain ⟨f, hf, hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective W
    refine ⟨(fun p : X × (ℕ → ℕ) => (p.1, f p.2)) ⁻¹' Q,
      hQ.preimage (measurable_fst.prodMk (hf.measurable.comp measurable_snd)), fun x => ?_⟩
    rw [h]
    exact ⟨fun ⟨w, hw⟩ => by obtain ⟨v, rfl⟩ := hs w; exact ⟨v, hw⟩, fun ⟨v, hv⟩ => ⟨f v, hv⟩⟩

theorem Cod.of_meas {A : Set X} (h : MeasurableSet A) : Cod A :=
  ⟨Prod.fst ⁻¹' A, measurable_fst h, fun _ => ⟨fun hx => ⟨0, hx⟩, fun ⟨_, hx⟩ => hx⟩⟩

theorem Cod.preimage {A : Set X} (h : Cod A) {f : Y → X} (hf : Measurable f) : Cod (f ⁻¹' A) := by
  obtain ⟨Q, hQ, hA⟩ := h
  exact ⟨(fun p : Y × (ℕ → ℕ) => (f p.1, p.2)) ⁻¹' Q,
    hQ.preimage ((hf.comp measurable_fst).prodMk measurable_snd), fun y => hA (f y)⟩

theorem Cod.inter {A B : Set X} (hA : Cod A) (hB : Cod B) : Cod (A ∩ B) := by
  obtain ⟨Q, hQ, hA⟩ := hA
  obtain ⟨R, hR, hB⟩ := hB
  refine Cod.mk (W := (ℕ → ℕ) × (ℕ → ℕ))
    (Q := (fun p => (p.1, p.2.1)) ⁻¹' Q ∩ (fun p => (p.1, p.2.2)) ⁻¹' R)
    ((hQ.preimage (by fun_prop)).inter (hR.preimage (by fun_prop))) fun x => ?_
  rw [mem_inter_iff, hA, hB]
  exact ⟨fun ⟨⟨u, hu⟩, v, hv⟩ => ⟨(u, v), hu, hv⟩, fun ⟨p, hu, hv⟩ => ⟨⟨p.1, hu⟩, p.2, hv⟩⟩

theorem Cod.proj [StandardBorelSpace W] {A : Set (X × W)} (h : Cod A) :
    Cod {x | ∃ w, (x, w) ∈ A} := by
  obtain ⟨Q, hQ, hA⟩ := h
  refine Cod.mk (W := W × (ℕ → ℕ)) (Q := (fun p => ((p.1, p.2.1), p.2.2)) ⁻¹' Q)
    (hQ.preimage (by fun_prop)) fun x => ?_
  simp only [mem_ofPred_eq, hA]
  exact ⟨fun ⟨u, v, hv⟩ => ⟨(u, v), hv⟩, fun ⟨p, hp⟩ => ⟨p.1, p.2, hp⟩⟩

theorem Cod.congr {A B : Set X} (h : Cod A) (e : ∀ x, x ∈ B ↔ x ∈ A) : Cod B := by
  rwa [show B = A from Set.ext e]

/-- Suslin: coded together with the complement is Borel. -/
theorem Cod.meas [StandardBorelSpace X] {A : Set X} (h : Cod A) (hc : Cod Aᶜ) :
    MeasurableSet A := by
  let _ := upgradeStandardBorel X
  have key : ∀ {B : Set X}, Cod B → AnalyticSet B := by
    rintro B ⟨Q, hQ, hB⟩
    have e : B = Prod.fst '' Q := by
      ext x
      rw [hB]
      exact ⟨fun ⟨w, hw⟩ => ⟨_, hw, rfl⟩, by rintro ⟨⟨y, w⟩, hw, rfl⟩; exact ⟨w, hw⟩⟩
    rw [e]
    exact hQ.analyticSet.image_of_continuous continuous_fst
  exact (key h).measurableSet_of_compl (key hc)

theorem forall_meas {ι : Type} [Countable ι] {p : ι → X → Prop} (h : ∀ i, MeasurableSet {x | p i x}) :
    MeasurableSet {x | ∀ i, p i x} := by
  have e : {x | ∀ i, p i x} = ⋂ i, {x | p i x} := by ext x; simp
  rw [e]; exact MeasurableSet.iInter h

/-- An equation for a map which is defined on a Borel set only. -/
theorem eq_on_meas [MeasurableEq Y]
    {G : Set X} (hG : MeasurableSet G) {g : G → Y} {f : G → Y} (hg : Measurable g)
    (hf : Measurable f) : MeasurableSet {x | ∃ h : x ∈ G, g ⟨x, h⟩ = f ⟨x, h⟩} := by
  have e : {x | ∃ h : x ∈ G, g ⟨x, h⟩ = f ⟨x, h⟩} = Subtype.val '' {x : G | g x = f x} := by
    ext x
    exact ⟨fun ⟨h, e⟩ => ⟨⟨x, h⟩, e, rfl⟩, by rintro ⟨⟨x, h⟩, e, rfl⟩; exact ⟨h, e⟩⟩
  rw [e]
  exact hG.subtype_image (measurableSet_eq_fun hg hf)

/-- Projection of a closed set along a compact space. -/
theorem closed_proj {K Z : Type} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Z]
    {C : Set (K × Z)} (hC : IsClosed C) : IsClosed {z | ∃ k, (k, z) ∈ C} := by
  have e : {z | ∃ k, (k, z) ∈ C} = Prod.snd '' C := by
    ext z
    exact ⟨fun ⟨k, h⟩ => ⟨_, h, rfl⟩, by rintro ⟨⟨k, y⟩, h, rfl⟩; exact ⟨k, h⟩⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ hC

end CriticalFK.P781
