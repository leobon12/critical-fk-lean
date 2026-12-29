import CriticalFK.S12DefsObservations
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! P546: the winding passages of a test. `Encloses` depends only on the trace in [0,1], is kept by homeomorphisms,
grows with the two regions, and is a Borel condition on the path. -/
noncomputable section
open Set Topology MeasureTheory
namespace CriticalFK.P546
open S12

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem encloses_mono {p : ℝ → X} {A B A' B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B') (h : Encloses p A B) :
    Encloses p A' B' := by
  obtain ⟨h0, a, ha, b, hb, h1⟩ := h
  exact ⟨h0, a, hA ha, b, hB hb, h1⟩

theorem encloses_congr {p p' : ℝ → X} {A B : Set X} (h : EqOn p p' (Icc 0 1)) (hp : Encloses p A B) :
    Encloses p' A B := by
  unfold Encloses at hp ⊢
  rwa [← h.image_eq, ← h ⟨le_rfl, zero_le_one⟩, ← h ⟨zero_le_one, le_rfl⟩]

/-- A homeomorphism which maps the regions into regions. -/
theorem encloses_homeo (e : X ≃ₜ Y) {p : ℝ → X} {A B : Set X} {A' B' : Set Y} (hA : MapsTo e A A')
    (hB : MapsTo e B B') (h : Encloses p A B) : Encloses (fun t => e (p t)) A' B' := by
  obtain ⟨h0, a, ha, b, hb, h1⟩ := h
  refine ⟨congrArg e h0, e a, hA ha, e b, hB hb, fun c c0 c1 => ?_⟩
  obtain ⟨s, t, ht, hs⟩ := h1 ⟨fun s => e.symm (c s), e.symm.continuous.comp c.continuous⟩
    (by simp [c0]) (by simp [c1])
  exact ⟨s, t, ht, by simp [hs]⟩

theorem reads_congr {t : BufferedTest X} {p p' : ℝ → X} (h : EqOn p p' (Icc 0 1)) (ha : t.Accepts p')
    (hp : t.Reads p) : t.Reads p' :=
  ⟨ha, fun q hq => encloses_congr h (hp.2 q hq)⟩

theorem reads_iff {t : BufferedTest X} (h : t.loops = []) (p : ℝ → X) : t.Reads p ↔ t.Accepts p := by
  simp [BufferedTest.Reads, h]

/-- No curve in the complement of the trace. -/
theorem separates_iff {K : Set X} {a b : X} :
    (∀ c : C(unitInterval, X), c 0 = a → c 1 = b → ∃ s, c s ∈ K) ↔ ¬ JoinedIn Kᶜ a b := by
  constructor
  · rintro h ⟨γ, hγ⟩
    obtain ⟨s, hs⟩ := h γ.toContinuousMap γ.source γ.target
    exact hγ s hs
  · intro h c c0 c1
    by_contra hc
    push Not at hc
    exact h ⟨⟨c, c0, c1⟩, hc⟩

theorem joined_open [T2Space X] (a b : X) : IsOpen {p : C(ℝ, X) | JoinedIn (p '' Icc 0 1)ᶜ a b} := by
  have e : {p : C(ℝ, X) | JoinedIn (p '' Icc 0 1)ᶜ a b} =
      ⋃ γ : Path a b, {p : C(ℝ, X) | MapsTo p (Icc 0 1) (range γ)ᶜ} := by
    ext p
    simp only [JoinedIn, mem_ofPred_eq, mem_iUnion]
    refine exists_congr fun γ => ⟨fun h t ht => ?_, fun h t => ?_⟩
    · rintro ⟨s, hs⟩
      exact h s ⟨t, ht, hs.symm⟩
    · rintro ⟨s, hs, he⟩
      exact h hs ⟨t, he.symm⟩
  rw [e]
  exact isOpen_iUnion fun γ => ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc
    (isCompact_range γ.continuous).isClosed.isOpen_compl

/-- The points a and b may be taken from a countable dense set. -/
theorem encloses_dense [LocallyPathConnectedSpace X] [T2Space X] {D : Set X} (hD : Dense D) {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (p : C(ℝ, X)) : Encloses p A B ↔ p 0 = p 1 ∧
      ((B.Nonempty ∧ ∃ t ∈ Icc (0 : ℝ) 1, p t ∈ A) ∨ (A.Nonempty ∧ ∃ t ∈ Icc (0 : ℝ) 1, p t ∈ B) ∨
        ∃ a ∈ D ∩ A, ∃ b ∈ D ∩ B, ¬ JoinedIn (p '' Icc 0 1)ᶜ a b) := by
  unfold Encloses
  simp only [separates_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, h⟩
    by_cases h1 : a ∈ p '' Icc 0 1
    · obtain ⟨t, ht, rfl⟩ := h1
      exact .inl ⟨⟨b, hb⟩, t, ht, ha⟩
    by_cases h2 : b ∈ p '' Icc 0 1
    · obtain ⟨t, ht, rfl⟩ := h2
      exact .inr (.inl ⟨⟨a, ha⟩, t, ht, hb⟩)
    have hK : IsOpen (p '' Icc 0 1)ᶜ := (isCompact_Icc.image p.continuous).isClosed.isOpen_compl
    obtain ⟨a', ⟨ha1, ha2⟩, ha3⟩ := hD.inter_open_nonempty _ ((hK.pathComponentIn a).inter hA)
      ⟨a, mem_pathComponentIn_self h1, ha⟩
    obtain ⟨b', ⟨hb1, hb2⟩, hb3⟩ := hD.inter_open_nonempty _ ((hK.pathComponentIn b).inter hB)
      ⟨b, mem_pathComponentIn_self h2, hb⟩
    exact .inr (.inr ⟨a', ⟨ha3, ha2⟩, b', ⟨hb3, hb2⟩, fun hj =>
      h ((JoinedIn.trans ha1 hj).trans (JoinedIn.symm hb1))⟩)
  · rintro (⟨⟨b, hb⟩, t, ht, h⟩ | ⟨⟨a, ha⟩, t, ht, h⟩ | ⟨a, ha, b, hb, h⟩)
    · exact ⟨p t, h, b, hb, fun hj => hj.source_mem ⟨t, ht, rfl⟩⟩
    · exact ⟨a, ha, p t, h, fun hj => hj.target_mem ⟨t, ht, rfl⟩⟩
    · exact ⟨a, ha.2, b, hb.2, h⟩

theorem encloses_measurableSet [LocallyPathConnectedSpace X] [T2Space X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace C(ℝ, X)] [BorelSpace C(ℝ, X)] {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) :
    MeasurableSet {p : C(ℝ, X) | Encloses p A B} := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense X
  have meets {U : Set X} (hU : IsOpen U) : MeasurableSet {p : C(ℝ, X) | ∃ t ∈ Icc (0 : ℝ) 1, p t ∈ U} := by
    have e : {p : C(ℝ, X) | ∃ t ∈ Icc (0 : ℝ) 1, p t ∈ U} = ⋃ t ∈ Icc (0 : ℝ) 1, {p : C(ℝ, X) | p t ∈ U} := by
      ext; simp
    rw [e]
    exact (isOpen_biUnion fun t _ => hU.preimage (continuous_eval_const t)).measurableSet
  simp only [encloses_dense hD hA hB]
  refine (isClosed_eq (continuous_eval_const (0 : ℝ))
    (continuous_eval_const (1 : ℝ))).measurableSet.inter
    (((MeasurableSet.const _).inter (meets hA)).union (((MeasurableSet.const _).inter (meets hB)).union ?_))
  have e : {p : C(ℝ, X) | ∃ a ∈ D ∩ A, ∃ b ∈ D ∩ B, ¬ JoinedIn (p '' Icc 0 1)ᶜ a b} =
      ⋃ a ∈ D ∩ A, ⋃ b ∈ D ∩ B, {p : C(ℝ, X) | JoinedIn (p '' Icc 0 1)ᶜ a b}ᶜ := by
    ext p
    simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, exists_prop]
  change MeasurableSet {p : C(ℝ, X) | ∃ a ∈ D ∩ A, ∃ b ∈ D ∩ B, ¬ JoinedIn (p '' Icc 0 1)ᶜ a b}
  rw [e]
  exact .biUnion (hDc.mono inter_subset_left) fun a _ => .biUnion (hDc.mono inter_subset_left) fun b _ =>
    (joined_open a b).measurableSet.compl

instance sphere_locallyPathConnected : LocallyPathConnectedSpace (OnePoint ℂ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp)).isOpenEmbedding.locallyPathConnectedSpace

end CriticalFK.P546
