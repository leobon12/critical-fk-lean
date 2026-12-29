import CriticalFK.P553Assembly

/-! Finite algebraic certificates for the existential atom interface.
These lemmas do not identify physical primitive circles. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P553

def boundedPatchVectors (c : I01.FiniteChartCode) (β : ℕ → ℕ) :
    Set (IntVec c.key.schema.first.length) :=
  {y | SinglePatch ((I01.compiledProgram c).compile.M y) ∧
    ∀ b, (I01.compiledProgram c).compile.M y b ∈
      intBox (c.dim b) (β ((I01.compiledProgram c).complexity b))}

theorem boundedPatchVectors_mono (c : I01.FiniteChartCode) {β γ : ℕ → ℕ}
    (h : ∀ n, β n ≤ γ n) : boundedPatchVectors c β ⊆ boundedPatchVectors c γ := by
  intro y hy
  exact ⟨hy.1, fun b => I01.intBox_mono (h _) (hy.2 b)⟩

theorem span_top_of_units {d : ℕ} (G : Set (IntVec d))
    (h : ∀ i, Pi.single i (1 : ℤ) ∈ Submodule.span ℤ G) :
    Submodule.span ℤ G = ⊤ := by
  apply top_unique
  intro y _
  rw [← LinearMap.sum_single_apply (fun _ : Fin d => ℤ) y]
  apply Submodule.sum_mem
  intro i _
  have he : (Pi.single i (y i) : IntVec d) = y i • Pi.single i (1 : ℤ) := by
    rw [← Pi.single_smul]
    simp
  rw [he]
  exact Submodule.smul_mem _ _ (h i)

theorem finite_spanning_subset {d : ℕ} (G : Set (IntVec d))
    (h : Submodule.span ℤ G = ⊤) :
    ∃ S : Finset (IntVec d), (S : Set (IntVec d)) ⊆ G ∧ Submodule.span ℤ (S : Set (IntVec d)) = ⊤ := by
  let U : Finset (IntVec d) := Finset.univ.image (fun i => Pi.single i (1 : ℤ))
  have hu : (U : Set (IntVec d)) ⊆ (Submodule.span ℤ G : Set (IntVec d)) := by rw [h]; exact Set.subset_univ _
  obtain ⟨S, hS, hU⟩ := Submodule.subset_span_finite_of_subset_span hu
  exact ⟨S, hS, span_top_of_units _ (fun i => hU (by simp [U]))⟩

def vectorAtom {d : ℕ} (y : IntVec d) : S12.PairedAtom := ⟨Encodable.encode y, 0⟩

def vectorArcs {d : ℕ} (S : Finset (IntVec d)) (i : Fin d) : List S12.CountingArc :=
  S.toList.map fun y => ⟨Encodable.encode y, -1, 1, y i⟩

theorem vectorArcs_count {d : ℕ} (S : Finset (IntVec d)) (y : IntVec d) (hy : y ∈ S) :
    S12.atomVector (vectorArcs S) (vectorAtom y) = y := by
  funext i
  simp [S12.atomVector, vectorArcs, vectorAtom, S12.CountingArc.count,
    List.map_map, Encodable.encode_inj, hy]

theorem vectorArcs_range {d : ℕ} (S : Finset (IntVec d)) :
    S12.atomVector (vectorArcs S) '' (vectorAtom '' (S : Set (IntVec d))) = (S : Set (IntVec d)) := by
  ext y
  constructor
  · rintro ⟨a, ⟨v, hv, rfl⟩, rfl⟩
    simpa only [vectorArcs_count S v hv] using hv
  · intro hy
    exact ⟨vectorAtom y, ⟨y, hy, rfl⟩, vectorArcs_count S y hy⟩

theorem atoms_of_unit_membership {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere)
    (β : ℕ → ℕ)
    (h : ∀ k, ∀ᵐ _z ∂I01.compiledChartLaw p buffers k,
      ∀ i, Pi.single i (1 : ℤ) ∈
        Submodule.span ℤ (boundedPatchVectors (I01.chartIndex k).1 β)) :
    ∃ A : I01.ChartAtoms Ω, S12.U7_11a (I01.chartProjections p buffers A) := by
  let S (k : ℕ) : Finset (IntVec (I01.chartIndex k).1.key.schema.first.length) :=
    if H : ∃ S : Finset (IntVec (I01.chartIndex k).1.key.schema.first.length),
        (S : Set (IntVec (I01.chartIndex k).1.key.schema.first.length)) ⊆ boundedPatchVectors (I01.chartIndex k).1 β ∧
        Submodule.span ℤ (S : Set (IntVec (I01.chartIndex k).1.key.schema.first.length)) = ⊤ then H.choose else ∅
  let A : I01.ChartAtoms Ω :=
    { I01.noAtoms Ω with
      arcs := fun k _ => vectorArcs (S k)
      generic := fun k _ => vectorAtom '' (S k : Set (IntVec (I01.chartIndex k).1.key.schema.first.length)) }
  refine ⟨A, β, fun k => ?_⟩
  filter_upwards [h k] with z hz
  have hex := finite_spanning_subset _ (span_top_of_units _ hz)
  have hS : (S k : Set (IntVec (I01.chartIndex k).1.key.schema.first.length)) ⊆ boundedPatchVectors (I01.chartIndex k).1 β ∧
      Submodule.span ℤ (S k : Set (IntVec (I01.chartIndex k).1.key.schema.first.length)) = ⊤ := by
    dsimp only [S]
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hg : (I01.chartProjections p buffers A).generators k z = (S k : Set (IntVec (I01.chartIndex k).1.key.schema.first.length)) :=
    vectorArcs_range (S k)
  rw [hg]
  refine ⟨hS.2, fun y hy => (hS.1 hy).1, fun b => ⟨?_, ?_, fun y hy => (hS.1 hy).2 b⟩⟩
  · change (I01.chartIndex k).1.dim b ≤ (I01.chartIndex k).1.dim b + _ + _
    omega
  · change ((I01.chartIndex k).1.localChunks b).card ≤
      (I01.chartIndex k).1.dim b + ((I01.chartIndex k).1.localChunks b).card + _
    omega

#print axioms atoms_of_unit_membership

end CriticalFK.P553
