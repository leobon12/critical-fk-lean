import CriticalFK.P553Plan
import CriticalFK.P879Algebra

/-! `P553.Gap2` fails for a chart in which two different blocks read the same bridge
coordinate. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07 CriticalFK.S12
open scoped Classical BigOperators
namespace CriticalFK.P876
open I01

/-- The combination `w` of the readings of block `b` is the first coordinate `i`, up to
discrepancies and a constant, on every realization of the code. -/
def ReadsCoordinate (c : FiniteChartCode) (b : Fin c.blocks) (w : Fin (c.dim b) → ℤ)
    (i : Fin c.key.schema.first.length) (u : Fin c.key.schema.chunks → ℤ) (k : ℤ) : Prop :=
  ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
    ∑ j, w j * (slotRowValue c.key x P m c.rows[b][j]).getD 0 =
      (chartCoordinates c.key x P m).Y i +
        ∑ a, u a * (chartCoordinates c.key x P m).e a + k

/-- On a compilable chart the same identity holds for the matrix on ALL integer vectors. -/
theorem matrix_reads (c : FiniteChartCode) (hc : c.Compilable) (b : Fin c.blocks)
    (w : Fin (c.dim b) → ℤ) (i : Fin c.key.schema.first.length)
    (u : Fin c.key.schema.chunks → ℤ) (k : ℤ) (h : ReadsCoordinate c b w i u k)
    (y : IntVec c.key.schema.first.length) :
    ∑ j, w j * (compiledProgram c).compile.M y b j = y i := by
  let row := fun j => ((compiledProgram c).row b j).compile
  obtain ⟨e, he⟩ := P879.exists_expression (⟨∑ j, w j • (row j).first,
    ∑ j, w j • (row j).discrepancy, ∑ j, w j * (row j).constant⟩ : IntegerRow
      c.key.schema.first.length c.key.schema.chunks)
  obtain ⟨e', he'⟩ := P879.exists_expression (⟨LinearMap.proj i,
    ∑ a, u a • LinearMap.proj a, k⟩ : IntegerRow
      c.key.schema.first.length c.key.schema.chunks)
  have key : e.compile = e'.compile := by
    refine hc.1 e e' fun x P m hx => ?_
    rw [← compile_eval, ← compile_eval, he, he']
    have H := h x P m hx
    have hv : ∀ j, (slotRowValue c.key x P m c.rows[b][j]).getD 0 =
        (row j).eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e := by
      intro j
      rw [compiledProgram_exact c hc x P m hx b j, compile_eval]
      rfl
    simp only [hv] at H
    simp only [IntegerRow.eval, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.proj_apply] at H ⊢
    rw [← H]
    simp only [mul_add, Finset.sum_add_distrib]
  rw [he, he'] at key
  have := congrArg (fun f => f y) (congrArg IntegerRow.first key)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.proj_apply] at this
  exact this

/-- Two different blocks read the coordinate `i`. -/
def SharedAt (c : FiniteChartCode) (i : Fin c.key.schema.first.length) : Prop :=
  ∃ (b b' : Fin c.blocks) (w : Fin (c.dim b) → ℤ) (w' : Fin (c.dim b') → ℤ)
    (u u' : Fin c.key.schema.chunks → ℤ) (k k' : ℤ), b ≠ b' ∧
    ReadsCoordinate c b w i u k ∧ ReadsCoordinate c b' w' i u' k'

/-- A shared coordinate vanishes on every vector with single-patch image. No bound is used. -/
theorem shared_eq_zero (c : FiniteChartCode) (hc : c.Compilable)
    (i : Fin c.key.schema.first.length) (hs : SharedAt c i)
    (y : IntVec c.key.schema.first.length)
    (hy : SinglePatch ((compiledProgram c).compile.M y)) : y i = 0 := by
  obtain ⟨b, b', w, w', u, u', k, k', hb, h, h'⟩ := hs
  rcases hy b b' hb with h0 | h0
  · rw [← matrix_reads c hc b w i u k h y, h0]; simp
  · rw [← matrix_reads c hc b' w' i u' k' h' y, h0]; simp

theorem unit_not_mem (c : FiniteChartCode) (hc : c.Compilable)
    (i : Fin c.key.schema.first.length) (hs : SharedAt c i) (β : ℕ → ℕ) :
    Pi.single i (1 : ℤ) ∉ Submodule.span ℤ (P553.boundedPatchVectors c β) := by
  intro h
  have hle : Submodule.span ℤ (P553.boundedPatchVectors c β) ≤
      LinearMap.ker (LinearMap.proj i : IntVec c.key.schema.first.length →ₗ[ℤ] ℤ) :=
    Submodule.span_le.2 fun y hy => shared_eq_zero c hc i hs y hy.1
  have := LinearMap.mem_ker.1 (hle h)
  simp at this

/-- The image lattice itself does not split. -/
theorem not_splitImage (c : FiniteChartCode) (hc : c.Compilable)
    (i : Fin c.key.schema.first.length) (hs : SharedAt c i) :
    ¬ SplitImage (compiledProgram c).compile.M := by
  intro h
  obtain ⟨b, b', w, w', u, u', k, k', hb, hr, hr'⟩ := hs
  let v : (a : Fin c.blocks) → IntVec (c.dim a) :=
    fun a => if a = b then (compiledProgram c).compile.M (Pi.single i 1) a else 0
  have hv : v ∈ LinearMap.range (compiledProgram c).compile.M := by
    rw [h, Submodule.mem_pi]
    intro a _
    by_cases ha : a = b
    · exact ⟨Pi.single i 1, by simp [v, ha, patchMap]⟩
    · simp [v, ha]
  obtain ⟨y, hy⟩ := hv
  have h1 := matrix_reads c hc b w i u k hr y
  have h2 := matrix_reads c hc b' w' i u' k' hr' y
  have h3 := matrix_reads c hc b w i u k hr (Pi.single i 1)
  rw [hy] at h1 h2
  simp only [v, ite_eq_right hb.symm, ite_true] at h1 h2
  rw [h3] at h1
  simp at h1 h2
  omega

theorem compilable_of_law {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere) (k : ℕ)
    (hk : compiledChartLaw p buffers k ≠ 0) : (chartIndex k).1.Compilable := by
  by_contra hn
  exact hk (ite_eq_right hn)

/-- One chart of positive retained mass with a shared bridge coordinate refutes `Gap2`. -/
theorem Gap2_refuted {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere) (hb : buffers.Separated)
    (hp : IsMarkedPrimaryExtraction p) (k : ℕ) (hk : compiledChartLaw p buffers k ≠ 0)
    (i : Fin (chartIndex k).1.key.schema.first.length) (j : ℕ)
    (hi : (chartIndex k).1.key.schema.first[i] = .bridge j)
    (hs : SharedAt (chartIndex k).1 i) : ¬ P553.Gap2 := by
  intro h
  obtain ⟨β, hβ⟩ := h Ω p B buffers hb hp
  have : (ae (compiledChartLaw p buffers k)).NeBot := ae_neBot.2 hk
  obtain ⟨_, hz⟩ := (hβ k).exists
  exact unit_not_mem _ (compilable_of_law p buffers k hk) i hs β
    (hz i (by rw [hi]; rfl))

/-- The same chart refutes the target `U7_11a` and Lemma 7.11 (splitting); here the shared
coordinate may be of any kind. -/
theorem U7_11a_refuted {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere) (hb : buffers.Separated)
    (hp : IsMarkedPrimaryExtraction p) (k : ℕ) (hk : compiledChartLaw p buffers k ≠ 0)
    (i : Fin (chartIndex k).1.key.schema.first.length)
    (hs : SharedAt (chartIndex k).1 i) : ¬ I01.L7_11_split ∧ ¬ I01.U7_11a := by
  have h : ¬ I01.L7_11_split := by
    intro h
    have hne : (ae (compiledChartLaw p buffers k)).NeBot := ae_neBot.2 hk
    have hz : ∀ᵐ _z ∂compiledChartLaw p buffers k,
      SplitImage (compiledProgram (chartIndex k).1).compile.M :=
      h Ω p B buffers (noAtoms Ω) hb hp k
    obtain ⟨_, hz⟩ := hz.exists
    exact not_splitImage _ (compilable_of_law p buffers k hk) i hs hz
  exact ⟨h, fun h' => h (I01.L7_11_split_of h')⟩

/-- The five rows of the counterexample. Block `b`: from the sweep which created the paired
slot to the bridge (`near`), and to the sweep after the bridge (`next`). Block `b'`, inside
of the detached disk: from the piece `X` to the second bridge (`far`), the left change of the
first sweep (`change`), and from `X` to this sweep (`start`). -/
def CrossedBridge (c : FiniteChartCode) (i : Fin c.key.schema.first.length) : Prop :=
  ∃ (b b' : Fin c.blocks) (near next : Fin (c.dim b)) (far change start : Fin (c.dim b')),
    b ≠ b' ∧ ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
      let v := fun (b : Fin c.blocks) (j : Fin (c.dim b)) =>
        (slotRowValue c.key x P m c.rows[b][j]).getD 0
      v b near - v b next - 2 = (chartCoordinates c.key x P m).Y i ∧
      v b' far - v b' change - v b' start = (chartCoordinates c.key x P m).Y i

theorem shared_of_crossed (c : FiniteChartCode) (i : Fin c.key.schema.first.length)
    (h : CrossedBridge c i) : SharedAt c i := by
  obtain ⟨b, b', r, s, r', d, t, hb, H⟩ := h
  refine ⟨b, b', Pi.single r 1 - Pi.single s 1,
    Pi.single r' 1 - Pi.single d 1 - Pi.single t 1, 0, 0, 2, 0, hb, ?_, ?_⟩
  · intro x P m hx
    have := (H x P m hx).1
    simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply] at this ⊢
    omega
  · intro x P m hx
    have := (H x P m hx).2
    simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply] at this ⊢
    omega

#print axioms Gap2_refuted
#print axioms U7_11a_refuted
#print axioms shared_of_crossed

end CriticalFK.P876
