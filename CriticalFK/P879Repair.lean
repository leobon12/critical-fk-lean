import CriticalFK.P879Algebra
import CriticalFK.P553Plan
import CriticalFK.P550Plan

/-! `P553.Gap5` says exactly that every chart code of positive retained mass absorbs its
remote discrepancies (`gap5_iff`). It fails as soon as one such code has a crossed chunk
(`Gap5_refuted`). The corrected chart library keeps the absorbing codes only, as the paper
does on p.118 ("Make all other such chunks retained for that patch"), and the compiler has
to supply them with positive mass (`FiniteChartCompilation_repaired`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P879
open I01

/-- The sample does not occur in the conclusion of `P553.Gap5`. -/
theorem gap5_iff : P553.Gap5 ↔ ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
    B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
    IsMarkedPrimaryExtraction p → ∀ k, compiledChartLaw p buffers k ≠ 0 →
      Absorbs (chartIndex k).1 := by
  constructor
  · intro h Ω _ p B buffers hb hp k hk
    have : (ae (compiledChartLaw p buffers k)).NeBot := ae_neBot.2 hk
    obtain ⟨_, hz⟩ := (h Ω p B buffers hb hp k).exists
    exact hz
  · intro h Ω _ p B buffers hb hp k
    by_cases hk : compiledChartLaw p buffers k = 0
    · rw [hk]; simp
    · exact .of_forall fun _ => h Ω p B buffers hb hp k hk

/-- A chunk `a` which block `b` does not retain, between two interfaces of `b` which are
seen from both sides of the ring: the inner and the outer distance of the two interfaces
differ by the discrepancies of the retained chunk `a₀` and of `a`. -/
def Crossed (c : FiniteChartCode) : Prop :=
  ∃ (b : Fin c.blocks) (outer outer' inner inner' : Fin (c.dim b))
    (a₀ a : Fin c.key.schema.chunks) (k : ℤ), a ≠ a₀ ∧ a ∉ c.localChunks b ∧
    ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
      let v := fun i : Fin (c.dim b) => (slotRowValue c.key x P m c.rows[b][i]).getD 0
      (v inner' - v inner) - (v outer' - v outer) =
        (chartCoordinates c.key x P m).e a₀ + (chartCoordinates c.key x P m).e a + k

/-- One crossed chart of positive retained mass refutes the gap. -/
theorem Gap5_refuted {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere) (hb : buffers.Separated)
    (hp : IsMarkedPrimaryExtraction p) (k : ℕ) (hk : compiledChartLaw p buffers k ≠ 0)
    (hx : Crossed (chartIndex k).1) : ¬ P553.Gap5 := by
  intro h
  have hc : (chartIndex k).1.Compilable := by
    by_contra hn
    exact hk (ite_eq_right hn)
  obtain ⟨b, o, o', i, i', a₀, a, n, hne, ha, H⟩ := hx
  exact crossed_not_absorbs _ hc b o o' i i' a₀ a n hne ha H
    (gap5_iff.1 h Ω p B buffers hb hp k hk)

/-- Corrected `I01.compiledChartLaw`: one more property of the code. -/
def libraryLaw {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere) (h : ℕ) : Measure (Ω × MosaicMarks) :=
  if (chartIndex h).1.Compilable ∧ Absorbs (chartIndex h).1 then
    (limitChartMeasure p (chartIndex h).1 (chartIndex h).2).restrict
      {z | RetainedChart p buffers (chartIndex h).1 z} else 0

/-- `P553.Gap5` for the corrected library. -/
def Gap5_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
    B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
    IsMarkedPrimaryExtraction p →
      ∀ k, ∀ᵐ _z ∂libraryLaw p buffers k, ∀ b a,
        let π := (compiledProgram (chartIndex k).1).compile
        a ∉ π.localColumns b → π.column a b ∈ π.lattice b

theorem Gap5_repaired_of : Gap5_repaired := by
  intro Ω _ p B buffers _ _ k
  by_cases h : (chartIndex k).1.Compilable ∧ Absorbs (chartIndex k).1
  · exact .of_forall fun _ => h.2
  · rw [libraryLaw, ite_eq_right h]; simp

/-- Whatever holds on the present library holds on the corrected one: no other statement
about `compiledChartLaw` is weakened or lost by the change. -/
theorem library_ae {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere) (k : ℕ)
    {Q : Ω × MosaicMarks → Prop} (h : ∀ᵐ z ∂compiledChartLaw p buffers k, Q z) :
    ∀ᵐ z ∂libraryLaw p buffers k, Q z := by
  by_cases hc : (chartIndex k).1.Compilable ∧ Absorbs (chartIndex k).1
  · rw [libraryLaw, ite_eq_left hc]
    rw [compiledChartLaw_of p buffers k hc.1] at h
    have e : {z | (chartIndex k).1.Absorbs ∧ RetainedChart p buffers (chartIndex k).1 z} =
        {z | RetainedChart p buffers (chartIndex k).1 z} := by
      ext z; exact and_iff_right hc.2
    rwa [e] at h
  · rw [libraryLaw, ite_eq_right hc]; simp

theorem Gap5_of_contract
    (h : ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (B : ℕ)
      (buffers : S12.PrivateBuffers B ST1.Sphere) (k : ℕ),
      compiledChartLaw p buffers k = libraryLaw p buffers k) : P553.Gap5 := by
  intro Ω _ p B buffers hb hp k
  rw [h Ω p B buffers k]
  exact Gap5_repaired_of Ω p B buffers hb hp k

/-- SUPERSEDED by `FiniteChartCompilation_clean`: asked for all separated buffers, also for
those which a limiting piece merely touches. No plan names it any more. -/
def FiniteChartCompilation_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ᵐ ω ∂p.law,
        P550.SupportedCharts p b ω (fun c => c.Compilable ∧ Absorbs c)

/-- `I01.FiniteChartCompilation` in the form of `P550.SupportedCharts`: the compiled chart also absorbs
its remote discrepancies. This keeps the content of p.118 as an obligation about positive mass. -/
def FiniteChartCompilation_clean : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ᵐ ω ∂p.law, CleanAt p b ω →
        P550.SupportedCharts p b ω (fun c => c.Compilable ∧ Absorbs c)

theorem FiniteChartCompilation_clean_iff :
    FiniteChartCompilation_clean ↔ I01.FiniteChartCompilation := by
  constructor <;> intro h Ω _ p hp hm B b hb <;> filter_upwards [h Ω p hp hm B b hb] with ω hω hc <;>
    obtain ⟨k, E, hE, hs, hm⟩ := hω hc
  · exact ⟨k, E, hE, hs, fun m hE' => let ⟨c, ⟨h1, h2⟩, h3⟩ := hm m hE'; ⟨c, h1, h2, h3⟩⟩
  · exact ⟨k, E, hE, hs, fun m hE' => let ⟨c, h1, h2, h3⟩ := hm m hE'; ⟨c, ⟨h1, h2⟩, h3⟩⟩

theorem FiniteChartCompilation_of_repaired (h : FiniteChartCompilation_repaired) :
    I01.FiniteChartCompilation := by
  intro Ω _ p hp hm B b hb
  filter_upwards [h Ω p hp hm B b hb] with ω ⟨k, E, hE, hs, hm⟩ _
  exact ⟨k, E, hE, hs, fun m hE' => let ⟨c, ⟨h1, h2⟩, h3⟩ := hm m hE'; ⟨c, h1, h2, h3⟩⟩

/-- The new obligation of P550, in the form of its other gaps. Refine a compilable chart
near one generic place of every chunk which touches no protected set: the pieces which
consume the two sides there become small, so they touch no protected set either. Then one
inner base at that place changes no reading of a block (`column_mem_of_pair`). -/
def AbsorbingRefinement : Prop :=
  I01.FiniteFanRealization → I01.U7_6a →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ᵐ ω ∂p.law,
        CleanAt p b ω → P550.SupportedCharts p b ω FiniteChartCode.Compilable →
          P550.SupportedCharts p b ω (fun c => c.Compilable ∧ Absorbs c)

theorem FiniteChartCompilation_repaired_plan (hfan : I01.FiniteFanRealization)
    (hinc : I01.U7_6a) (h : I01.FiniteChartCompilation) (g : AbsorbingRefinement) :
    FiniteChartCompilation_clean := by
  intro Ω _ p hp hm B b hb
  filter_upwards [h Ω p hp hm B b hb, g hfan hinc Ω p hp hm B b hb] with ω h1 h2 hω
  obtain ⟨k, E, hE, hs, hm⟩ := h1 hω
  exact h2 hω ⟨k, E, hE, hs, fun m hE' => let ⟨c, h1, _, h3⟩ := hm m hE'; ⟨c, h1, h3⟩⟩

#print axioms gap5_iff
#print axioms Gap5_refuted
#print axioms Gap5_repaired_of
#print axioms library_ae
#print axioms FiniteChartCompilation_clean_iff
#print axioms Gap5_of_contract
#print axioms FiniteChartCompilation_repaired_plan

end CriticalFK.P879
