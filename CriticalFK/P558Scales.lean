import CriticalFK.I01StatementsActualCharts

/-! Continuity of the actual chart's scale reader, including all padding slots. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P558
open I01

theorem continuous_list_read {X A ι : Type*} [TopologicalSpace X]
    [TopologicalSpace A] (l : List ι) (f : ι → X → A) (d : A)
    (hf : ∀ i ∈ l, Continuous (f i)) (k : ℕ) :
    Continuous (fun x => ((l.map (fun i => f i x))[k]?).getD d) := by
  induction l generalizing k with
  | nil => simpa using (continuous_const : Continuous (fun _ : X => d))
  | cons i l ih =>
    cases k with
    | zero => simpa using hf i (by simp)
    | succ k =>
      simpa using ih (fun j hj => hf j (by simp [hj])) k

theorem continuous_macro (c : FiniteChartCode) (q : SlotRowQuery) :
    Continuous (fun s : ChartScales =>
      (compiledRow c q).compile.macroscopic (fun i => s.1 i)) := by
  unfold S12.IntegerRow.macroscopic
  fun_prop

theorem continuous_scaleParameter (c : FiniteChartCode) (b : Fin c.blocks) :
    Continuous (scaleParameter c b) := by
  let row := fun q (s : ChartScales) =>
    (compiledRow c q).compile.macroscopic (fun i => s.1 i)
  let fs : List (ChartScales → ℝ) :=
    (List.ofFn fun i : Fin (c.dim b) => row c.rows[b][i]) ++
    ((compiledLayout c b).sweeps.map fun i s => s.2.1 i) ++
    ((compiledLayout c b).chunks.map fun j => row (.outer j))
  have hf : ∀ f ∈ fs, Continuous f := by
    intro f h
    simp only [fs, List.mem_append, List.mem_ofFn, List.mem_map] at h
    rcases h with (⟨i, rfl⟩ | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩
    · exact continuous_macro c _
    · fun_prop
    · exact continuous_macro c _
  apply Continuous.prodMk
  · apply continuous_pi
    intro k
    convert continuous_list_read fs (fun f => f) 0 hf k using 1
    simp [fs, row, List.map_append, List.map_ofFn, List.map_map, Function.comp_def]
  · apply continuous_pi
    intro k
    change Continuous (fun s : ChartScales =>
      match (compiledLayout c b).sweeps[k]? with
      | some i => s.2.2 i
      | none => stepWordPath 0 [])
    cases (compiledLayout c b).sweeps[k]? <;> fun_prop

theorem measurable_scaleParameter (c : FiniteChartCode) (b : Fin c.blocks) :
    Measurable (scaleParameter c b) := (continuous_scaleParameter c b).measurable

#print axioms continuous_scaleParameter
#print axioms measurable_scaleParameter

end CriticalFK.P558
