import CriticalFK.P418Vertex
import CriticalFK.S19DefsExperiments

/-! P418: given the map, two independent area points lie on flags of one primal vertex with probability
at most (largest degree)/(2n). No hypotheses. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal Classical
namespace CriticalFK.P418
open ST1

variable {n : ℕ+}

def flagVertex (σ : Rotation n) (t : ST1.Flag n) : Vertex σ := (vertexGraph σ).connectedComponentMk t.1

theorem flag_count (σ : Rotation n) (d : Dart n) :
    (Finset.univ.filter fun t : ST1.Flag n =>
      flagVertex σ t = (vertexGraph σ).connectedComponentMk d).card = 2 * S19.incidenceDegree σ d := by
  have h : (Finset.univ.filter fun t : ST1.Flag n =>
      flagVertex σ t = (vertexGraph σ).connectedComponentMk d) =
      (Finset.univ.filter fun b : Dart n => (vertexGraph σ).connectedComponentMk b =
        (vertexGraph σ).connectedComponentMk d) ×ˢ (Finset.univ : Finset Bool) := by
    ext t; simp [flagVertex]
  rw [h, Finset.card_product, mul_comm]
  simp [S19.incidenceDegree]

/-- The points whose flag has the vertex `w`. -/
def cell (M : PlanarMap n) (w : Vertex M.val) : Set (FlagSphere M.val) :=
  {x | flagVertex M.val (S22.containingFlag M x) = w}

theorem cell_measurable (M : PlanarMap n) (w : Vertex M.val) : MeasurableSet (cell M w) :=
  containingFlag_measurable M (toFinite {t | flagVertex M.val t = w}).measurableSet

theorem cell_area (M : PlanarMap n) {D : ℝ} (hD : ∀ a, (S19.incidenceDegree M.val a : ℝ) ≤ D)
    (w : Vertex M.val) :
    area M.val (cell M w) ≤ 2 * ENNReal.ofReal D * (4 * (n : ℝ≥0∞))⁻¹ := by
  obtain ⟨d, rfl⟩ := w.exists_rep
  have hs : cell M ((vertexGraph M.val).connectedComponentMk d) ⊆
      ⋃ t ∈ Finset.univ.filter fun t : ST1.Flag n =>
        flagVertex M.val t = (vertexGraph M.val).connectedComponentMk d, range (flagInclusion M.val t) :=
    fun x hx => mem_iUnion₂.mpr ⟨S22.containingFlag M x,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, containingFlag_mem M x⟩
  refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [P266.area_flag, Finset.sum_const, flag_count, nsmul_eq_mul]
  gcongr
  push_cast
  gcongr
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hD d)

theorem cells_sum (M : PlanarMap n) : ∑ w, area M.val (cell M w) = 1 := by
  have := (P266.FiniteMeasureFacts_holds.1 n M).1
  rw [← measure_biUnion_finset (fun a _ b _ hab => disjoint_left.mpr fun x hx hy => hab (hx.symm.trans hy))
    fun w _ => cell_measurable M w]
  rw [show (⋃ w ∈ Finset.univ, cell M w) = univ from
    eq_univ_of_forall fun x => mem_iUnion₂.mpr ⟨_, Finset.mem_univ _, rfl⟩, measure_univ]

theorem pair_measurableSet (M : PlanarMap n) (w : Vertex M.val) :
    MeasurableSet {p : Fin 3 → FlagSphere M.val | p 0 ∈ cell M w ∧ p 1 ∈ cell M w} := by
  have h (i : Fin 3) : Measurable fun p : Fin 3 → FlagSphere M.val => p i := measurable_pi_apply i
  exact ((h 0) (cell_measurable M w)).inter ((h 1) (cell_measurable M w))

theorem pair_area (M : PlanarMap n) (w : Vertex M.val) :
    markProduct M.val {p | p 0 ∈ cell M w ∧ p 1 ∈ cell M w} =
      area M.val (cell M w) * area M.val (cell M w) := by
  have := (P266.FiniteMeasureFacts_holds.1 n M).1
  have h : {p : Fin 3 → FlagSphere M.val | p 0 ∈ cell M w ∧ p 1 ∈ cell M w} =
      univ.pi ![cell M w, cell M w, univ] := by
    ext p; simp [Fin.forall_fin_succ]
  rw [h, markProduct, Measure.pi_pi, Fin.prod_univ_three]
  simp

theorem coincide_mark (M : PlanarMap n) {D : ℝ} (hD : ∀ a, (S19.incidenceDegree M.val a : ℝ) ≤ D) :
    markMeasure M.val {x | flagVertex M.val (S22.containingFlag M (x.val 0)) =
      flagVertex M.val (S22.containingFlag M (x.val 1))} ≤
      2 * ENNReal.ofReal D * (4 * (n : ℝ≥0∞))⁻¹ := by
  set ε := 2 * ENNReal.ofReal D * (4 * (n : ℝ≥0∞))⁻¹
  have hs : {x : MarkTriple M.val | flagVertex M.val (S22.containingFlag M (x.val 0)) =
      flagVertex M.val (S22.containingFlag M (x.val 1))} =
      Subtype.val ⁻¹' ⋃ w ∈ (Finset.univ : Finset (Vertex M.val)),
        {p : Fin 3 → FlagSphere M.val | p 0 ∈ cell M w ∧ p 1 ∈ cell M w} := by
    ext x
    simp only [mem_preimage, mem_iUnion, Finset.mem_univ, exists_true_left, mem_ofPred_eq, cell]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨w, h1, h2⟩ => h1.trans h2.symm⟩
  have hm : MeasurableSet (⋃ w ∈ (Finset.univ : Finset (Vertex M.val)),
      {p : Fin 3 → FlagSphere M.val | p 0 ∈ cell M w ∧ p 1 ∈ cell M w}) :=
    Finset.measurableSet_biUnion _ fun w _ => pair_measurableSet M w
  rw [hs, ← Measure.map_apply measurable_subtype_coe hm, P266.markMeasure_map]
  calc _ ≤ ∑ w, area M.val (cell M w) * area M.val (cell M w) := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun w _ => (pair_area M w).le)
    _ ≤ ∑ w, ε * area M.val (cell M w) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_left (cell_area M hD w) _
    _ = ε := by rw [← Finset.mul_sum, cells_sum, mul_one]

end CriticalFK.P418
