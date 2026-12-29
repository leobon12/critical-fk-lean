import CriticalFK.P1926Limit
import CriticalFK.P1926Red
import CriticalFK.P1755Free
import CriticalFK.H22Borel

/-! P1926. **`H22.OpenRare`**: charts which are not `Closed` or not `Tight`, or which do not use the red
root `[0]`, have small total mass. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1926
open I01 S08 P1160

/-- **Rare events of a finite map and its marks.** An event which does not happen from some size on, at every sample whose nodes
converge to good nodes with quiet marks at different places, has vanishing mass on the bounded marks of a chart. (The proof is
the one of `P1755.loose_rare`.) -/
theorem rare_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (c : FiniteChartCode) (bound : ℕ)
    (S : ℝ → Set (PalmSample × MosaicMarks)) (hS : ∀ P, MeasurableSet (S P))
    (hev : ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks), P1374.Base p ω →
      (∀ A, Good (val (p.limit ω) A)) → Quiet (p.limit ω) m → P1755.Apart m → ∀ᶠ j in atTop, (p.finite j ω, m) ∉ S (p.scale j))
    (P : ℕ → ℝ) (hP : ∀ j, 0 < P j) (hPl : Tendsto P atTop atTop) :
    Tendsto (fun j => ((pairLaw (P j)).prod mosaicMarkLaw) {z | boundedChartMarks c bound z.2 ∧ z ∈ S (P j)}) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨s, hs, Y, _, p, e0, pp, hf, mt, hae⟩ := P1755.free_base h1 h3 (P ∘ ns) (fun j => hP _) (hPl.comp hns)
  refine ⟨s, ?_⟩
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hB' : MeasurableSet {z : PalmSample × MosaicMarks | boundedChartMarks c bound z.2} :=
    measurableSet_setOfPred.2 ((P1115.bounded_measurable c bound).comp measurable_snd)
  set μ := (p.law.prod mosaicMarkLaw).restrict {z | boundedChartMarks c bound z.2} with hμ
  have hfinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.restrict_apply_univ]
    have : {z : Y × MosaicMarks | boundedChartMarks c bound z.2} = univ ×ˢ {m | boundedChartMarks c bound m} := by ext; simp
    rw [this, Measure.prod_prod, measure_univ, one_mul]
    exact P1302.boundedMarks_finite c bound
  have hφ : ∀ j, Measurable (Prod.map (p.finite j) id : Y × MosaicMarks → PalmSample × MosaicMarks) :=
    fun j => (hf j).1.prodMap measurable_id
  set B : ℕ → Set (Y × MosaicMarks) := fun j => Prod.map (p.finite j) id ⁻¹' S (p.scale j) with hBd
  have hSm : ∀ j, MeasurableSet (B j) := fun j => hφ j (hS _)
  have hae' : ∀ᵐ z ∂μ, ∃ _ : ℕ, ∀ᶠ j in atTop, z ∉ B j := by
    refine ae_restrict_of_ae ?_
    filter_upwards [quiet_ae mt (hae.mono fun ω h => h.2), Measure.quasiMeasurePreserving_fst.ae hae,
      Measure.quasiMeasurePreserving_snd.ae P1341.marks_apart] with z z1 z2 z3
    exact ⟨0, hev Y p z.1 z.2 z2.1 z2.2 z1 z3⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨-, hK⟩ := P1302.uniform_of_ae μ (fun _ => B) (fun _ => hSm) (fun _ _ => subset_rfl) hae' hε
  filter_upwards [hK] with j hj
  refine le_trans (le_of_eq ?_) hj
  have e1 : P (ns (s j)) = p.scale j := by rw [e0]; rfl
  have e2 : (pairLaw (p.scale j)).prod mosaicMarkLaw = (p.law.prod mosaicMarkLaw).map (Prod.map (p.finite j) id) := by
    rw [← (hf j).2]
    conv_lhs => rw [← Measure.map_id (μ := mosaicMarkLaw)]
    exact Measure.map_prod_map _ _ (hf j).1 measurable_id
  have hset : {z : PalmSample × MosaicMarks | boundedChartMarks c bound z.2 ∧ z ∈ S (p.scale j)} =
      {z | boundedChartMarks c bound z.2} ∩ S (p.scale j) := rfl
  rw [e1, e2, hset, Measure.map_apply (hφ j) (hB'.inter (hS _)), hμ, Measure.restrict_apply (hSm j), inter_comm]
  rfl

/-- Realized charts which are not `Closed` or not `Tight`. -/
def Open (c : FiniteChartCode) (P : ℝ) : Set (PalmSample × MosaicMarks) :=
  {z | c.Realized z.1 P z.2 ∧ ¬ (P1751.Closed c P z.2 z.1 ∧ H22.Tight (P1751.piecesOf c P z.2 z.1))}

theorem open_measurable (c : FiniteChartCode) (P : ℝ) : MeasurableSet (Open c P) :=
  measurableSet_setOfPred.2 ((P1115.realized_measurable c P).and ((H22.closed_measurable c P).and (H22.tight_measurable c P)).not)

/-- Open charts are rare, for every chart, separable or not, balanced or not. -/
theorem open_rare (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (c : FiniteChartCode) (bound : ℕ) (P : ℕ → ℝ)
    (hP : ∀ j, 0 < P j) (hPl : Tendsto P atTop atTop) :
    Tendsto (fun j => ((pairLaw (P j)).prod mosaicMarkLaw) {z | boundedChartMarks c bound z.2 ∧ z ∈ Open c (P j)}) atTop (𝓝 0) := by
  refine rare_of h1 h3 c bound (Open c) (open_measurable c) (fun Ω _ p ω m g hG hQ _ => ?_) P hP hPl
  filter_upwards [closed_ev g hG hQ c, tight_ev g hG hQ c] with j q1 q2 q3
  exact q3.2 ⟨q1 q3.1, q2 q3.1⟩

/-- Realized charts of a code which does not use the red root. -/
def Redless (c : FiniteChartCode) (P : ℝ) : Set (PalmSample × MosaicMarks) := {z | c.Realized z.1 P z.2 ∧ [0] ∉ P1302.callers c}

/-- Charts which leave out the red disk are rare. -/
theorem redless_rare (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (c : FiniteChartCode) (bound : ℕ) (P : ℕ → ℝ)
    (hP : ∀ j, 0 < P j) (hPl : Tendsto P atTop atTop) :
    Tendsto (fun j => ((pairLaw (P j)).prod mosaicMarkLaw) {z | boundedChartMarks c bound z.2 ∧ z ∈ Redless c (P j)}) atTop (𝓝 0) := by
  refine rare_of h1 h3 c bound (Redless c) (fun P => measurableSet_setOfPred.2 ((P1115.realized_measurable c P).and measurable_const))
    (fun Ω _ p ω m g hG _ _ => ?_) P hP hPl
  filter_upwards [red_ev (m := m) g hG c] with j q1 q2
  exact q2.2 (q1 q2.1)

/-- **`H22.OpenRare`.** -/
theorem OpenRare_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.H22.OpenRare := by
  intro c _ bound P hP1 hPl
  have hP : ∀ j, 0 < P j := fun j => zero_lt_one.trans (hP1 j)
  have h := (open_rare h1 h3 c bound P hP hPl).add (redless_rare h1 h3 c bound P hP hPl)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun j =>
    (measure_mono ?_).trans (measure_union_le _ _)
  rintro z ⟨⟨q1, q2⟩, -, q3⟩
  by_cases h0 : [0] ∈ P1302.callers c
  · exact .inl ⟨q1, q2, fun h => q3 ⟨h.1, h.2, h0⟩⟩
  · exact .inr ⟨q1, q2, h0⟩

end CriticalFK.P1926
#print axioms CriticalFK.P1926.OpenRare_of
