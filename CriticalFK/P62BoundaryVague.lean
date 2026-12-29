import CriticalFK.P62BoundaryBasic
import CriticalFK.S32Assembly
import QLE.XaTools

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open MoT.S03A2 Lib.N76_1VagueCertificate Lib.N76_1VagueLocal

-- The countable-family argument of QLE.Xa, specialized to the real line.
theorem exists_family {U : Set ℝ} (hU : IsOpen U) :
    ∃ F : Set (ℝ → ℝ), F.Countable ∧ (∀ f ∈ F, LocalTest U f) ∧
      ∀ (m : ℕ → Measure ℝ) (μ : Measure ℝ), LocFin U m → μ Uᶜ = 0 → (∀ K ⊆ U, IsCompact K → μ K < ⊤) →
        (∀ f ∈ F, Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ z, f z ∂μ))) → Vg U m μ := by
  obtain ⟨K, hK, hKU, -, -, -, hCover⟩ := exists_compact_cover hU
  choose D hDc hDt hDa using fun n => exists_dense_compact (U := U) (hK n)
  have hB (n : ℕ) := exists_continuousMap_one_of_isCompact_subset_isOpen (hK n) hU (hKU n)
  choose φ hφ1 hφc hφU hφr using hB
  refine ⟨⋃ n, (D n ∪ {⇑(φ n)}), countable_iUnion fun n => (hDc n).union (countable_singleton _), fun f hf => ?_,
    fun m μ hm h0 hfin hF => ⟨h0, fun B hB hBU => hfin B hBU hB, fun f hf hfc hfU => ?_⟩⟩
  · obtain ⟨n, hn | hn⟩ := mem_iUnion.1 hf
    · exact (hDt n f hn).1
    · rw [mem_singleton_iff.1 hn]; exact ⟨(φ n).continuous, hφc n, hφU n⟩
  -- `μ` is mixed into the sequence, so that the limit is identified at once
  let m' : ℕ → Measure ℝ := fun j => if Even j then m (j / 2) else μ
  have hhalf : Tendsto (fun j : ℕ => j / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun a ha => by omega⟩
  have hm' : LocFin U m' := fun B hB hBU => by
    filter_upwards [hhalf.eventually (hm B hB hBU)] with j hj
    show (if Even j then m (j / 2) else μ) B < ⊤
    split_ifs
    · exact hj
    · exact hfin B hBU hB
  have hF' : ∀ g ∈ ⋃ n, (D n ∪ {⇑(φ n)}), ∃ l, Tendsto (fun j => ∫ z, g z ∂m' j) atTop (𝓝 l) := fun g hg => by
    refine ⟨∫ z, g z ∂μ, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    filter_upwards [hhalf.eventually (Metric.tendsto_nhds.1 (hF g hg) ε hε)] with j hj
    show dist (∫ z, g z ∂(if Even j then m (j / 2) else μ)) _ < ε
    split_ifs
    · exact hj
    · rwa [dist_self]
  obtain ⟨n, hn⟩ := hCover (tsupport f) hfU hfc
  obtain ⟨l, hl⟩ := tendsto_of_approx (hK n) (hm' _ (hK n) (hKU n)) hf hfc hn (φ n).continuous (hφc n)
    (hm' _ (hφc n) (hφU n)) (fun z => (hφr n z).1) (fun z hz => by rw [hφ1 n hz]; exact le_rfl)
    (hF' _ (mem_iUnion.2 ⟨n, Or.inr rfl⟩))
    (fun η hη => by
      obtain ⟨g, hg, hfg⟩ := hDa n f ⟨hf, hfc, hfU⟩ hn η hη
      exact ⟨g, (hDt n g hg).1.1, (hDt n g hg).1.2.1, (hDt n g hg).2, hfg, hF' g (mem_iUnion.2 ⟨n, Or.inl hg⟩)⟩)
  have e0 : Tendsto (fun j : ℕ => 2 * j) atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
  have e1 : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
  have h2 : Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 l) := (hl.comp e0).congr fun j => by
    show ∫ z, f z ∂(if Even (2 * j) then m (2 * j / 2) else μ) = _
    rw [ite_eq_left (even_two_mul j), Nat.mul_div_cancel_left _ two_pos]
  have h3 : Tendsto (fun _ : ℕ => ∫ z, f z ∂μ) atTop (𝓝 l) := (hl.comp e1).congr fun j => by
    show ∫ z, f z ∂(if Even (2 * j + 1) then m ((2 * j + 1) / 2) else μ) = _
    rw [ite_eq_right (by simp)]
  rwa [tendsto_nhds_unique tendsto_const_nhds h3]


theorem measurable_integral {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure ℝ} (hM : Measurable M) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun ω => ∫ x, f x ∂M ω) := by
  let κ : Kernel Ω ℝ := ⟨M, hM⟩
  exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

/-- A Borel reader on the entire field space, with the zero fallback. -/
def reader {Ω : Type*} [MeasurableSpace Ω] (I : Set ℝ)
    (m : ℕ → Ω → Measure ℝ) (ω : Ω) : Measure ℝ :=
  if h : ∃ μ, Vg I (fun n => m n ω) μ then h.choose else 0

theorem reader_eq {Ω : Type*} [MeasurableSpace Ω] {I : Set ℝ}
    (hI : IsOpen I) {m : ℕ → Ω → Measure ℝ} {ω : Ω} {μ : Measure ℝ}
    (h : Vg I (fun n => m n ω) μ) : reader I m ω = μ := by
  unfold reader
  rw [dif_pos ⟨μ, h⟩]
  exact (Exists.choose_spec (show ∃ μ, Vg I (fun n => m n ω) μ from ⟨μ, h⟩)).unique hI h

theorem reader_measurable {Ω : Type*} [MeasurableSpace Ω] {I : Set ℝ}
    (hI : IsOpen I) {m : ℕ → Ω → Measure ℝ} (hm : ∀ n, Measurable (m n))
    (hl : ∀ ω, LocFin I (fun n => m n ω)) : Measurable (reader I m) := by
  convert Lib.N76_1VagueReader.measurable_measure_choice hI hm
    (fun f hf _ _ n => measurable_integral (hm n) hf.measurable) using 1
  funext ω
  by_cases h : ∃ μ, LocalVague I (fun n => m n ω) μ
  · rw [dite_eq_left h]
    exact reader_eq hI ((MoT.S03A2M.vg_iff (hl ω) _).2 h.choose_spec)
  · rw [dite_eq_right h]
    apply dif_neg
    rintro ⟨μ, hμ⟩
    exact h ⟨μ, (MoT.S03A2M.vg_iff (hl ω) _).1 hμ⟩

theorem measurableSet_exists_vague {Ω : Type*} [MeasurableSpace Ω] {I : Set ℝ}
    (hI : IsOpen I) {m : ℕ → Ω → Measure ℝ} (hm : ∀ n, Measurable (m n))
    (hl : ∀ ω, LocFin I (fun n => m n ω)) :
    MeasurableSet {ω | ∃ μ, Vg I (fun n => m n ω) μ} := by
  convert Lib.N76_1VagueCertificate.measurableSet_exists_localVague hI hm
    (fun f hf _ _ n => measurable_integral (hm n) hf.measurable) using 1
  ext ω
  exact exists_congr fun μ => MoT.S03A2M.vg_iff (hl ω) μ

end CriticalFK.P62.Boundary
