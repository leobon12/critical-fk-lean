import CriticalFK.P463Null
import MoT.S33P5AB
import CriticalFK.P511PlanDefs

/-! P1262: every finite law on the vector J1 space is tight (coding by dyadic
values, universal measurability of the cadlag test), and a Le Cam argument
which gives one compact set for a sequence of finite families of laws. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1262
open S08

abbrev Euc := EuclideanSpace ℝ (Fin 2)
abbrev Code := ℕ × ℕ → Euc

def code (x : VectorPath) : Code := fun p => x (((p.2 : ℕ) : ℝ≥0) / 2 ^ p.1)
def decode (y : Code) (t : ℝ≥0) : Euc := limUnder atTop fun m : ℕ => y (m, ⌈t * 2 ^ m⌉₊)

lemma measurable_code : Measurable code :=
  measurable_pi_iff.2 fun _ => GMCTilings.CadlagPath.measurable_eval _

lemma measurable_decode : Measurable fun p : Code × ℝ≥0 => decode p.1 p.2 := by
  refine (StronglyMeasurable.limUnder fun m : ℕ => Measurable.stronglyMeasurable ?_).measurable
  have h : Measurable fun p : ℕ × Code => p.2 (m, p.1) :=
    measurable_from_prod_countable_right fun k => measurable_pi_apply (m, k)
  have hc : Measurable fun q : Code × ℝ≥0 => ⌈q.2 * 2 ^ m⌉₊ :=
    (measurable_snd.mul_const _).nat_ceil
  exact h.comp (hc.prodMk measurable_fst)

lemma decode_code (x : VectorPath) : decode (code x) = x := by
  funext t
  have h4 : Tendsto x (𝓝[≥] t) (𝓝 (x t)) :=
    continuousWithinAt_Ioi_iff_Ici.1 (x.cadlag.isRightContinuous t)
  exact (h4.comp (MoT.S33P5A.tendsto_up t)).limUnder_eq

/-- A finite law on J1 paths is the image of a law on a Polish space. -/
theorem exists_reader (μ : Measure VectorPath) [IsFiniteMeasure μ] :
    ∃ G : Code → VectorPath, Measurable G ∧ (μ.map code).map G = μ := by
  have hA : NullMeasurableSet {y : Code | IsCadlag (decode y)} (μ.map code) :=
    P463.null_cadlag _ measurable_decode
  obtain ⟨S, hS, mS, hSA⟩ := hA.exists_measurable_subset_ae_eq
  let G : Code → VectorPath := fun y =>
    if h : y ∈ S then ⟨decode y, hS h⟩ else GMCTilings.stepPath 1 (fun _ => 0)
  have hG : Measurable G := by
    apply GMCTilings.CadlagPath.measurable_of_forall_eval
    intro t
    have he : (fun y => G y t) = fun y => if y ∈ S then decode y t
        else (GMCTilings.stepPath 1 (fun _ => 0) : VectorPath) t := by
      funext y
      by_cases h : y ∈ S
      · simp only [G, dite_eq_left h, ite_eq_left h]
      · simp only [G, dite_eq_right h, ite_eq_right h]
    rw [he]
    exact Measurable.ite mS (measurable_decode.comp (measurable_id.prodMk measurable_const))
      measurable_const
  refine ⟨G, hG, ?_⟩
  rw [Measure.map_map hG measurable_code]
  have h : ∀ᵐ x ∂μ, (G ∘ code) x = id x := by
    filter_upwards [ae_of_ae_map measurable_code.aemeasurable hSA.mem_iff] with x hx
    have hxS : code x ∈ S := hx.2 (by
      rw [decode_code]; exact x.cadlag)
    simp only [Function.comp_apply, G, dite_eq_left hxS, id]
    exact GMCTilings.CadlagPath.ext (decode_code x)
  rw [Measure.map_congr h, Measure.map_id]

/-- The image of a finite law on a Polish space under a Borel map is tight. -/
theorem compact_of_reader {α β : Type*} [t : TopologicalSpace α] [PolishSpace α]
    [mα : MeasurableSpace α] [BorelSpace α] [TopologicalSpace β] [T2Space β] [MeasurableSpace β]
    [BorelSpace β] [SecondCountableTopology β] (ν : Measure α) [IsFiniteMeasure ν]
    {G : α → β} (hG : Measurable G) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set β, IsCompact K ∧ ν.map G Kᶜ ≤ ε := by
  have hb0 : mα = borel α := BorelSpace.measurable_eq
  have hP0 : @PolishSpace α t := inferInstance
  obtain ⟨t', hle, hc, hP⟩ := hG.exists_continuous
  have hb : mα = @borel α t' := by
    rw [hb0]
    exact (borel_eq_borel_of_le hP hP0 hle).symm
  have hB : @BorelSpace α t' mα := @BorelSpace.mk _ t' mα hb
  have ht : @IsTightMeasureSet α mα t' {ν} := by
    clear hle hb
    exact @isTightMeasureSet_singleton α mα t' inferInstance inferInstance hB ν inferInstance
  obtain ⟨C, hC, hCε⟩ := (@isTightMeasureSet_iff_exists_isCompact_measure_compl_le
    α mα {ν} t').1 ht ε hε
  have hK : IsCompact (G '' C) := @IsCompact.image _ _ t' _ _ _ hC hc
  refine ⟨G '' C, hK, ?_⟩
  rw [Measure.map_apply hG hK.measurableSet.compl]
  have hsub : G ⁻¹' (G '' C)ᶜ ⊆ Cᶜ := by
    intro y hy hyC
    exact hy (mem_image_of_mem G hyC)
  exact (measure_mono hsub).trans (hCε _ rfl)

theorem exists_compact (μ : Measure VectorPath) [IsFiniteMeasure μ] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set VectorPath, IsCompact K ∧ μ Kᶜ ≤ ε := by
  obtain ⟨G, hG, he⟩ := exists_reader μ
  rw [← he]
  exact compact_of_reader _ hG hε

end CriticalFK.P1262
