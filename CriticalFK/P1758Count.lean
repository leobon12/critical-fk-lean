import CriticalFK.P1758Lists
import CriticalFK.P189Length
import CriticalFK.P192Intrinsic
import CriticalFK.P193Laws
import CriticalFK.P705Companion

/-! P1758: single loops, a Borel version of the length, the central loop is a loop of the sphere, and the chance of one loop. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1602
open S10 (WallSample ValidSystem unmarked)
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

/-- Every loop is listed once. -/
def Single (Γ : LoopCollection) : Prop := ∀ L, Γ.multiplicity L ≤ 1

theorem single_ae (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) : ∀ᵐ T ∂sphereLoops, Single T.2 := by
  have hf := P513.FieldCompanionExtension_of hC h6
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have h1 := P705.companion_ae hf h6 (p := fun w => ValidSystem false w.2) ((h6 false).1.2.2.1.mono fun _ h => h.1)
  refine (show ∀ᵐ T ∂sphereLoops, _ from h1).mono fun T hT L => ?_
  obtain ⟨w, h2, h3⟩ := hT.exists
  have h4 := P203.valid_enumerates_unmarked h3 L
  rw [← h2] at h4
  have h5 : ({n | ∃ W, w.2 n = some W ∧ W.loop = L.val} : Set ℕ).encard ≤ 1 := by
    refine encard_le_one_iff.2 ?_
    rintro n k ⟨W, hW, e⟩ ⟨V, hV, e'⟩
    exact h3.2.1 n k W V hW hV (e.trans e'.symm)
  rw [← h4] at h5
  exact_mod_cast h5

theorem single_eq {Γ : LoopCollection} (h : Single Γ) {i k : Occurrence Γ} (e : occurrenceLoop i = occurrenceLoop k) : i = k := by
  obtain ⟨⟨L, n⟩, hn⟩ := i
  obtain ⟨⟨L', n'⟩, hn'⟩ := k
  have e1 : L = L' := Subtype.ext e
  subst e1
  have h1 := h L
  have e2 : n = n' := by simp only at hn hn'; omega
  subst e2; rfl

theorem counting_int {Γ : LoopCollection} {ψ : Loop → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ l, ψ l ∂S08.loopCounting Γ = ∑' i : Occurrence Γ, ψ (occurrenceLoop i) := by
  rw [S08.loopCounting, lintegral_sum_measure]
  exact tsum_congr fun i => lintegral_dirac' _ hψ

/-- The sum over the loops of a function which lives on one loop. -/
theorem counting_one {Γ : LoopCollection} (h : Single Γ) (i : Occurrence Γ) {ψ : Loop → ℝ≥0∞} (hψ : Measurable ψ)
    (h0 : ∀ l, l ≠ occurrenceLoop i → ψ l = 0) : ∫⁻ l, ψ l ∂S08.loopCounting Γ = ψ (occurrenceLoop i) := by
  rw [counting_int hψ]
  exact tsum_eq_single i fun k hk => h0 _ fun e => hk (single_eq h e)

theorem sampling_fst : S09.sphereSamplingLaw.map Prod.fst = sphereLoops := P193.sphereSamplingLaw_fst

/-- There is a Borel version, and loops have positive length. -/
theorem exists_length (hL : S09.IntrinsicLengthCorrect) :
    ∃ ℓ, IsLength ℓ ∧ ∀ᵐ T ∂sphereLoops, ∀ i : Occurrence T.2, 0 < ℓ (T.1,occurrenceLoop i) := by
  obtain ⟨⟨ℓ, hℓ, h1, -⟩, -, -, h2⟩ := hL
  have hs : StandardBorelSpace (Fin 3 → ST1.Sphere) := inferInstance
  have : IsProbabilityMeasure (S09.sphereSamplingLaw.map Prod.fst) := by rw [sampling_fst]; infer_instance
  have hp : IsProbabilityMeasure S09.sphereSamplingLaw :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 this
  have h3 := P1602.ae_fst_of (ρ := S09.sphereSamplingLaw)
    (p := fun T => ∀ i : Occurrence T.2, S09.intrinsicLength T.1 (occurrenceLoop i) = ℓ (T.1,occurrenceLoop i)) h1
  have h4 := P1602.ae_fst_of (ρ := S09.sphereSamplingLaw)
    (p := fun T => ∀ i : Occurrence T.2, 0 < S09.intrinsicLength T.1 (occurrenceLoop i)) h2
  rw [sampling_fst] at h3 h4
  refine ⟨ℓ, ⟨hℓ, h3.mono fun T hT i => (hT i).symm⟩, ?_⟩
  filter_upwards [h3, h4] with T h5 h6 i
  rw [← h5 i]; exact h6 i

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- Loops counted by the sphere. -/
def Counted : Set (Place × Loop) := {q | S08.loopCounting q.1.1.2 {q.2} ≠ 0}

theorem counted_measurable : MeasurableSet Counted := by
  have := ST3.loop_polish
  let κ : Kernel (Place × Loop) Loop := P170.countingKernel.comap (fun q => q.1.1.2) (by fun_prop)
  have hT : MeasurableSet {p : (Place × Loop) × Loop | p.2 = p.1.2} := measurableSet_eq_fun measurable_snd measurable_fst.snd
  have h1 : Measurable fun q => κ q (Prod.mk q ⁻¹' {p : (Place × Loop) × Loop | p.2 = p.1.2}) := Kernel.measurable_kernel_prodMk_left hT
  exact (h1 (measurableSet_singleton 0)).compl

theorem counted_iff {q : Place × Loop} : q ∈ Counted ↔ ∃ i : Occurrence q.1.1.2, occurrenceLoop i = q.2 := by
  have := ST3.loop_polish
  have e : S08.loopCounting q.1.1.2 {q.2} = ∑' i : Occurrence q.1.1.2, if occurrenceLoop i = q.2 then 1 else 0 := by
    rw [← lintegral_indicator_one (measurableSet_singleton _), counting_int (measurable_one.indicator (measurableSet_singleton _))]
    exact tsum_congr fun i => by simp [indicator]
  change ¬ _ = 0 ↔ _
  rw [e, ENNReal.tsum_eq_zero]
  simp

/-- The central loop is one of the loops, in the chart of the marks. -/
theorem centre_counted (hx : IsSurface .free x) : ∀ᵐ q ∂x.primary.law.map (centred x), q ∈ Counted := by
  refine (ae_map_iff (centred_measurable hx).aemeasurable counted_measurable).2 ?_
  refine (P705.free_ae hx (P192.marked_is_loop.mono fun z hz _ => hz)).mono fun ω ⟨i, hi⟩ => ?_
  refine counted_iff.2 ?_
  obtain ⟨e, he⟩ := ST3.mapCollection_spec (gaugeMap .marks (x.sphere ω).1) (x.sphere ω).1.1.2
  have h2 : (gaugeTarget .marks (x.sphere ω).1).2 = ST3.mapCollection (gaugeMap .marks (x.sphere ω).1) (x.sphere ω).1.1.2 := by
    simp [gaugeTarget, gaugeMap]
  change ∃ i : Occurrence (gaugeTarget .marks (x.sphere ω).1).2, occurrenceLoop i = gaugeLoop .marks (x.sphere ω)
  rw [h2]
  exact ⟨e i, by rw [he, hi]; rfl⟩

end CriticalFK.P1758
