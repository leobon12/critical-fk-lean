import CriticalFK.P201Core
import IGBlueprint.Lib.N37_4FinLawInhA

/-! P465: **what a layer knows is known to the two-valued layer.** Let `A` be a revealed layer of the constant field `c` with labels `c`, `c ± 2λ`.
Filling its cells of label `c` gives the two-valued set `L` with heights `c ± 2λ`, and the conditional law of the field given the whole record
depends on `L` only. So every event of `A` is, up to a null set, an event of `L`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical
namespace CriticalFK.P465
open P201

/-- An event of the field is decided by the conditional law given a record which sees the event. -/
theorem kernel_event {F R : Type} [MeasurableSpace F] [MeasurableSpace R] {P : Measure F} [IsProbabilityMeasure P]
    {r : F → R} (hr : Measurable r) {K : Kernel R F} [IsMarkovKernel K]
    (hj : P.map (fun h => (r h, h)) = (P.map r) ⊗ₘ K) {C : Set R} (hC : MeasurableSet C) :
    ∀ᵐ h ∂P, (r h ∈ C → K (r h) (r ⁻¹' C) = 1) ∧ (r h ∉ C → K (r h) (r ⁻¹' C) = 0) := by
  have hPr : IsProbabilityMeasure (P.map r) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  have mj : Measurable fun h => (r h, h) := hr.prodMk measurable_id
  have mQ : MeasurableSet {q : R × F | q.1 ∈ C ↔ r q.2 ∈ C} := by
    have a1 : MeasurableSet {q : R × F | q.1 ∈ C} := measurable_fst hC
    have a2 : MeasurableSet {q : R × F | r q.2 ∈ C} := (hr.comp measurable_snd) hC
    exact a1.iff a2
  have h1 : ∀ᵐ q ∂(P.map r) ⊗ₘ K, q.1 ∈ C ↔ r q.2 ∈ C := by
    rw [← hj, ae_map_iff mj.aemeasurable mQ]; exact ae_of_all _ fun h => Iff.rfl
  rw [Measure.ae_compProd_iff mQ] at h1
  filter_upwards [ae_of_ae_map hr.aemeasurable h1] with h h2
  constructor
  · intro hx
    rw [prob_compl_eq_zero_iff (hr hC) |>.symm]
    have h2' : K (r h) {T | ¬ (r h ∈ C ↔ r T ∈ C)} = 0 := ae_iff.1 h2
    exact measure_mono_null (fun T hT (h3 : r h ∈ C ↔ r T ∈ C) => hT (h3.1 hx)) h2'
  · intro hx
    have h2' : K (r h) {T | ¬ (r h ∈ C ↔ r T ∈ C)} = 0 := ae_iff.1 h2
    exact measure_mono_null (fun T hT (h3 : r h ∈ C ↔ r T ∈ C) => hx (h3.2 hT)) h2'

/-- Layers with the same trace and the same labels of cells have the same mean. -/
theorem mean_congr {U : Window} {A B : Layer} (h : A.trace = B.trace) (hl : ∀ n, idx (off U B) n → A.label n = B.label n) :
    off U A = off U B ∧ ∀ z, layerMean U A z = layerMean U B z := by
  have e : off U A = off U B := by ext z; show z ∈ off U A ↔ z ∈ off U B; rw [mem_off, mem_off, h]
  refine ⟨e, fun z => ?_⟩
  rw [layerMean_eq, layerMean_eq, e]
  split_ifs with hz
  · exact hl _ (ix_spec hz).1
  · rfl

variable {U : Window} {P : Measure (Fld U)} [IsProbabilityMeasure P] {S Sel : Set ℝ} {B α β : ℝ}
  {H : (V : Window) → ℝ → Fld V → Layer} {A L : Fld U → Layer}

/-- General form: `L` is any version of the filled layer. -/
theorem past_of_fill (hU : Bornology.IsBounded (points U)) (hB : 0 ≤ B) (hS : ∀ s ∈ S, |s| ≤ B) (hSm : MeasurableSet S)
    (hSel : MeasurableSet Sel) (hH : Filler U H α β) (hA : IsRev U P S A)
    (hS' : ∀ s ∈ S, s ∈ Sel → |s - α| ≤ B ∧ |s + β| ≤ B) {S1 : Set ℝ} (hS1 : ∀ s ∈ S1, |s| ≤ B) (hL : IsRev U P S1 L)
    (hAL : ∀ᵐ h ∂P, (fillA U Sel H A h).trace = (L h).trace ∧
      ∀ n, idx (off U (L h)) n → (fillA U Sel H A h).label n = (L h).label n)
    {C : Set Layer} (hC : MeasurableSet C) : ∃ C', MeasurableSet C' ∧ ∀ᵐ h ∂P, A h ∈ C ↔ L h ∈ C' := by
  have mr := meas_recA hSel hH hA.meas
  have hG : ∀ᵐ h ∂P, GR U Sel (recA U Sel H A h) := by
    filter_upwards [hA.reg, ae_cellGood hU hB hS hSm hSel hH hA] with h h1 h2
    exact ⟨h1, fun n hn hs => (h2 n ⟨hn, hs⟩).1⟩
  obtain ⟨K1, k1, j1, c1⟩ := exists_kernel hU measurable_id mr (presc_stage hU hSel hB)
    (ident_lim hU hSel hB measurable_id mr (ident_stage hU hB hS hSm hSel hH hA hS'))
  obtain ⟨K2, k2, j2, c2⟩ := exists_kernel hU measurable_id hL.meas (presc_layer hU hB) (hL.idt hB hS1)
  have hE : MeasurableSet {x : Rec | x.1 ∈ C} := measurable_fst hC
  have hE' : MeasurableSet (A ⁻¹' C) := hA.meas hC
  refine ⟨{ℓ | K2 ℓ (A ⁻¹' C) = 1}, (K2.measurable_coe hE') (measurableSet_singleton 1), ?_⟩
  filter_upwards [kernel_event mr j1 hE, ae_of_ae_map mr.aemeasurable c1, ae_of_ae_map hL.meas.aemeasurable c2, hG, hAL]
    with h h1 h2 h3 h4 h5
  have e : K1 (recA U Sel H A h) = K2 (L h) := by
    refine Lib.N37_4Fin.law_ext fun φ => ?_
    rw [h2 φ, h3 φ]
    obtain ⟨e1, e2⟩ := mean_congr h5.1 h5.2
    have e3 : off U (fillA U Sel H A h) = SW U Sel (fun _ => True) (recA U Sel H A h) := off_fill h4
    have e4 : ∀ z, SM U Sel B (fun _ => True) (recA U Sel H A h) z = clip B (layerMean U (L h) z) := fun z => by
      rw [← fill_mean h4 hB z, ← e2 z]; rfl
    rw [← e3, e1]
    simp only [e4]
  constructor
  · intro hx
    show K2 (L h) _ = 1
    rw [← e]; exact h1.1 hx
  · intro hx
    by_contra hn
    have h6 : K2 (L h) (A ⁻¹' C) = 1 := hx
    rw [← e, show K1 (recA U Sel H A h) (A ⁻¹' C) = 0 from h1.2 hn] at h6
    exact zero_ne_one h6

/-- **The past is known to the two-valued layer.** -/
theorem past_layer (h1 : TV) (hU : IsJordanWindow U) {c : ℝ} {A : Fld U → Layer}
    (hA : IsRev U (gffLaw U fun _ => c) {c, c - 2 * heightGap, c + 2 * heightGap} A) {C : Set Layer} (hC : MeasurableSet C) :
    ∃ C', MeasurableSet C' ∧ ∀ᵐ h ∂gffLaw U (fun _ => c),
      A h ∈ C ↔ twoValued U c (2 * heightGap) (2 * heightGap) h ∈ C' := by
  have hg := gap_pos
  have := gff_prob hU.2 c
  have hf := fill_fin h1 hU (Sel := {c}) (α := 2 * heightGap) (β := 2 * heightGap) (by linarith) (by linarith)
    (by linarith) (Set.toFinite _) (measurableSet_singleton c) hA
  have hS : newS {c, c - 2 * heightGap, c + 2 * heightGap} {c} (2 * heightGap) (2 * heightGap) ⊆
      {c - 2 * heightGap, c + 2 * heightGap} := by
    rintro s (⟨h2, h3⟩ | ⟨u, -, h3, h4⟩)
    · exact h2.resolve_left h3
    · rw [mem_singleton_iff.1 h3] at h4; exact h4
  have h2 := (h1.2 U (jordan_dir hU) c (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith))
  have h3 := h2.2 _ (rev_tv this hU.2 (hf.mono hS))
  have h4 := ae_of_ae_map (measurable_id.prodMk hf.meas).aemeasurable h3
  have hL := tv_rev hU.2 h2.1
  have hbd : ∀ s : ℝ, (s = c ∨ s = c - 2 * heightGap ∨ s = c + 2 * heightGap) → |s| ≤ |c| + 2 * heightGap := by
    have a1 := abs_nonneg c
    have a2 := le_abs_self c
    have a3 := neg_abs_le c
    rintro s (rfl | rfl | rfl) <;> rw [abs_le] <;> constructor <;> linarith
  refine past_of_fill (B := |c| + 2 * heightGap) (S := {c, c - 2 * heightGap, c + 2 * heightGap})
    (S1 := {c - 2 * heightGap, c + 2 * heightGap}) (Sel := {c}) (α := 2 * heightGap) (β := 2 * heightGap)
    (H := HH (2 * heightGap) (2 * heightGap)) hU.2 (by positivity) (fun s hs => hbd s hs)
    (Set.toFinite _).measurableSet (measurableSet_singleton c) (filler h1 U (by linarith) (by linarith) (by linarith)) hA
    (fun s _ hs => ?_) (fun s hs => hbd s (Or.inr hs)) hL ?_ hC
  · rw [mem_singleton_iff.1 hs]; exact ⟨hbd _ (by simp), hbd _ (by simp)⟩
  · filter_upwards [h4] with h h5
    refine ⟨h5.1, fun n hn => h5.2 n ((cellIndex_iff _ _ _).2 ?_)⟩
    have e : off U (fillA U {c} (HH (2 * heightGap) (2 * heightGap)) A h) =
        off U (twoValued U c (2 * heightGap) (2 * heightGap) h) := by
      ext z
      show z ∈ off U _ ↔ z ∈ off U _
      rw [mem_off, mem_off, h5.1]; rfl
    show idx (off U (fillA U {c} (HH (2 * heightGap) (2 * heightGap)) A h)) n
    rw [e]; exact hn

end CriticalFK.P465
