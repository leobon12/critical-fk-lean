import CriticalFK.P1156Plan
import CriticalFK.P1235Dense
import CriticalFK.P1235Det

/-! P1235: on the event that a stable window lies in a cell, the record of the cell is
an event of the field off the window. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open QuantumZipper.LateralGerm (aeClosure)
open IGBlueprint.Lib.N37_4Fin (lapT)
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1235
open S10 P801 P1072 P1155
open P201 (gv)

variable {Ω : Type} {U : Window}

/-- The centred field on the sample space. -/
def fieldX (c : ℝ) (h : Ω → Fld U) (φ : Test U) (ω : Ω) : ℝ := cen c φ (h ω)

theorem ext_le_record (c : ℝ) (h : Ω → Fld U) (F : Window) :
    ext (fieldX c h) (F : Set ℂ) ≤ exteriorRecord U F h := by
  refine iSup_le fun a => ?_
  rw [← measurable_iff_comap_le]
  exact (ext_test h (φ := a) (Set.disjoint_left.2 fun z hz hzF => a.2 hz hzF)).sub_const _

theorem record_le_ext (c : ℝ) (h : Ω → Fld U) (F : Window) :
    exteriorRecord U F h ≤ ext (fieldX c h) (F : Set ℂ) := by
  refine iSup_le fun φ => ?_
  by_cases hφ : Disjoint (tsupport φ) (points F)
  · rw [ite_eq_left hφ, ← measurable_iff_comap_le]
    have h1 : Measurable[ext (fieldX c h) (F : Set ℂ)] (fieldX c h φ) :=
      (comap_measurable (fieldX c h φ)).mono
        (le_iSup (fun a : inS U (F : Set ℂ)ᶜ => MeasurableSpace.comap (fieldX c h a) inferInstance)
          ⟨φ, fun z hz hzF => Set.disjoint_left.1 hφ hz hzF⟩) le_rfl
    have h2 := h1.add_const (c * ∫ z, φ z)
    have e : (fun ω => fieldX c h φ ω + c * ∫ z, φ z) = fun ω => h ω φ := by
      funext ω; unfold fieldX cen; ring
    rwa [e] at h2
  · rw [ite_eq_right hφ]; exact bot_le

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem fieldX_free (hU : Bornology.IsBounded (points U)) {c : ℝ} {h : Ω → Fld U} (hh : Measurable h)
    (hl : P.map h = gffLaw U fun _ => c) : Free P U (fieldX c h) := by
  have h0 := cen_free hU c
  refine ⟨fun φ => (h0.meas φ).comp hh, fun φ ψ ω => h0.add φ ψ (h ω), fun t φ ω => h0.smul t φ (h ω),
    fun φ => ?_⟩
  rw [← h0.char φ, ← hl]
  exact (integral_map (f := fun k => cis (cen c φ k)) hh.aemeasurable
    (cis_meas.comp (h0.meas φ)).aestronglyMeasurable).symm

/-- An exterior event of a window is blind to the window. -/
theorem blind_of_ext [IsProbabilityMeasure P] {X : Test U → Ω → ℝ} (hX : Free P U X)
    (hU : Bornology.IsBounded (points U)) {F : Window} (hF : F ≤ U) {B : Set Ω}
    (hB : MeasurableSet[ext X (F : Set ℂ)] B) : Blind P X (F : Set ℂ) B := by
  intro u a hu ha
  have hle := hX.ext_le (F : Set ℂ)
  have hBm : MeasurableSet B := hle _ hB
  set e := charGaussian 0 (ener u) with he
  have iu := (Free.zero_int (P := P) (C := univ) (hX.meas (lapT U u)) e).resolve_right
    (not_not.2 MeasurableSet.univ)
  have mY : StronglyMeasurable[ext X (F : Set ℂ)] (B.indicator fun ω => cis (X a ω)) :=
    ((cis_meas.comp (hX.ext_meas ha)).stronglyMeasurable).indicator hB
  have t := pull hle iu (fun B hB => hX.blind_ext MeasurableSet.univ (hX.blind_univ hU hF) hu hB) mY
    fun ω => (norm_indicator_le_norm_self _ _).trans (cis_norm _).le
  have i1 := (cis_int (P := P) (hX.meas (a + lapT U u))).integrableOn (s := B)
  have i2 := ((cis_int (P := P) (hX.meas a)).const_mul e).integrableOn (s := B)
  rw [← sub_eq_zero, ← integral_const_mul, ← integral_sub i1 i2, ← integral_indicator hBm, ← t]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ B
  · simp only [indicator_of_mem hω, indicator_univ, one_mul, hX.cis_add_test]; ring
  · simp [indicator_of_notMem hω]

/-- **Locality of the cell record**, without the kernel of the cell. -/
theorem cellLocality (hF : S43.U6_1a) : P1156.CellLocality := by
  intro Ω _ P _ U hU c h T hT s D hs hcl A hA hAD
  have hDU : D ≤ U := subset_closure.trans hcl
  have hX := fieldX_free hU.2 hT.1 (field_law hF hT)
  -- the event is recorded off every finite union of discs in the window
  have key : ∀ σ : Finset ℕ, P201.fu σ ≤ D → ∃ B,
      MeasurableSet[ext (fieldX c h) (P201.fu σ : Set ℂ)] B ∧ A =ᵐ[P] B := by
    intro σ hσ
    obtain ⟨N, hN⟩ := fu_good σ
    obtain ⟨hC, hr⟩ := cell_rec hF hT hU (hσ.trans hDU) N hN s
    obtain ⟨B, hB, hAB⟩ := loc_sub (hr _ hA) fun ω hω => ⟨(hAD ω hω).1, hσ.trans (hAD ω hω).2⟩
    exact ⟨B, record_le_ext c h _ _ hB, hAB⟩
  obtain ⟨σ₀, -, hσ₀⟩ := P201.compact_fu isCompact_empty (empty_subset (D : Set ℂ))
  obtain ⟨C, hC, hAC⟩ := key σ₀ hσ₀
  have hC0 : MeasurableSet[ext (fieldX c h) ∅] C := hX.ext_mono (empty_subset _) _ hC
  have hbl : Blind P (fieldX c h) (D : Set ℂ) C := by
    intro u a hu ha
    obtain ⟨σ, h1, h2⟩ := P201.compact_fu u.hasCompactSupport.isCompact hu
    obtain ⟨B, hB, hAB⟩ := key σ h2
    have hCB : C =ᵐ[P] B := hAC.symm.trans hAB
    rw [setIntegral_congr_set hCB, setIntegral_congr_set hCB]
    exact blind_of_ext hX hU.2 (h2.trans hDU) hB u a h1 (ha.trans (compl_subset_compl.2 h2))
  obtain ⟨C', hC', hCC'⟩ := determined hX hU.2 hDU (fun φ _ hε => dense_stable hU.2 hs hcl φ hε) hC0 hbl
  exact ⟨C', ext_le_record c h D _ hC', hAC.trans hCC'⟩

theorem Gap2_of : CriticalFK.P1156.Gap2 := fun hF _ => cellLocality hF

#print axioms Gap2_of

end CriticalFK.P1235
