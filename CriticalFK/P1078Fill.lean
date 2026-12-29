import CriticalFK.P1078Finite
import CriticalFK.P465Past

/-! Filling and recovery of the previous record, from three exterior inputs. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint
open scoped Classical
namespace CriticalFK.P1078
open S10 P201
variable {U : Window} {Sel : Set ℝ} {H : (V : Window) → ℝ → Fld V → Layer}
  {α β B : ℝ}
variable (hFib : FibreStep) (hLim : StageLimit) (hU : LQGMetric.ZBAdmissible U)
  {P : Measure (Fld U)} [IsProbabilityMeasure P] {S : Set ℝ}
  (hB : 0 ≤ B) (hS : ∀ s ∈ S, |s| ≤ B)
  (hSel : MeasurableSet Sel) (hH : Filler U H α β)
  (hmap : ∀ V : Window, IsDirichletDomain V → ∀ ℓ : ℝ, TwoValuedMap V ℓ α β (H V ℓ))
  {A : Fld U → Layer} (hA : IsRev U P S A)
  (hdata : ∀ᵐ a ∂P.map A, LayerData U S a)
include hFib hLim hU hB hS hSel hH hmap hA hdata

theorem full_ident (hS' : ∀ s ∈ S, s ∈ Sel → |s - α| ≤ B ∧ |s + β| ≤ B) :
    Ident P (fun h => h) (recA U Sel H A)
      (SM U Sel B fun _ => True) (SW U Sel fun _ => True) :=
  hLim U hU Sel B hSel hB (Fld U) P (fun h => h) measurable_id
    (recA U Sel H A) (meas_recA hSel hH hA.meas)
    (finite_stage hFib hU hB hS hSel hH hmap hA hdata hS')

variable (hcell : ∀ᵐ h ∂P, ∀ n, CellGood U Sel α β n (A h) (FF U Sel H n (A h) h))
include hcell

/-- **Filling theorem.** -/
theorem fill_general (hS' : ∀ s ∈ S, s ∈ Sel → |s - α| ≤ B ∧ |s + β| ≤ B) :
    IsRev U P (newS S Sel α β) (fillA U Sel H A) := by
  have mr := meas_recA hSel hH hA.meas
  have hG : ∀ᵐ h ∂P, GR U Sel (recA U Sel H A h) := by
    filter_upwards [hA.reg, hcell] with h h1 h2
    exact ⟨h1, fun n hn hs => (h2 n ⟨hn, hs⟩).1⟩
  have hL : ∀ᵐ h ∂P, ∀ n, idx (off U (fillA U Sel H A h)) n →
      (fillA U Sel H A h).label n ∈ newS S Sel α β := by
    filter_upwards [hG, hA.lab, hcell] with h h1 h2 h3 n hn
    obtain ⟨i, hi, h4 | ⟨h4, j, hj, h5⟩⟩ := fill_labels h1 hn
    · exact Or.inl ⟨by rw [show (fillA U Sel H A h).label n = _ from h4.2]; exact h2 i hi, by
        rw [show (fillA U Sel H A h).label n = _ from h4.2]; exact h4.1⟩
    · refine Or.inr ⟨_, h2 i hi, h4, ?_⟩
      rw [show (fillA U Sel H A h).label n = _ from h5]
      exact (h3 i ⟨hi, h4⟩).2 j hj
  have hSn : ∀ s ∈ newS S Sel α β, |s| ≤ B := by
    rintro s (h | ⟨t, h1, h2, h3 | h3⟩)
    · exact hS s h.1
    · rw [h3]; exact (hS' t h1 h2).1
    · rw [h3]; exact (hS' t h1 h2).2
  refine ⟨(meas_fillL hSel).comp mr, hG.mono fun h h1 => fill_reg h1, hL, fun C hC φ => ?_⟩
  have h1 := full_ident hFib hLim hU hB hS hSel hH hmap hA hdata hS' (fillL U Sel ⁻¹' C) ((meas_fillL hSel) hC) φ
  refine h1.trans (integral_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [hG, hL] with h h2 h3
  have e1 : ∀ z, SM U Sel B (fun _ => True) (recA U Sel H A h) z = layerMean U (fillA U Sel H A h) z := by
    intro z
    rw [← fill_mean h2 hB z]
    exact clip_eq (mean_abs hB (fun n hn => hSn _ (h3 n hn)) z)
  have e2 : off U (fillA U Sel H A h) = SW U Sel (fun _ => True) (recA U Sel H A h) := off_fill h2
  show charGaussian (∫ z, SM U Sel B (fun _ => True) (recA U Sel H A h) z * φ z)
    (gv (SW U Sel (fun _ => True) (recA U Sel H A h) : Set ℂ) φ) = _
  rw [e2]
  simp only [e1]

variable {L : Fld U → Layer}

/-- General form: `L` is any version of the filled layer. -/
theorem past_general
    (hS' : ∀ s ∈ S, s ∈ Sel → |s - α| ≤ B ∧ |s + β| ≤ B) {S1 : Set ℝ} (hS1 : ∀ s ∈ S1, |s| ≤ B) (hL : IsRev U P S1 L)
    (hAL : ∀ᵐ h ∂P, (fillA U Sel H A h).trace = (L h).trace ∧
      ∀ n, idx (off U (L h)) n → (fillA U Sel H A h).label n = (L h).label n)
    {C : Set Layer} (hC : MeasurableSet C) : ∃ C', MeasurableSet C' ∧ ∀ᵐ h ∂P, A h ∈ C ↔ L h ∈ C' := by
  have mr := meas_recA hSel hH hA.meas
  have hG : ∀ᵐ h ∂P, GR U Sel (recA U Sel H A h) := by
    filter_upwards [hA.reg, hcell] with h h1 h2
    exact ⟨h1, fun n hn hs => (h2 n ⟨hn, hs⟩).1⟩
  obtain ⟨K1, k1, j1, c1⟩ := P1078.exists_kernel hU measurable_id mr (stage_presc hSel hB)
    (full_ident hFib hLim hU hB hS hSel hH hmap hA hdata hS')
  obtain ⟨K2, k2, j2, c2⟩ := P1078.exists_kernel hU measurable_id hL.meas (layer_presc hB) (hL.idt hB hS1)
  have hE : MeasurableSet {x : Rec | x.1 ∈ C} := measurable_fst hC
  have hE' : MeasurableSet (A ⁻¹' C) := hA.meas hC
  refine ⟨{ℓ | K2 ℓ (A ⁻¹' C) = 1}, (K2.measurable_coe hE') (measurableSet_singleton 1), ?_⟩
  filter_upwards [P465.kernel_event mr j1 hE, ae_of_ae_map mr.aemeasurable c1, ae_of_ae_map hL.meas.aemeasurable c2, hG, hAL]
    with h h1 h2 h3 h4 h5
  have e : K1 (recA U Sel H A h) = K2 (L h) := by
    refine Lib.N37_4Fin.law_ext fun φ => ?_
    rw [h2 φ, h3 φ]
    obtain ⟨e1, e2⟩ := P465.mean_congr h5.1 h5.2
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

end CriticalFK.P1078
