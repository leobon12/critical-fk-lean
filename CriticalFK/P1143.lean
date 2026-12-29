import CriticalFK.P1143Splice
import CriticalFK.P1078Plan

/-! P1143: filling one cell in a fibre, on an admissible window: `P1078.Gap1`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P1143
open P201 hiding splice gv_union

variable {U : Window} {Sel : Set ℝ} {B : ℝ}

/-- A cell which is filled. -/
theorem fib_fill (hU : LQGMetric.ZBAdmissible U) (hB : 0 ≤ B) (hSel : MeasurableSet Sel)
    {x : Rec} {N : ℕ} (hs : x.1.label N ∈ Sel) (hb : |x.1.label N| ≤ B)
    {V : Window} (hV : V = cel (off U x.1) N) {H : Fld V → Layer} (hH : Measurable H)
    (hR : Reveals V (x.1.label N) H (fun s z => clip B (layerMean V s z)) (off V)) :
    FibStep (SM U Sel B (· < N) x) (SW U Sel (· < N) x)
      (fun T : Fld U => H (restrictField V T))
      (fun s => SM U Sel B (· < N + 1) (x.1, Function.update x.2 N s))
      (fun s => SW U Sel (· < N + 1) (x.1, Function.update x.2 N s)) := by
  intro κ hκ hc C hC φ
  have hVU : V ≤ U := by rw [hV]; exact (cel_le _ _).trans (off_le _ _)
  have hin : ∀ {z : ℂ}, z ∈ off U x.1 → ix (off U x.1) z = N → z ∈ (V : Set ℂ) := fun {z} h1 h2 => by
    rw [hV, ← h2]; exact mem_cel_ix h1
  have hc0 : ∀ {z : ℂ}, z ∈ (V : Set ℂ) → z ∈ cel (off U x.1) N := fun {z} h => by rw [← hV]; exact h
  set W := SW U Sel (· < N) x with hWd
  have hWU : W ≤ U := (SW_le x).trans (off_le _ _)
  set D : Window := W ⊓ rest (off U x.1) N with hD
  have hDU : D ≤ U := inf_le_left.trans hWU
  have hDV : Disjoint (D : Set ℂ) V := by
    rw [disjoint_left]; intro z h1 h2; exact h1.2.2 (mem_cel.1 (hc0 h2)).2.1
  have hWe : (W : Set ℂ) = (D : Set ℂ) ∪ V := by
    ext z; constructor
    · intro hz
      by_cases h : ix (off U x.1) z = N
      · exact Or.inr (hin (SW_le x hz) h)
      · exact Or.inl ⟨hz, SW_le x hz, h⟩
    · rintro (h | h)
      · exact h.1
      · exact SW_cell0 (hc0 h)
  have hP := P1078.stage_presc (U := U) (p := (· < N)) hSel hB
  have hPV : ∀ s, off V s ≤ V := off_le V
  have h1 := P1143.splice hU hWU hDU hVU hDV hWe (hP.mz x) (hP.bd x) (ℓ := x.1.label N)
    (fun z hz => by rw [SM_cell0 (hc0 hz), clip_eq hb]) hc hH
    (n := fun s z => clip B (layerMean V s z)) (N := off V)
    (fun s => clip_meas.comp (meas_lm measurable_const measurable_const measurable_id))
    (fun s z => clip_abs hB _) hPV hR
    (fun φ => by
      have hm : Measurable fun q : Layer × ℂ =>
          (V : Set ℂ).indicator (fun z => clip B (layerMean V q.1 z)) q.2 := by
        have h2 : MeasurableSet {q : Layer × ℂ | q.2 ∈ (V : Set ℂ)} := measurable_snd V.isOpen.measurableSet
        exact Measurable.ite h2 (clip_meas.comp (meas_lm measurable_const measurable_fst measurable_snd))
          measurable_const
      refine meas_eq (meas_int hm φ) fun s => ?_
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ (V : Set ℂ)
      · simp only [indicator_of_mem hz]
      · simp only [indicator_of_notMem hz, zero_mul])
    (fun φ => by
      refine meas_eq (P1078.measurable_variance (meas_offU (U := V)) φ) fun s => ?_
      rfl) C hC φ
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun T => ?_)
  set s := H (restrictField V T)
  have eM : (∫ z, (V : Set ℂ)ᶜ.indicator (fun z => SM U Sel B (· < N) x z * φ z) z) +
      ∫ z, (V : Set ℂ).indicator (fun z => clip B (layerMean V s z) * φ z) z =
      ∫ z, SM U Sel B (· < N + 1) (x.1, Function.update x.2 N s) z * φ z := by
    have i1 : Integrable ((V : Set ℂ)ᶜ.indicator fun z => SM U Sel B (· < N) x z * φ z) :=
      (mul_int (hP.mz x) (hP.bd x) φ).indicator V.isOpen.measurableSet.compl
    have i2 : Integrable ((V : Set ℂ).indicator fun z => clip B (layerMean V s z) * φ z) :=
      (mul_int (clip_meas.comp (meas_lm measurable_const measurable_const measurable_id))
        (fun z => clip_abs hB _) φ).indicator V.isOpen.measurableSet
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ + _ = SM U Sel B (· < N + 1) (x.1, Function.update x.2 N s) z * φ z
    by_cases hz : z ∈ (V : Set ℂ)
    · rw [indicator_of_notMem (notMem_compl_iff.2 hz), indicator_of_mem hz, zero_add,
        SM_cell hs (hc0 hz), hV]
    · rw [indicator_of_mem (show z ∈ (V : Set ℂ)ᶜ from hz), indicator_of_notMem hz, add_zero,
        SM_ne fun h1 h2 => hz (hin h1 h2)]
  have eW : (SW U Sel (· < N + 1) (x.1, Function.update x.2 N s) : Set ℂ) = (D : Set ℂ) ∪ off V s := by
    ext z
    by_cases hz : z ∈ (V : Set ℂ)
    · refine (SW_cell hs (hc0 hz)).trans ?_
      rw [← hV]
      refine ⟨Or.inr, ?_⟩
      rintro (h | h)
      · exact absurd hz (disjoint_left.1 hDV h)
      · exact h
    · have h3 : z ∈ off U x.1 → ix (off U x.1) z ≠ N := fun h1 h2 => hz (hin h1 h2)
      refine (SW_ne h3).trans ⟨fun h => Or.inl ⟨h, SW_le x h, h3 (SW_le x h)⟩, ?_⟩
      rintro (h | h)
      · exact h.1
      · exact absurd (hPV s h) hz
  show charGaussian _ _ = charGaussian (∫ z, SM U Sel B (· < N + 1) (x.1, Function.update x.2 N s) z * φ z)
    (gv (SW U Sel (· < N + 1) (x.1, Function.update x.2 N s) : Set ℂ) φ)
  rw [← eM, eW, P1143.gv_union hU (hDV.mono_right (hPV s)) hDU ((hPV s).trans hVU)]

theorem Gap1_of : CriticalFK.P1078.Gap1 := by
  intro U hU Sel B hB hSel x N hs hb V hV H hH hR
  exact fib_fill hU hB hSel hs hb hV hH hR

#print axioms Gap1_of
end CriticalFK.P1143
