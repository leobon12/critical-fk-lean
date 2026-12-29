import CriticalFK.P1078Kernel
import CriticalFK.P1078Analytic
import CriticalFK.P1078Interfaces

/-! Finite filling stages on an admissible window, from the single-cell step. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint
open scoped Classical
namespace CriticalFK.P1078
open S10 P201
variable {U : Window} {Sel : Set ℝ} {H : (V : Window) → ℝ → Fld V → Layer}
  {α β B : ℝ}
variable (hFib : FibreStep) (hU : LQGMetric.ZBAdmissible U)
  {P : Measure (Fld U)} [IsProbabilityMeasure P] {S : Set ℝ}
  (hB : 0 ≤ B) (hS : ∀ s ∈ S, |s| ≤ B)
  (hSel : MeasurableSet Sel) (hH : Filler U H α β)
  (hmap : ∀ V : Window, IsDirichletDomain V → ∀ ℓ : ℝ, TwoValuedMap V ℓ α β (H V ℓ))
  {A : Fld U → Layer} (hA : IsRev U P S A)
  (hdata : ∀ᵐ a ∂P.map A, LayerData U S a)
include hFib hU hB hS hSel hH hmap hA hdata

theorem finite_stage (hS' : ∀ s ∈ S, s ∈ Sel → |s - α| ≤ B ∧ |s + β| ≤ B) (N : ℕ) : Ident P (fun h => h) (fun h => trunc N (recA U Sel H A h))
    (SM U Sel B (· < N)) (SW U Sel (· < N)) := by
  have mr := meas_recA hSel hH hA.meas
  induction N with
  | zero =>
    intro C hC φ
    have hC' : MeasurableSet {a : Layer | ((a, fun _ => emptyLayer) : Rec) ∈ C} :=
      (measurable_id.prodMk measurable_const) hC
    have h1 := hA.idt hB hS _ hC' φ
    have e : (fun h => trunc 0 (recA U Sel H A h)) ⁻¹' C =
        A ⁻¹' {a : Layer | ((a, fun _ => emptyLayer) : Rec) ∈ C} := by
      ext h
      show trunc 0 (recA U Sel H A h) ∈ C ↔ ((A h, fun _ => emptyLayer) : Rec) ∈ C
      have : trunc 0 (recA U Sel H A h) = (A h, fun _ => emptyLayer) :=
        by
        refine Prod.ext rfl (funext fun n => ?_)
        show (if n < 0 then FF U Sel H n (A h) h else emptyLayer) = _
        exact ite_eq_right (Nat.not_lt_zero n)
      rw [this]
    rw [e, h1]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    have e1 : ∀ z, SM U Sel B (· < 0) (trunc 0 (recA U Sel H A h)) z = clip B (layerMean U (A h) z) := by
      intro z
      have hx : (trunc 0 (recA U Sel H A h)).1 = A h := rfl
      unfold SM
      rw [hx, layerMean_eq U (A h) z]
      by_cases h1 : z ∈ off U (A h)
      · rw [ite_eq_left h1, ite_eq_left h1,
          ite_eq_right (fun h2 : Act Sel (· < 0) (A h) _ => absurd h2.1 (Nat.not_lt_zero _))]
      · rw [ite_eq_right h1, ite_eq_right h1]
        unfold clip
        rw [min_eq_right hB, max_eq_right (by linarith)]
    have e2 : SW U Sel (· < 0) (trunc 0 (recA U Sel H A h)) = off U (A h) := by
      ext z
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h'.1 (Nat.not_lt_zero _)⟩⟩
    show charGaussian (∫ z, clip B (layerMean U (A h) z) * φ z) (gv (off U (A h) : Set ℂ) φ) =
      charGaussian (∫ z, SM U Sel B (· < 0) (trunc 0 (recA U Sel H A h)) z * φ z)
        (gv (SW U Sel (· < 0) (trunc 0 (recA U Sel H A h)) : Set ℂ) φ)
    rw [e2]
    simp only [e1]
  | succ N ih =>
    have mt : Measurable fun h => trunc N (recA U Sel H A h) := (meas_trunc N).comp mr
    have mF : Measurable (Function.uncurry fun (x : Rec) (T : Fld U) => FF U Sel H N x.1 T) :=
      (meas_FF hSel hH N).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have mup : Measurable fun q : Rec × Layer => ((q.1.1, Function.update q.1.2 N q.2) : Rec) := by
      refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun n => ?_)
      by_cases h : n = N
      · subst h; simp only [Function.update_self]; exact measurable_snd
      · simp only [Function.update_of_ne h]
        exact (measurable_pi_apply n).comp (measurable_snd.comp measurable_fst)
    have hP1 := stage_presc (U := U) (p := (· < N + 1)) hSel hB
    have hP' : Presc U B (fun q : Rec × Layer => SM U Sel B (· < N + 1) (q.1.1, Function.update q.1.2 N q.2))
        (fun q : Rec × Layer => SW U Sel (· < N + 1) (q.1.1, Function.update q.1.2 N q.2)) :=
      ⟨fun q => hP1.mz _, fun q => hP1.bd _, fun q => hP1.le _, fun φ => (hP1.mm φ).comp mup,
        fun φ => (hP1.mg φ).comp mup⟩
    have hval : ∀ᵐ x ∂P.map (fun h => trunc N (recA U Sel H A h)),
        LayerData U S x.1 := by
      have h1 := hdata
      have h2 : P.map A = (P.map fun h => trunc N (recA U Sel H A h)).map Prod.fst := by
        rw [Measure.map_map measurable_fst mt]; rfl
      rw [h2] at h1
      exact ae_of_ae_map measurable_fst.aemeasurable h1
    have hstep := P1078.step hU measurable_id mt (stage_presc hSel hB) ih mF hP' (by
      filter_upwards [hval] with x hx
      by_cases hs : SelAt U Sel x.1 N
      · have hT := hmap _ (hx.2 N hs.1) (x.1.label N)
        have h6 := tv_reveals hT
        have hVU : cel (off U x.1) N ≤ U := (cel_le _ _).trans (off_le _ _)
        have hR : Reveals (cel (off U x.1) N) (x.1.label N) (H (cel (off U x.1) N) (x.1.label N))
            (fun s z => clip B (layerMean (cel (off U x.1) N) s z)) (off (cel (off U x.1) N)) := by
          refine h6.idt hB fun s hs' => ?_
          have h9 := hS' _ (hx.1 N hs.1) hs.2
          rcases hs' with rfl | rfl
          · exact h9.1
          · exact h9.2
        have h7 := hFib U hU Sel B hB hSel x N hs.2 (hS _ (hx.1 N hs.1)) _ rfl _ h6.meas hR
        have e : FF U Sel H N x.1 = fun T : Fld U =>
            H (cel (off U x.1) N) (x.1.label N) (restrictField (cel (off U x.1) N) T) :=
          funext fun T => ite_eq_left hs
        rw [e]
        exact h7
      · have e : FF U Sel H N x.1 = fun _ => emptyLayer := funext fun T => ite_eq_right hs
        rw [e]
        exact fib_skip hs emptyLayer)
    intro C hC φ
    have h8 := hstep _ (mup hC) φ
    have e : ∀ h, ((trunc N (recA U Sel H A h)).1, Function.update (trunc N (recA U Sel H A h)).2 N
        (FF U Sel H N (trunc N (recA U Sel H A h)).1 h)) = trunc (N + 1) (recA U Sel H A h) := by
      intro h
      refine Prod.ext rfl (funext fun n => ?_)
      show Function.update (fun n => if n < N then _ else _) N _ n = if n < N + 1 then _ else _
      by_cases h1 : n = N
      · subst h1
        rw [Function.update_self, ite_eq_left n.lt_succ_self]; rfl
      · rw [Function.update_of_ne h1]
        by_cases h2 : n < N
        · rw [ite_eq_left h2, ite_eq_left (h2.trans N.lt_succ_self)]
        · rw [ite_eq_right h2, ite_eq_right (fun h3 => h1 (le_antisymm (Nat.lt_succ_iff.1 h3) (not_lt.1 h2)))]
    have e' : (fun h => (trunc N (recA U Sel H A h), FF U Sel H N (trunc N (recA U Sel H A h)).1 h)) ⁻¹'
        ((fun q : Rec × Layer => ((q.1.1, Function.update q.1.2 N q.2) : Rec)) ⁻¹' C) =
        (fun h => trunc (N + 1) (recA U Sel H A h)) ⁻¹' C := by
      ext h
      show ((trunc N (recA U Sel H A h)).1, Function.update (trunc N (recA U Sel H A h)).2 N
        (FF U Sel H N (trunc N (recA U Sel H A h)).1 h)) ∈ C ↔ trunc (N + 1) (recA U Sel H A h) ∈ C
      rw [e]
    simp only [id_eq, e] at h8
    rw [e'] at h8
    exact h8

end CriticalFK.P1078
