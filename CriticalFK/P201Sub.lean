import CriticalFK.P25Mart

/-! P201: the subtree of a node: its law, and its independence of the earlier generations. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 CriticalFK.P25.Tr

/-- The curves below a node. -/
def sb (ν : Nd) (ω : Om) : Om := fun κ => ω (κ ++ ν)

/-- The tree below a node. -/
def sub (T : Tr) (ν : Nd) : Tr := ⟨fun κ => T.S (κ ++ ν), T.vl ν⟩

variable {T : Tr} {B : ℝ}

theorem sub_vl (T : Tr) (ν : Nd) : ∀ κ, (sub T ν).vl κ = T.vl (κ ++ ν)
  | [] => rfl
  | _ :: _ => rfl

theorem sub_ok (h : T.Ok B) (ν : Nd) : (sub T ν).Ok B := fun κ => by
  rw [sub_vl]; exact h _

theorem sub_ch (T : Tr) (ν : Nd) (ω : Om) : ∀ κ, T.ch (κ ++ ν) ω = T.ch ν ω ∘ (sub T ν).ch κ (sb ν ω)
  | [] => rfl
  | i :: κ => by
    show T.ch (κ ++ ν) ω ∘ (T.S (κ ++ ν)).kid i (ω (κ ++ ν)) = _
    rw [sub_ch T ν ω κ]; rfl

theorem sub_ex (T : Tr) (ν : Nd) (ω : Om) : ∀ κ, ω ∈ T.ex (κ ++ ν) ↔ ω ∈ T.ex ν ∧ sb ν ω ∈ (sub T ν).ex κ
  | [] => ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  | i :: κ => by
    show (ω ∈ T.ex (κ ++ ν) ∧ _) ↔ _
    rw [sub_ex T ν ω κ, and_assoc]; rfl

theorem meas_sb (ν : Nd) : Measurable (sb ν) := measurable_pi_iff.2 fun κ => measurable_pi_apply (κ ++ ν)

theorem coord_indep (h : T.Ok B) : iIndepFun (fun (ν : Nd) (ω : Om) => ω ν) T.P := by
  have := fun ν => (h ν).prob
  exact iIndepFun_infinitePi (P := fun ν => (T.S ν).law) (X := fun _ c => c) fun _ => measurable_id

theorem map_sb (h : T.Ok B) (ν : Nd) : T.P.map (sb ν) = (sub T ν).P := by
  have hp := h.prob
  have := fun ν => (h ν).prob
  have h1 : iIndepFun (fun (κ : Nd) (ω : Om) => ω (κ ++ ν)) T.P :=
    (coord_indep h).precomp (g := fun κ : Nd => κ ++ ν) (List.append_left_injective ν)
  have h2 := h1.map_fun_eq_infinitePi_map fun κ => measurable_pi_apply (κ ++ ν)
  refine h2.trans ?_
  unfold P
  congr 1
  funext κ
  exact Measure.infinitePi_map_eval (fun ν => (T.S ν).law) (κ ++ ν)

theorem indep_sb (h : T.Ok B) (ν : Nd) : IndepFun (rs ν.length) (sb ν) T.P := by
  have hp := h.prob
  have h1 := (iIndepFun_iff_iIndep _ _ _).1 (coord_indep h)
  have h2 := indep_iSup_of_disjoint (S := {κ : Nd | κ.length < ν.length}) (T := {κ : Nd | ν.length ≤ κ.length})
    (fun κ => (measurable_pi_apply κ).comap_le) h1 (disjoint_left.2 fun κ h3 h4 =>
      absurd (show ν.length ≤ κ.length from h4) (not_le.2 h3))
  refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right h2 ?_) ?_)
  · refine measurable_iff_comap_le.1 (@Measurable.of_eval _ _ _ (_) _ _ fun κ => ?_)
    refine Measurable.mono (comap_measurable fun ω : Om => ω (κ ++ ν)) ?_ le_rfl
    exact le_iSup₂_of_le (κ ++ ν) (by simp) le_rfl
  · refine measurable_iff_comap_le.1 (@Measurable.of_eval _ _ _ (_) _ _ fun κ => ?_)
    unfold rs
    split_ifs with hκ
    · refine Measurable.mono (comap_measurable fun ω : Om => ω κ) ?_ le_rfl
      exact le_iSup₂_of_le κ hκ le_rfl
    · exact @measurable_const _ _ _ (_) _

/-- **Fubini below a node**: the subtree is independent of the earlier generations. -/
theorem sub_int (h : T.Ok B) (ν : Nd) {E : Set (Om × Om)} (hE : MeasurableSet E) :
    T.P {ω | (rs ν.length ω, sb ν ω) ∈ E} = ∫⁻ ω, (sub T ν).P {ω' | (rs ν.length ω, ω') ∈ E} ∂T.P := by
  have hp := h.prob
  have hp' := (sub_ok h ν).prob
  have hm := measurable_rs ν.length
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable (meas_sb ν).aemeasurable).1 (indep_sb h ν)
  have h2 : T.P {ω | (rs ν.length ω, sb ν ω) ∈ E} =
      T.P.map (fun ω => (rs ν.length ω, sb ν ω)) E := by
    rw [Measure.map_apply (hm.prodMk (meas_sb ν)) hE]; rfl
  rw [h2, h1, map_sb h, Measure.prod_apply hE, lintegral_map (measurable_measure_prodMk_left hE) hm]
  rfl

end CriticalFK.P201
