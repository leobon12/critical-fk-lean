import CriticalFK.P468TreeBeads
import CriticalFK.P25JoFin

/-! The standard completion inside an odd-level disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

def subtree (κ : Nd) (ω : Om) : Om := fun l => ω (l ++ κ)

theorem measurable_subtree (κ : Nd) : Measurable (subtree κ) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem spl_subtree (κ : Nd) (ω : Om) : spl κ (ω, subtree κ ω) = ω := by
  funext ν
  by_cases h : κ <:+ ν
  · obtain ⟨l, rfl⟩ := h
    exact spl_app κ _ l
  · exact spl_not h _

theorem subtree_law {T T' : Tr} {B : ℝ} (hT : T.Ok B) {κ : Nd}
    (hS : ∀ l, T.S (l ++ κ) = T'.S l) : T.P.map (subtree κ) = T'.P := by
  have := hT.prob
  haveI : ∀ l, IsProbabilityMeasure (T'.S l).law := fun l => by
    rw [← hS l]
    exact (hT (l ++ κ)).prob
  haveI : IsProbabilityMeasure T'.P := by unfold Tr.P; infer_instance
  rw [← law_spl hT hS, Measure.map_map (measurable_subtree κ) (meas_spl κ)]
  have he : subtree κ ∘ spl κ = Prod.snd := by
    funext q l
    exact spl_app κ q l
  rw [he, Measure.map_snd_prod, measure_univ, one_smul]

theorem subtree_ch {T T' : Tr} {κ : Nd}
    (hS : ∀ l, T.S (l ++ κ) = T'.S l) (ω : Om) (l : Nd) :
    T.ch (l ++ κ) ω = T.ch κ ω ∘ T'.ch l (subtree κ ω) := by
  have h := ch_spl hS (ω, subtree κ ω) l
  rwa [spl_subtree] at h

theorem subtree_ex {T T' : Tr} {κ : Nd}
    (hS : ∀ l, T.S (l ++ κ) = T'.S l) (ω : Om) (l : Nd) :
    ω ∈ T.ex (l ++ κ) ↔ ω ∈ T.ex κ ∧ subtree κ ω ∈ T'.ex l := by
  have h := ex_spl hS (ω, subtree κ ω) l
  rwa [spl_subtree] at h

theorem cutState_standard {κ : Nd} (hκ : cutState κ = .standard ⟨.P, 0⟩) :
    ∀ l, cutState (l ++ κ) = .standard (ty0 criticalPm l)
  | [] => hκ
  | i :: l => by rw [List.cons_append, cutState, cutState_standard hκ l]; rfl

theorem standard_subtree {κ : Nd} (hκ : cutState κ = .standard ⟨.P, 0⟩) (l : Nd) :
    cuttingTree.S (l ++ κ) = (T0 p4).S l := by
  change (cutState (l ++ κ)).split true = _
  rw [cutState_standard hκ l]
  rfl

theorem odd_old_state (s : Side) {σ : List ℕ} (hσ : σ ≠ []) (he : ¬ Even σ.length) (k : ℕ) :
    cutState ((s, k) :: beadAddress s σ) = .standard ⟨.P, 0⟩ := by
  rw [beadAddress_old s hσ]
  simp [oldType, he]

theorem standard_subtree_interior {κ : Nd} (hκ : cutState κ = .standard ⟨.P, 0⟩) (l : Nd) :
    l ++ κ ∈ cuttingInterior 0 ↔ l ∈ Typed.Nf p4 (ty0 p4) := by
  rw [show cuttingInterior 0 = {ν | ¬ (0 < ν.length ∧ criticalPm.Leaf (cutState ν).ty)} from rfl]
  simp only [mem_ofPred_eq, cutState_standard hκ, PrefixState.ty, Typed.Nf]
  by_cases hl : l = []
  · subst l
    simp [ty0, criticalPm, Pm.Leaf, p4]
  · have hn : 0 < (l ++ κ).length := by
      have := List.length_pos_iff.mpr hl
      simp only [List.length_append]; omega
    simp only [hn, ne_eq, hl, not_false_eq_true, true_and]
    rfl

theorem standard_subtree_bd {κ : Nd} (hκ : cutState κ = .standard ⟨.P, 0⟩)
    {ω : Om} {l : Nd} (hl : cuttingTree.bd (cuttingInterior 0) ω (l ++ κ)) :
    (T0 p4).bd (Typed.Nf p4 (ty0 p4)) (subtree κ ω) l := by
  refine ⟨⟨tl_spl (standard_subtree hκ)
    (fun l => (standard_subtree_interior hκ l).1) l hl.1.1,
    fun hi => hl.1.2 ((standard_subtree_interior hκ l).2 hi)⟩,
    ((subtree_ex (standard_subtree hκ) ω l).1 hl.2).2⟩

theorem ae_standard_subtree_no_touch {φ : ℂ → ℂ} {U : Window}
    (hφ : IsConformalBijection φ (points hWin) (points U)) (hU : BoundedDisk U)
    {F : Fld U → S10.Layer} (hF : S10.TwoValuedMap U 0 p4.a p4.b F) :
    ∀ᵐ ω ∂cuttingTree.P, ∀ κ, cutState κ = .standard ⟨.P, 0⟩ → ∀ l,
      cuttingTree.bd (cuttingInterior 0) ω (l ++ κ) →
        MapsTo ((T0 p4).ch l (subtree κ ω)) (closure half) half := by
  refine ae_all_iff.2 fun κ => ?_
  by_cases hκ : cutState κ = .standard ⟨.P, 0⟩
  · have hh := no_touch hφ hU hF
    rw [← subtree_law cuttingTree_ok (standard_subtree hκ)] at hh
    filter_upwards [ae_of_ae_map (measurable_subtree κ).aemeasurable hh] with ω hω _ l hl
    exact hω l (standard_subtree_bd hκ hl)
  · exact ae_of_all _ fun _ h => (hκ h).elim

end CriticalFK.P468

#print axioms CriticalFK.P468.ae_standard_subtree_no_touch
