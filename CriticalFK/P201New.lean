import CriticalFK.P201Ext
import CriticalFK.P201Inputs
import CriticalFK.S43Statements

/-! P201: `S43.U6_1a` from existence in bounded domains and the clause on the loops of the layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace Bornology IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P201

variable {U : Window} {c a b : ℝ}

/-- Two maps of one window agree. -/
theorem maps_agree {F G : Fld U → Layer} (hF : Uniq U c a b F) (hG : TwoValuedMap U c a b G) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), (G h).trace = (F h).trace ∧
      ∀ n, CellIndex U (G h) n → (G h).label n = (F h).label n :=
  ae_of_ae_map (measurable_id.prodMk hG.1).aemeasurable (hF _ hG.2)

theorem fam_map (H : ExistsTwoValued) (hU : IsDirichletDomain U) (h : Off a b) :
    TwoValuedMap U c a b (twoValued U c a b) := (family H).1 U hU c a b h.1 h.2.1 h.2.2

/-- **Uniqueness** in all Dirichlet windows. -/
theorem fam_uniq (H : ExistsTwoValued) (hU : IsDirichletDomain U) (h : Off a b) :
    Uniq U c a b (twoValued U c a b) := by
  obtain ⟨F, hF, -⟩ := all_windows H U hU c
  obtain ⟨-, h2, -⟩ := hF a b h
  have h3 := maps_agree h2 (fam_map H hU h)
  intro P hP
  rw [← hP.2.1] at h3
  filter_upwards [h2 P hP, ae_of_ae_map measurable_fst.aemeasurable h3] with x k1 k2
  refine ⟨k1.1.trans k2.1.symm, fun n hn => (k1.2 n hn).trans (k2.2 n ?_).symm⟩
  exact (cellIndex_congr (k1.1.trans k2.1.symm) n).1 hn

/-- **Monotonicity** in all Dirichlet windows. -/
theorem fam_mono (H : ExistsTwoValued) (hU : IsDirichletDomain U) {a' b' : ℝ} (h : Off a b) (h1 : a ≤ a')
    (h2 : b ≤ b') : ∀ᵐ k ∂gffLaw U (fun _ => c), (twoValued U c a b k).trace ⊆ (twoValued U c a' b' k).trace := by
  have h' : Off a' b' := ⟨h.1.trans_le h1, h.2.1.trans_le h2, h.2.2.trans (add_le_add h1 h2)⟩
  obtain ⟨F, hF, hm⟩ := all_windows H U hU c
  filter_upwards [maps_agree (hF a b h).2.1 (fam_map H hU h), maps_agree (hF a' b' h').2.1 (fam_map H hU h'),
    hm a b a' b' h h1 h2] with k k1 k2 k3
  rw [k1.1, k2.1]; exact k3

/-- `S43.U6_1a` from existence and the loops. -/
theorem U6_1a_of_loops (H : ExistsTwoValued)
    (L : ∀ U : Window, IsDirichletDomain U → IsBounded (points U) → ∀ c, S43.LayerIsLoops U c) : S43.U6_1a :=
  ⟨family H, fun _ hU _ _ _ ha hb hab => ⟨fam_map H hU ⟨ha, hb, hab⟩, fam_uniq H hU ⟨ha, hb, hab⟩⟩, L,
    fun _ hU _ _ _ _ _ ha hb hab h1 h2 => fam_mono H hU ⟨ha, hb, hab⟩ h1 h2⟩

end CriticalFK.P201
