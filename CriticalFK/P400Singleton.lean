import CriticalFK.S21StatementsAuxiliary
import CriticalFK.P405Graph

/-! The singleton alternative uses only the deterministic full-leaf geometry. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P400
open S21

lemma singleton_nodes_eq {n m : ℕ} (D : EqualityData n m) (r : ℝ) (j : ℕ)
    {u v : Fin n} (hu : u ∈ D.leaves.nodes r j) (hv : v ∈ D.leaves.nodes r j)
    (hconn : D.Connected r j u v)
    (hs : D.component r j u ∈ D.singletons r j) : u = v := by
  have hc := P405.component_eq_of_connected D r j hv hconn
  have hcard := (Finset.mem_filter.mp hs).2
  change ((D.leaves.nodes r j).filter
    (fun w => D.component r j w = D.component r j u)).card = 1 at hcard
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hu' : u ∈ ({w} : Finset (Fin n)) := hw ▸ Finset.mem_filter.mpr ⟨hu, rfl⟩
  have hv' : v ∈ ({w} : Finset (Fin n)) := hw ▸ Finset.mem_filter.mpr ⟨hv, hc.symm⟩
  exact (Finset.mem_singleton.mp hu').trans (Finset.mem_singleton.mp hv').symm

theorem SingletonAlternatives_of : CriticalFK.S21.SingletonAlternatives := by
  intro n m d D o s a base i j K h C c α tag q hD hR hT hbase hb hj
    hw hrow hreg hsingle hsep
  cases tag with
  | singular => exact Or.inl rfl
  | twoBits b b' => exact Or.inr (Or.inl ⟨b, b', rfl, hw.1⟩)
  | auxiliary b a' => exact Or.inr (Or.inr ⟨b, a', rfl⟩)
  | failed => exact hw.elim
  | nearLink u v =>
    exfalso
    obtain ⟨e, he, hq, hi⟩ := hrow u v rfl
    have hji : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have ht : j ≤ D.leaves.depth (D.row e).target := by
      rw [← (hD.2.2.1 e).2, hi]
      exact hji
    have hjJ : j ≤ s.J := ht.trans (hD.1 _)
    have hbact : D.leaves.node (s.r j) base ∈ D.leaves.nodes (s.r j) j :=
      Finset.mem_image.mpr ⟨base, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hD.2.1 base hb).symm ▸ hjJ⟩, rfl⟩
    have htact : D.leaves.node (s.r j) (D.row e).target ∈ D.leaves.nodes (s.r j) j :=
      Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
    have hnodes := singleton_nodes_eq D (s.r j) j hbact htact
      (Relation.EqvGen.rel _ _ ⟨e, hi.symm ▸ hji, congrArg _ he, rfl⟩) hsingle
    obtain ⟨center, hcenter, hregular⟩ := hreg
    have hR0 : (0 : ℝ) < s.R := by exact_mod_cast (by omega : 0 < s.R)
    have hr : 0 < s.r j := div_pos hT (pow_pos hR0 _)
    have hbnear := P405.near_center D.leaves hr (by omega : 1 ≤ s.R)
      hregular hcenter.symm
    have htnear := P405.near_center D.leaves hr (by omega : 1 ≤ s.R)
      hregular (hnodes.symm.trans hcenter.symm)
    have htriangle := abs_sub_le (D.leaves.time (D.row e).target : ℝ)
      (D.leaves.time center) (D.leaves.time base)
    rw [abs_sub_comm (D.leaves.time center : ℝ) (D.leaves.time base)] at htriangle
    have hfar := hw.2.2.1
    rw [← hbase, ← hq] at hfar
    rw [mul_div_assoc] at hsep
    linarith

#print axioms SingletonAlternatives_of
end CriticalFK.P400
