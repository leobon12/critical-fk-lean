import CriticalFK.S22StatementsAddress

/-! P667: U11.6a, p.210. Every component of the equality graph contains the node of a base. -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P667
open CriticalFK.S21

variable {n m : ℕ}

theorem component_congr (D : EqualityData n m) {r : ℝ} {j : ℕ} {u v : Fin n}
    (hv : v ∈ D.leaves.nodes r j) (h : D.Connected r j u v) :
    D.component r j u = D.component r j v := by
  have hs : (D.leaves.nodes r j).filter (D.Connected r j u) =
      (D.leaves.nodes r j).filter (D.Connected r j v) := by
    ext w
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun k => (h.symm _ _).trans _ _ _ k, fun k => h.trans _ _ _ k⟩
  have hn : ((D.leaves.nodes r j).filter (D.Connected r j v)).Nonempty :=
    ⟨v, Finset.mem_filter.2 ⟨hv, .refl _⟩⟩
  unfold EqualityData.component
  simp only [hs, dite_eq_left hn]

/-- Every active entry is joined to a base: its own row is active at the same level. -/
theorem exists_base (D : EqualityData n m) {J j : ℕ} (r : ℝ) (hD : D.Valid J) (hj : j ≤ J)
    {e : Fin n} (he : j ≤ D.leaves.depth e) : ∃ b ∈ D.bases,
      D.component r j (D.leaves.node r e) = D.component r j (D.leaves.node r b) := by
  by_cases hb : e ∈ D.bases
  · exact ⟨e, hb, rfl⟩
  obtain ⟨a, ha⟩ := hD.2.2.2 e hb
  obtain ⟨hs, hd⟩ := hD.2.2.1 a
  refine ⟨_, hs, component_congr D ?_ ?_⟩
  · refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [hD.2.1 _ hs]; exact hj
  · exact .symm _ _ (.rel _ _ ⟨a, by rw [hd, ha]; exact he, rfl, by rw [ha]⟩)

theorem components_card_le (D : EqualityData n m) {J j : ℕ} (r : ℝ) (hD : D.Valid J)
    (hj : j ≤ J) : (D.components r j).card ≤ D.bases.card := by
  refine (Finset.card_le_card (t := D.bases.image fun b =>
    D.component r j (D.leaves.node r b)) ?_).trans Finset.card_image_le
  intro c hc
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨b, hb, h⟩ := exists_base D r hD hj (Finset.mem_filter.1 he).2
  exact Finset.mem_image.2 ⟨b, hb, h.symm⟩

theorem u_le (D : EqualityData n m) (r : ℝ) (j : ℕ) : D.u r j ≤ (D.components r j).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- Singletons count once, every other component at least twice. -/
theorem two_components_le (D : EqualityData n m) (r : ℝ) (j : ℕ) :
    2 * (D.components r j).card ≤ (D.leaves.nodes r j).card + D.u r j := by
  have h1 : (D.leaves.nodes r j).card = ∑ c ∈ D.components r j, D.componentSize r j c :=
    Finset.card_eq_sum_card_image (D.component r j) _
  have h2 : D.u r j = ∑ c ∈ D.components r j, if D.componentSize r j c = 1 then 1 else 0 := by
    unfold EqualityData.u EqualityData.singletons
    rw [Finset.card_filter]
  rw [h1, h2, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c hc => ?_
  have h3 : 1 ≤ D.componentSize r j c := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, rfl⟩⟩
  split_ifs <;> omega

theorem surplus (v c u d : ℕ) (h1 : c + u ≤ d) (h2 : 2 * c ≤ v) :
    (1/2:ℝ) * max ((v+u:ℕ)-2*(d:ℝ)) 0 ≤ (v:ℝ)/2-c := by
  have h1' : (c:ℝ) + u ≤ d := by exact_mod_cast h1
  have h2' : 2 * (c:ℝ) ≤ v := by exact_mod_cast h2
  have hu : (0:ℝ) ≤ u := Nat.cast_nonneg u
  have : max (((v+u:ℕ):ℝ)-2*(d:ℝ)) 0 ≤ v - 2 * c := by
    refine max_le ?_ (by linarith)
    push_cast; linarith
  linarith

theorem U11_6a_of : CriticalFK.S22.U11_6a := by
  refine ⟨surplus, fun n m J j D r hD hj _ => ?_⟩
  have h1 := components_card_le D r hD hj
  have h2 := u_le D r j
  have h3 := two_components_le D r j
  have hc : D.c r j = (D.components r j).card - D.u r j := rfl
  have hv : D.v r j = (D.leaves.nodes r j).card - D.u r j := rfl
  have h := surplus (D.v r j) (D.c r j) (D.u r j) D.bases.card (by omega) (by omega)
  rwa [show D.v r j + D.u r j = (D.leaves.nodes r j).card by omega] at h

#print axioms U11_6a_of
end CriticalFK.P667
