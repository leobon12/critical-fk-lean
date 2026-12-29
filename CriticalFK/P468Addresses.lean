import CriticalFK.P468Disjoint
import CriticalFK.S44StatementsNest

/-! P468: an occupied cell is determined by its domain and its side. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P468
open S44

theorem bead_append_ancestor {s : Side} {x : Duo} (ρ τ : List ℕ) {v : Node}
    (hv : bead s x (ρ ++ τ) = some v) :
    ∃ u, bead s x τ = some u ∧ v.region ⊆ u.region := by
  induction ρ generalizing v with
  | nil => exact ⟨v, hv, Subset.rfl⟩
  | cons k ρ ih =>
    obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨u, hu, hwu⟩ := ih hw
    exact ⟨u, hu, (piece_region_subset hv).trans hwu⟩

theorem cell_bead_subset {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hv : cell s x σ = some v) :
    ∃ u, bead s x σ = some u ∧ v.region ⊆ u.region := by
  obtain ⟨_, u, k, hu, hv⟩ := cell_entry hv
  exact ⟨u, hu, piece_region_subset hv⟩

theorem bead_same_level_unique {s : Side} {x : Duo}
    (hgood : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    (σ : List ℕ) {τ : List ℕ} {v w : Node}
    (hv : bead s x σ = some v) (hw : bead s x τ = some w)
    (hlen : σ.length = τ.length) {z : ℂ} (hz : z ∈ v.region) (hz' : z ∈ w.region) :
    σ = τ := by
  induction σ generalizing τ v w with
  | nil =>
    exact (List.length_eq_zero_iff.1 hlen.symm).symm
  | cons k σ ih =>
    cases τ with
    | nil => simp at hlen
    | cons j τ =>
      obtain ⟨v₀, hv₀, hv⟩ := Option.bind_eq_some_iff.1 hv
      obtain ⟨w₀, hw₀, hw⟩ := Option.bind_eq_some_iff.1 hw
      have hστ := ih hv₀ hw₀ (by simpa using hlen)
        (piece_region_subset hv hz) (piece_region_subset hw hz')
      subst τ
      have hnode : v₀ = w₀ := Option.some.inj (hv₀.symm.trans hw₀)
      subst w₀
      have hkj : k = j := by
        by_contra hn
        have hd := (bead_charted s x σ hv₀).pieces_disjoint (hgood σ v₀ hv₀).cut hv hw
          (fun he => hn (congrArg Prod.snd he))
        exact disjoint_left.1 hd hz hz'
      subst j
      rfl

theorem cell_child_disjoint {s : Side} {x : Duo}
    (hgood : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    {σ : List ℕ} {k : ℕ} {v w : Node}
    (hv : cell s x σ = some v) (hw : bead s x (k :: σ) = some w) :
    Disjoint v.region w.region := by
  obtain ⟨hσ, u, j, hu, huv⟩ := cell_entry hv
  obtain ⟨u', hu', huw⟩ := Option.bind_eq_some_iff.1 hw
  have he : u = u' := Option.some.inj (hu.symm.trans hu')
  subst u'
  simp only [ite_eq_right hσ] at huw
  apply (bead_charted s x σ hu).pieces_disjoint (hgood σ u hu).cut huv huw
  intro he
  have hside : s = s.opp := congrArg Prod.fst he
  cases s <;> cases hside

theorem cell_descendant_disjoint {s : Side} {x : Duo}
    (hgood : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    {σ ρ : List ℕ} {k : ℕ} {v w : Node}
    (hv : cell s x σ = some v) (hw : cell s x (ρ ++ k :: σ) = some w) :
    Disjoint v.region w.region := by
  obtain ⟨u, hu, hwu⟩ := cell_bead_subset hw
  obtain ⟨u', hu', huu'⟩ := bead_append_ancestor ρ (k :: σ) hu
  exact (cell_child_disjoint hgood hv hu').mono_right (hwu.trans huu')

theorem cell_address_unique_of_le {s : Side} {x : Duo}
    (hgood : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    {σ τ : List ℕ} {v w : Node} (hv : cell s x σ = some v) (hw : cell s x τ = some w)
    (hlen : σ.length ≤ τ.length) {z : ℂ} (hz : z ∈ v.region) (hz' : z ∈ w.region) :
    σ = τ := by
  obtain ⟨u, hu, hvu⟩ := cell_bead_subset hv
  obtain ⟨u', hu', hwu'⟩ := cell_bead_subset hw
  let n := τ.length - σ.length
  obtain ⟨a, ha, hua⟩ := bead_append_ancestor (s := s) (x := x) (τ.take n) (τ.drop n)
    (by simpa only [List.take_append_drop] using hu')
  have hsuffix : σ = τ.drop n := bead_same_level_unique hgood σ hu ha
    (by simp only [List.length_drop]; dsimp [n]; omega) (hvu hz) (hua (hwu' hz'))
  have hdecomp : τ = τ.take n ++ σ := by rw [hsuffix, List.take_append_drop]
  by_cases he : τ.take n = []
  · simpa only [he, List.nil_append] using hdecomp.symm
  · rw [← List.dropLast_append_getLast he, List.append_assoc,
      List.cons_append, List.nil_append] at hdecomp
    have hd := cell_descendant_disjoint hgood hv (hdecomp ▸ hw)
    exact False.elim (disjoint_left.1 hd hz hz')

theorem cell_address_unique {s : Side} {x : Duo}
    (hgood : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    {σ τ : List ℕ} {v w : Node} (hv : cell s x σ = some v) (hw : cell s x τ = some w)
    {z : ℂ} (hz : z ∈ v.region) (hz' : z ∈ w.region) : σ = τ := by
  rcases le_total σ.length τ.length with h | h
  · exact cell_address_unique_of_le hgood hv hw h hz hz'
  · exact (cell_address_unique_of_le hgood hw hv h hz' hz).symm

end CriticalFK.P468

#print axioms CriticalFK.P468.cell_address_unique
