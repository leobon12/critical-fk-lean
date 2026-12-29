import CriticalFK.P468Addresses
import CriticalFK.P468Offspring

/-! P468: both uniqueness clauses in the cells/offspring correspondence. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P468
open S44

theorem sideNo_injective : Function.Injective sideNo := by
  intro s t h
  cases s <;> cases t <;> simp_all [sideNo, Side.select]

theorem parentCoord_inj {d : S05.MarkedD} (hd : P112.Marks d) :
    InjOn (localCoord (S05.parentChart d)) H := by
  intro z hz w hw he
  change value (S05.parentChart d (pt z)) = value (S05.parentChart d (pt w)) at he
  rw [P100.parent_pt hd hz.le, P100.parent_pt hd hw.le] at he
  exact P110.mo_inj hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2)
    (show 0 ≤ z.im from le_of_lt hz) (show 0 ≤ w.im from le_of_lt hw) he

theorem IsChildOf.address_unique {d : S05.MarkedD} {b : S07.CriticalBranch} {x : Duo}
    (hd : P112.Marks d)
    (hgood : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    {s t : Side} {σ τ : List ℕ} {j : ℕ}
    (hs : S44.IsChildOf d b s x σ j) (ht : S44.IsChildOf d b t x τ j) :
    (s, σ) = (t, τ) := by
  obtain ⟨v, ch, hv, hch, he, hside, _⟩ := hs
  obtain ⟨w, ch', hw, hch', he', hside', _⟩ := ht
  have hchild : ch = ch' := Option.some.inj (hch.symm.trans hch')
  subst ch'
  have hst : s = t := sideNo_injective (hside.symm.trans hside')
  subst t
  have hregions : localCoord (S05.parentChart d) '' v.region =
      localCoord (S05.parentChart d) '' w.region := he.symm.trans he'
  obtain ⟨z, hz⟩ := (cell_charted hv).region_nonempty
  obtain ⟨z', hz', hzz'⟩ := hregions ▸ mem_image_of_mem (localCoord (S05.parentChart d)) hz
  have hez : z' = z := parentCoord_inj hd ((cell_charted hw).region_subset hz')
    ((cell_charted hv).region_subset hz) hzz'
  subst z'
  have hστ := cell_address_unique (hgood s) hv hw hz hz'
  subst τ
  rfl

theorem IsChildOf.address_existsUnique_iff {d : S05.MarkedD} {b : S07.CriticalBranch} {x : Duo}
    (hd : P112.Marks d)
    (hgood : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v) (j : ℕ) :
    (∃! p : Side × List ℕ, S44.IsChildOf d b p.1 x p.2 j) ↔
      ∃ p : Side × List ℕ, S44.IsChildOf d b p.1 x p.2 j := by
  constructor
  · exact ExistsUnique.exists
  · rintro ⟨p, hp⟩
    exact ⟨p, hp, fun q hq => IsChildOf.address_unique hd hgood hq hp⟩

/-- Once the geometric existence statements are known, no further uniqueness argument is needed. -/
theorem children_iff_exists {d : S05.MarkedD} {c : ℝ} {J : Fld dWin} {x : Duo}
    (hd : P112.Marks d)
    (hg : P100.Fair (signedExploration c d.1.2 d.2 J).geometry)
    (hgood : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v) :
    ((∀ s σ, (cell s x σ).isSome → ∃! j, S44.IsChildOf d (branchInField d c J) s x σ j) ∧
      ∀ j, ((branchInField d c J).exploration.offspring j).isSome →
        ∃! p : Side × List ℕ, S44.IsChildOf d (branchInField d c J) p.1 x p.2 j) ↔
    ((∀ s σ, (cell s x σ).isSome → ∃ j, S44.IsChildOf d (branchInField d c J) s x σ j) ∧
      ∀ j, ((branchInField d c J).exploration.offspring j).isSome →
        ∃ p : Side × List ℕ, S44.IsChildOf d (branchInField d c J) p.1 x p.2 j) := by
  simp_rw [IsChildOf.existsUnique_iff hd hg, IsChildOf.address_existsUnique_iff hd hgood]

end CriticalFK.P468

#print axioms CriticalFK.P468.children_iff_exists
