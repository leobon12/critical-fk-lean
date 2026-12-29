import CriticalFK.P468Addresses
import CriticalFK.S49Statements2

/-! P607: uniqueness of the cell containing a mark, including cells on opposite
sides of the trunk. The two sides may use different length orderings. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P607
open S44 S49 MoT.S13C0

theorem cutList_completion (T : Side → Side) {x : Duo} {c : Curve}
    (hc : S41.GoodCut 2 (x.1, c)) :
    ∃ d : Side → CutData, S41.IsCut 2 (S41.Cut.raw (x.1, c)) d ∧
      ∀ s k, ((cutList s (T s) x c).out k).isSome → d s = cutList s (T s) x c := by
  obtain ⟨d₀, hd₀⟩ := hc.2.2.1
  let d : Side → CutData := fun s =>
    if H : ∃ k, ((cutList s (T s) x c).out k).isSome then cutList s (T s) x c else d₀ s
  refine ⟨d, fun s => ?_, fun s k hk => ?_⟩
  · dsimp [d]
    split_ifs with H
    · obtain ⟨k, hk⟩ := H
      exact (P468.cutList_spec hk).1
    · exact hd₀ s
  · exact dite_eq_left ⟨k, hk⟩

theorem cutList_domains_disjoint (T : Side → Side) {x : Duo} {c : Curve}
    (hc : S41.GoodCut 2 (x.1, c)) {s s' : Side} {k j : ℕ}
    (hk : ((cutList s (T s) x c).out k).isSome)
    (hj : ((cutList s' (T s') x c).out j).isSome) (hne : (s, k) ≠ (s', j)) :
    Disjoint ((cutList s (T s) x c).piece k).U ((cutList s' (T s') x c).piece j).U := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 hj
  have hP := (P468.cutList_entry hp).1
  have hP' := (P468.cutList_entry hp').1
  refine disjoint_left.2 fun z hz hz' => hne ?_
  have he := Sk15.comp_eq_of_mem (Sk15.piece_geom hP).1 (Sk15.piece_geom hP').1 hz hz'
  obtain ⟨d, hd, heq⟩ := cutList_completion T hc
  have ek := heq s k hk
  have ej := heq s' j hj
  have hsingle : S41.Cut.raw (x.1, c) 0 = some (0, x.1, fun _ => c) := by
    simp [S41.Cut.raw, RawChain.single]
  obtain ⟨q, _, hq⟩ := (hc.2.2.2 d hd).1 0 0 x.1 (fun _ => c) hsingle _
    (Sk15.piece_geom hP).1
  have hqk : (s, k) = q := hq _ (by
    dsimp only
    rw [ek]
    exact ⟨hk, P468.cutList_idx hk, rfl⟩)
  have hqj : (s', j) = q := hq _ (by
    dsimp only
    rw [ej]
    exact ⟨hj, P468.cutList_idx hj, he.symm⟩)
  exact hqk.trans hqj.symm

theorem root_beads_disjoint {x : Duo} (hc : S41.GoodCut 2 (x.1, line x.2))
    {s t : Side} {k j : ℕ} {v w : Node}
    (hv : bead s x [k] = some v) (hw : bead t x [j] = some w)
    (hst : s ≠ t) : Disjoint v.region w.region := by
  have hv' : (⟨0, x, id⟩ : Node).piece s s.opp (line x.2) k = some v := by
    simpa [bead, nodeLine] using hv
  have hw' : (⟨0, x, id⟩ : Node).piece t t.opp (line x.2) j = some w := by
    simpa [bead, nodeLine] using hw
  have hk : ((cutList s s.opp x (line x.2)).out k).isSome := by
    have h : ((⟨0, x, id⟩ : Node).piece s s.opp (line x.2) k).isSome := by rw [hv']; rfl
    simpa only [Node.piece, Option.isSome_map] using h
  have hj : ((cutList t t.opp x (line x.2)).out j).isSome := by
    have h : ((⟨0, x, id⟩ : Node).piece t t.opp (line x.2) j).isSome := by rw [hw']; rfl
    simpa only [Node.piece, Option.isSome_map] using h
  have hd := cutList_domains_disjoint Side.opp hc hk hj (fun he => hst (congrArg Prod.fst he))
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 hj
  have hP := (P468.cutList_entry hp).1
  have hP' := (P468.cutList_entry hp').1
  rw [P468.piece_region hv', P468.piece_region hw']
  refine disjoint_left.2 ?_
  rintro z ⟨a, ⟨u, hu, rfl⟩, ha⟩ ⟨b, ⟨u', hu', rfl⟩, hb⟩
  have hfin := (chart_fin (hP.2 .left).1
    (fun h => S13S1.pole_half (S13S1.sub_half hP h))).1 u hu
  have hfin' := (chart_fin (hP'.2 .left).1
    (fun h => S13S1.pole_half (S13S1.sub_half hP' h))).1 u' hu'
  have he : ((cutList s s.opp x (line x.2)).piece k).F (pt u) =
      ((cutList t t.opp x (line x.2)).piece j).F (pt u') := by
    rw [hfin, hfin']
    congr 1
    exact ha.trans hb.symm
  exact (disjoint_left.1 hd)
    ((Sk15.piece_geom hP).2.1.2.2.1.mapsTo (pt_mem.2 hu))
    (he ▸ (Sk15.piece_geom hP').2.1.2.2.1.mapsTo (pt_mem.2 hu'))

theorem cell_root_ancestor {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hv : cell s x σ = some v) :
    ∃ k u, bead s x [k] = some u ∧ v.region ⊆ u.region := by
  have hn := (P468.cell_entry hv).1
  obtain ⟨w, hw, hvw⟩ := P468.cell_bead_subset hv
  rw [← List.dropLast_append_getLast hn] at hw
  obtain ⟨u, hu, hwu⟩ := P468.bead_append_ancestor σ.dropLast [σ.getLast hn] hw
  exact ⟨_, u, hu, hvw.trans hwu⟩

/-- Every mark belongs to at most one cell of a good tree. -/
theorem address_unique {x : Duo}
    (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    {z : ℂ} {i j : Side × List ℕ} (hi : (x, z) ∈ At i.1 i.2)
    (hj : (x, z) ∈ At j.1 j.2) : i = j := by
  obtain ⟨v, hv, hz⟩ := hi
  obtain ⟨w, hw, hz'⟩ := hj
  have hs : i.1 = j.1 := by
    by_contra hn
    obtain ⟨k, u, hu, hvu⟩ := cell_root_ancestor hv
    obtain ⟨k', u', hu', hwu'⟩ := cell_root_ancestor hw
    have hc : S41.GoodCut 2 (x.1, line x.2) := by
      simpa [nodeLine] using (hg .left [] ⟨0, x, id⟩ rfl).cut
    exact disjoint_left.1 (root_beads_disjoint hc hu hu' hn) (hvu hz) (hwu' hz')
  apply Prod.ext hs
  exact P468.cell_address_unique (hg i.1) hv (hs ▸ hw) hz hz'

theorem at_in_half {p : MDuo} {s : Side} {σ : List ℕ} (hp : p ∈ At s σ) : p.2 ∈ H := by
  obtain ⟨v, hv, hz⟩ := hp
  exact (P468.cell_charted hv).region_subset hz

theorem reach_of_cover {p : MDuo}
    (hg : ∀ s σ v, bead s p.1 σ = some v → GoodNode s σ.length v)
    (hc : ∃ j : Side × List ℕ, p ∈ At j.1 j.2) :
    p.2 ∈ H ∧ ∃! j : Side × List ℕ, p ∈ At j.1 j.2 := by
  obtain ⟨j, hj⟩ := hc
  refine ⟨at_in_half hj, j, hj, fun i hi => ?_⟩
  exact address_unique hg hi hj

end CriticalFK.P607

#print axioms CriticalFK.P607.address_unique
#print axioms CriticalFK.P607.reach_of_cover
