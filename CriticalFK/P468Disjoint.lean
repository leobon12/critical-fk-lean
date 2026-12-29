import CriticalFK.P468Nodes
import MoT.Sk15JoinG

/-! P468: domains of distinct entries of one good cut are disjoint. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P468
open S44
open MoT.S13C0

theorem cutList_idx {s t : Side} {x : Duo} {c : Curve} {k : ℕ}
    (hk : ((cutList s t x c).out k).isSome) : (cutList s t x c).idx k = 0 := by
  obtain ⟨⟨l, h⟩, hh⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨l', h', cs, hr, _, _⟩ := (cutList_spec hk).1.1 k l h hh
  unfold S41.Cut.raw RawChain.single at hr
  split_ifs at hr with hi
  exact hi

/-- Complete the selected numbered lists by any valid list on an unused side. -/
theorem cutList_completion {t : Side} {x : Duo} {c : Curve}
    (hc : S41.GoodCut 2 (x.1, c)) :
    ∃ d : Side → CutData, S41.IsCut 2 (S41.Cut.raw (x.1, c)) d ∧
      ∀ s k, ((cutList s t x c).out k).isSome → d s = cutList s t x c := by
  obtain ⟨d₀, hd₀⟩ := hc.2.2.1
  let d : Side → CutData := fun s =>
    if H : ∃ k, ((cutList s t x c).out k).isSome then cutList s t x c else d₀ s
  refine ⟨d, fun s => ?_, fun s k hk => ?_⟩
  · dsimp [d]
    split_ifs with H
    · obtain ⟨k, hk⟩ := H
      exact (cutList_spec hk).1
    · exact hd₀ s
  · exact dite_eq_left ⟨k, hk⟩

theorem cutList_domain_unique {t : Side} {x : Duo} {c : Curve}
    (hc : S41.GoodCut 2 (x.1, c)) {s s' : Side} {k j : ℕ}
    (hk : ((cutList s t x c).out k).isSome)
    (hj : ((cutList s' t x c).out j).isSome)
    (he : ((cutList s t x c).piece k).U = ((cutList s' t x c).piece j).U) :
    (s, k) = (s', j) := by
  obtain ⟨d, hd, heq⟩ := cutList_completion (t := t) hc
  have ek := heq s k hk
  have ej := heq s' j hj
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hk
  have hP := (cutList_entry hp).1
  have hU := (Sk15.piece_geom hP).1
  have hsingle : S41.Cut.raw (x.1, c) 0 = some (0, x.1, fun _ => c) := by
    simp [S41.Cut.raw, RawChain.single]
  obtain ⟨q, _, hq⟩ := (hc.2.2.2 d hd).1 0 0 x.1 (fun _ => c) hsingle _ hU
  have hqk : (s, k) = q := hq _ (by
    dsimp only
    rw [ek]
    exact ⟨hk, cutList_idx hk, rfl⟩)
  have hqj : (s', j) = q := hq _ (by
    dsimp only
    rw [ej]
    exact ⟨hj, cutList_idx hj, he.symm⟩)
  exact hqk.trans hqj.symm

theorem cutList_domains_disjoint {t : Side} {x : Duo} {c : Curve}
    (hc : S41.GoodCut 2 (x.1, c)) {s s' : Side} {k j : ℕ}
    (hk : ((cutList s t x c).out k).isSome)
    (hj : ((cutList s' t x c).out j).isSome) (hne : (s, k) ≠ (s', j)) :
    Disjoint ((cutList s t x c).piece k).U ((cutList s' t x c).piece j).U := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 hj
  refine disjoint_left.2 fun z hz hz' => hne (cutList_domain_unique hc hk hj ?_)
  exact Sk15.comp_eq_of_mem (Sk15.piece_geom (cutList_entry hp).1).1
    (Sk15.piece_geom (cutList_entry hp').1).1 hz hz'

theorem piece_region {s t : Side} {c : Curve} {v w : Node} {k : ℕ}
    (hw : v.piece s t c k = some w) :
    w.region = localCoord v.chart ''
      (localCoord ((cutList s t v.duo c).piece k).F '' H) := by
  unfold Node.piece at hw
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hw
  rw [← image_comp]
  apply image_congr
  exact localCoord_comp_piece (cutList_entry hp).1 v.chart

theorem piece_region_subset {s t : Side} {c : Curve} {v w : Node} {k : ℕ}
    (hw : v.piece s t c k = some w) : w.region ⊆ v.region := by
  obtain ⟨p, hp, hc, _, _⟩ := piece_entry hw
  rintro z ⟨y, hy, rfl⟩
  refine ⟨localCoord p.F y, (S13S1.conf_piece hp).maps hy, ?_⟩
  rw [hc]
  exact (localCoord_comp_piece hp v.chart hy).symm

theorem Charted.pieces_disjoint {x : Duo} {v : Node} (hv : Charted x v)
    {t : Side} {c : Curve} (hc : S41.GoodCut 2 (v.duo.1, c))
    {s s' : Side} {k j : ℕ} {w w' : Node}
    (hw : v.piece s t c k = some w) (hw' : v.piece s' t c j = some w')
    (hne : (s, k) ≠ (s', j)) : Disjoint w.region w'.region := by
  have hk : ((cutList s t v.duo c).out k).isSome := by
    have hh : (v.piece s t c k).isSome := by rw [hw]; rfl
    simpa only [Node.piece, Option.isSome_map] using hh
  have hj : ((cutList s' t v.duo c).out j).isSome := by
    have hh : (v.piece s' t c j).isSome := by rw [hw']; rfl
    simpa only [Node.piece, Option.isSome_map] using hh
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 hj
  have hP := (cutList_entry hp).1
  have hP' := (cutList_entry hp').1
  have hd := cutList_domains_disjoint hc hk hj hne
  rw [piece_region hw, piece_region hw']
  refine disjoint_left.2 ?_
  rintro z ⟨y, ⟨a, ha, rfl⟩, he⟩ ⟨y', ⟨b, hb, rfl⟩, he'⟩
  have hy := (S13S1.conf_piece hP).maps ha
  have hy' := (S13S1.conf_piece hP').maps hb
  have hab := hv.conf.inj hy hy' (he.trans he'.symm)
  have hfin := (chart_fin (hP.2 .left).1
    (fun h => S13S1.pole_half (S13S1.sub_half hP h))).1 a ha
  have hfin' := (chart_fin (hP'.2 .left).1
    (fun h => S13S1.pole_half (S13S1.sub_half hP' h))).1 b hb
  have hae : ((cutList s t v.duo c).piece k).F (pt a) =
      ((cutList s' t v.duo c).piece j).F (pt b) := by
    rw [hfin, hfin', hab]
  exact (disjoint_left.1 hd)
    ((Sk15.piece_geom hP).2.1.2.2.1.mapsTo (pt_mem.2 ha))
    (hae ▸ (Sk15.piece_geom hP').2.1.2.2.1.mapsTo (pt_mem.2 hb))

end CriticalFK.P468

#print axioms CriticalFK.P468.Charted.pieces_disjoint
