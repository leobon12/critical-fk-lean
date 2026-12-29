import CriticalFK.S44DefsNest
import MoT.S13S1D

/-! P468: deterministic chart and field identities for the nested disks.
These facts use only occupied entries of the chosen lists. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P468
open S44
open MoT.S13C0

theorem cutList_spec {s t : Side} {x : Duo} {c : Curve} {k : ℕ}
    (hk : ((cutList s t x c).out k).isSome) :
    (cutList s t x c).Of 2 half (walls (sideOf s)) (S41.Cut.raw (x.1, c)) ∧
      Numbered t (cutList s t x c) := by
  by_cases h : ∃ d : CutData,
      d.Of 2 half (walls (sideOf s)) (S41.Cut.raw (x.1, c)) ∧ Numbered t d
  · simpa only [cutList, dite_eq_left h] using h.choose_spec
  · simp [cutList, h] at hk

theorem cutList_entry {s t : Side} {x : Duo} {c : Curve} {k : ℕ} {p : ℝ × HField}
    (hk : (cutList s t x c).out k = some p) :
    IsPiece half (walls (sideOf s) fun _ => c) ((cutList s t x c).piece k) ∧
      p.2 = chg 2 hWin (localCoord ((cutList s t x c).piece k).F) x.1 := by
  have hs := (cutList_spec (by rw [hk]; rfl)).1
  obtain ⟨l, h, cs, hr, hp, he⟩ := hs.1 k p.1 p.2 hk
  unfold S41.Cut.raw RawChain.single at hr
  split_ifs at hr with hi
  simp only [Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, rfl, rfl⟩ := hr
  exact ⟨hp, he⟩

theorem piece_entry {s t : Side} {c : Curve} {v w : Node} {k : ℕ}
    (hw : v.piece s t c k = some w) :
    ∃ p : Piece, IsPiece half (walls (sideOf s) fun _ => c) p ∧
      w.chart = v.chart ∘ p.F ∧
      w.duo.1 = chg 2 hWin (localCoord p.F) v.duo.1 ∧
      w.duo.2 = S41.psiIn p v.duo.2 := by
  unfold Node.piece at hw
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hw
  obtain ⟨hP, hF⟩ := cutList_entry hp
  exact ⟨_, hP, rfl, hF, rfl⟩

/-- The field at a node is the original field in its composed chart. -/
structure Charted (x : Duo) (v : Node) : Prop where
  maps : MapsTo v.chart half half
  conf : Conf (localCoord v.chart) hWin hWin
  field : v.duo.1 = chg 2 hWin (localCoord v.chart) x.1

theorem localCoord_comp_piece {A : Side → Curve} {p : Piece}
    (hp : IsPiece half A p) (F : SphereMap) :
    EqOn (localCoord (F ∘ p.F)) (localCoord F ∘ localCoord p.F) (points hWin) := by
  obtain ⟨he, _, _⟩ := chart_fin (hp.2 .left).1
    (fun h => S13S1.pole_half (S13S1.sub_half hp h))
  intro z hz
  show value (F (p.F (pt z))) = value (F (pt (localCoord p.F z)))
  rw [he z hz]

theorem Charted.piece {x : Duo} {v w : Node} (hv : Charted x v)
    {s t : Side} {c : Curve} {k : ℕ} (hw : v.piece s t c k = some w) :
    Charted x w := by
  obtain ⟨p, hp, hc, hf, _⟩ := piece_entry hw
  have hpc := S13S1.conf_piece hp
  have he := localCoord_comp_piece hp v.chart
  have hfcomp := hv.conf.comp hpc
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]
    exact hv.maps.comp (fun z hz => S13S1.sub_half hp ((hp.2 .left).1.1.1.2.2.1.mapsTo hz))
  · rw [hc]
    exact ⟨hfcomp.diff.congr he, hfcomp.inj.congr he.symm, hfcomp.maps.congr he.symm⟩
  · rw [hf, hv.field, chg_comp 2 hv.conf hpc, hc]
    exact chg_congr x.1 he.symm

theorem bead_charted (s : Side) (x : Duo) (σ : List ℕ) {v : Node}
    (hv : bead s x σ = some v) : Charted x v := by
  induction σ generalizing v with
  | nil =>
      simp only [bead, Option.some.injEq] at hv
      subst v
      refine ⟨fun _ hz => hz, ?_, ?_⟩
      · exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
      · exact (chg_id 2 x.1).symm
  | cons k σ ih =>
      obtain ⟨u, hu, huv⟩ := Option.bind_eq_some_iff.1 hv
      exact (ih hu).piece huv

theorem cell_entry {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hv : cell s x σ = some v) :
    σ ≠ [] ∧ ∃ u k, bead s x σ = some u ∧
      u.piece s s.opp (nodeLine s σ.length u.duo.2) k = some v := by
  unfold cell at hv
  split_ifs at hv with hσ
  obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.1 hv
  split_ifs at hv with hk
  exact ⟨hσ, u, Nat.find hk, hu, hv⟩

theorem cell_charted {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hv : cell s x σ = some v) : Charted x v := by
  obtain ⟨_, u, k, hu, huv⟩ := cell_entry hv
  exact (bead_charted s x σ hu).piece huv

theorem Charted.region_subset {x : Duo} {v : Node} (hv : Charted x v) :
    v.region ⊆ H := by
  rintro z ⟨w, hw, rfl⟩
  exact hv.conf.maps hw

theorem Charted.region_nonempty {x : Duo} {v : Node} (_ : Charted x v) :
    v.region.Nonempty := by
  exact ⟨localCoord v.chart Complex.I, Complex.I, show 0 < Complex.I.im by simp, rfl⟩

end CriticalFK.P468

#print axioms CriticalFK.P468.cell_charted
