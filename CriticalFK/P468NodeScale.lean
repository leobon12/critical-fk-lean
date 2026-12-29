import CriticalFK.P468ChartMatch
import CriticalFK.P282Chart

/-! The scale of an occupied canonical bead. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P468
open S44 P25 MoT.Anc MoT.S13V IGBlueprint.Lib

theorem piece_median {s t : Side} {c : Curve} {v w : Node} {k : ℕ}
    (hw : v.piece s t c k = some w) : S41.medianRadius 2 w.duo.1 = 1 := by
  unfold Node.piece at hw
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hw
  have hk : ((cutList s t v.duo c).out k).isSome := by rw [hp]; rfl
  have hh := ((cutList_spec hk).2 k hk).1
  simpa only [fieldAt, hp, Option.map_some, Option.getD_some] using hh

theorem piece_dil {s t : Side} {c : Curve} {v w : Node} {k : ℕ}
    (hc : S41.GoodCut 2 (v.duo.1, c)) (hw : v.piece s t c k = some w) :
    P282.Dil 2 w.duo.1 := by
  obtain ⟨p, hp, -, he, -⟩ := piece_entry hw
  rw [he]
  exact goodCut_any_piece_dil hc hp

theorem bead_median {s : Side} {x : Duo} {σ : List ℕ} (hσ : σ ≠ []) {v : Node}
    (hv : bead s x σ = some v) : S41.medianRadius 2 v.duo.1 = 1 := by
  cases σ with
  | nil => exact (hσ rfl).elim
  | cons k σ =>
      obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.1 hv
      exact piece_median hu

theorem bead_dil {s : Side} {x : Duo}
    (hg : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    {σ : List ℕ} (hσ : σ ≠ []) {v : Node} (hv : bead s x σ = some v) :
    P282.Dil 2 v.duo.1 := by
  cases σ with
  | nil => exact (hσ rfl).elim
  | cons k σ =>
      obtain ⟨u, hu, huv⟩ := Option.bind_eq_some_iff.1 hv
      exact piece_dil (hg σ u hu).cut huv

theorem GoodNode.mass {s : Side} {n : ℕ} {v : Node} (h : GoodNode s n v) :
    P282.Mass 2 v.duo.1 :=
  P282.mass_of le_rfl (h.lens .left).1 (h.lens .left).2 (h.lens .right).2

theorem gd_conf_half {F : SphereMap} (h : Gd F) : Conf (localCoord F) hWin hWin :=
  ⟨h.diff, h.injOn, fun _ hz => (h.coe hz).1⟩

theorem canonical_match_scale {x : Duo} {v : Node} {G : SphereMap} {a : ℝ}
    (hv : Charted x v) (hG : Gd G) (ha : 0 < a) (he : ChartMatch v.chart G a)
    (hd : P282.Dil 2 v.duo.1) (hm : P282.Mass 2 v.duo.1)
    (hn : S41.medianRadius 2 v.duo.1 = 1) :
    P282.Mass 2 (chg 2 hWin (localCoord G) x.1) ∧
      a = S41.medianRadius 2 (chg 2 hWin (localCoord G) x.1) := by
  have hh := hv.field.trans (he.quantum (gd_conf_half hG) ha x.1)
  rw [hh] at hd hm hn
  have hd' := dil_unrechart ha hd
  exact ⟨(mass_rechart hd' ha).1 hm, canonical_scale hd' ha hn⟩

theorem bead_match_scale {s : Side} {x : Duo}
    (hg : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    {σ : List ℕ} (hσ : σ ≠ []) {v : Node} (hv : bead s x σ = some v)
    {ν : Nd} {ω : Om} {a : ℝ} (ha : 0 < a)
    (he : ChartMatch v.chart (cuttingTree.ch ν ω) a) :
    Real.exp (nodeLogScale cuttingTree ν x.1 ω) = a⁻¹ := by
  obtain ⟨hm, hs⟩ := canonical_match_scale (bead_charted s x σ hv)
    (cuttingTree_ok.gd ν ω) ha he (bead_dil hg hσ hv) (GoodNode.mass (hg σ v hv)) (bead_median hσ hv)
  rw [nodeLogScale_mass hm, hs]
  rfl

end CriticalFK.P468

#print axioms CriticalFK.P468.bead_match_scale
