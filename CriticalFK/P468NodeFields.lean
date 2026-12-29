import CriticalFK.P468Nodes
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.PullAddCongr
import IGBlueprint.Lib.N50_2FinYTrf

/-! Both fields of a nested bead use its composed chart. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P468
open S44 IGBlueprint.Lib

def AuxCharted (x : Duo) (v : Node) : Prop :=
  v.duo.2 = pullAdd hWin (localCoord v.chart) (fun _ => 0) x.2

theorem pullAdd_comp_zero {U V W : Window} {f g : ℂ → ℂ}
    (hf : Conf f V U) (hg : Conf g W V) (h : Fld U) :
    pullAdd W g (fun _ => 0) (pullAdd V f (fun _ => 0) h) = pullAdd W (f ∘ g) (fun _ => 0) h := by
  simpa only [zero_add] using
    N4_6FieldCompose.pullAdd_comp (a := fun _ => (0 : ℝ)) (b := fun _ => (0 : ℝ))
      hf.diff hf.inj hf.maps continuousOn_const
      hg.diff hg.inj hg.maps continuousOn_const h

theorem AuxCharted.piece {x : Duo} {v w : Node} (hc : Charted x v) (ha : AuxCharted x v)
    {s t : Side} {c : Curve} {k : ℕ} (hw : v.piece s t c k = some w) :
    AuxCharted x w := by
  obtain ⟨p, hp, he, -, hf⟩ := piece_entry hw
  change w.duo.2 = _
  rw [hf, S41.psiIn, ha, pullAdd_comp_zero hc.conf (S13S1.conf_piece hp), he]
  exact PullAddCongr.pullAdd_congr (localCoord_comp_piece hp v.chart).symm 0 x.2

theorem bead_auxCharted (s : Side) (x : Duo) (σ : List ℕ) {v : Node}
    (hv : bead s x σ = some v) : AuxCharted x v := by
  induction σ generalizing v with
  | nil =>
      simp only [bead, Option.some.injEq] at hv
      subst v
      change x.2 = pullAdd hWin (fun z => z) (fun _ => 0) x.2
      rw [N50_2Fin.LowY.id_shift]
      rw [shift, Lib.N25_2.regular_zero, add_zero]
  | cons k σ ih =>
      obtain ⟨u, hu, huv⟩ := Option.bind_eq_some_iff.1 hv
      exact AuxCharted.piece (bead_charted s x σ hu) (ih hu) huv

theorem cell_auxCharted {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hv : cell s x σ = some v) : AuxCharted x v := by
  obtain ⟨-, u, k, hu, huv⟩ := cell_entry hv
  exact AuxCharted.piece (bead_charted s x σ hu) (bead_auxCharted s x σ hu) huv

end CriticalFK.P468

#print axioms CriticalFK.P468.cell_auxCharted
