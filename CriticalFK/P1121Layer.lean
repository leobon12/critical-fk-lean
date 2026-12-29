import CriticalFK.P1121Chart
import CriticalFK.P1121Cells

/-! One layer through the chart: the layer of the pulled window is the pulled layer, for every
bounded disk whose boundary avoids the puncture. The event is jointly measurable. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Bornology
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical
namespace CriticalFK.P1121
open S10

variable (p q : ℂ)

/-- The field of `W` in the pulled window. -/
def fl (W : Window) (k : Fld W) : Fld (pull p q W) :=
  distPullback (pull_bij p q W) (restrictField (P201.pn W q) k)

def src (W : Window) (c : ℝ) (k : Fld W) : Layer := P38.rootLayer (pull p q W) c (fl p q W k)

def tgt (W : Window) (A : Layer) : Layer :=
  P38.conformalPullLayer (pull p q W) (P201.pn W q) (g p q) A

/-- Two layers with one trace and the same labels of the cells. -/
def Same (U : Window) (B A : Layer) : Prop :=
  B.trace = A.trace ∧ ∀ i, CellIndex U A i → B.label i = A.label i

def Ok (W : Window) (c : ℝ) (k : Fld W) : Prop :=
  q ∉ frontier (points W) → Same (pull p q W) (src p q W c k) (tgt p q W (P38.rootLayer W c k))

theorem gap_pos : 0 < 2 * heightGap := by unfold heightGap; positivity

variable {p q}

theorem tr_same (hr : ∀ n, rationalPoint n ≠ q) {W : Window} (hW : S43.BoundedDisk W) (hq : q ∈ W)
    (A : Layer) : Same (pull p q W)
      (P201.tr W (pull p q W) (P201.pn W q) (pull p q W) (f p q) (g p q) A) (tgt p q W A) := by
  have P := punct p q hW hq hr
  have ht : (P201.tr W (pull p q W) (P201.pn W q) (pull p q W) (f p q) (g p q) A).trace =
      (tgt p q W A).trace := by
    show closure _ ∪ frontier _ = frontier _ ∪ closure _
    rw [union_comm]
    congr 2
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
      refine ⟨P.hf.2.mapsTo hw0, ?_⟩
      show g p q (f p q w) ∈ A.trace
      rwa [g_f p q hw0.2]
    · rintro ⟨hz, hz'⟩
      exact ⟨g p q z, ⟨hz', P.hg.2.mapsTo hz⟩, P.fg z hz⟩
  refine ⟨ht, fun i hi => ?_⟩
  have h1 : rationalPoint i ∈ pull p q W := hi.1.1
  have h2 : g p q (rationalPoint i) ∈ P201.off W A := by
    have := (P38.conformalPullLayer_off (pull_bij p q W) A).subset hi.1
    exact ⟨this.2.1.1, this.2.2⟩
  show (if rationalPoint i ∈ pull p q W then layerMean W A (g p q (rationalPoint i)) else 0) =
    A.label (P201.ix (P201.off (P201.pn W q) A) (g p q (rationalPoint i)))
  rw [ite_eq_left h1, P201.layerMean_eq, ite_eq_left h2, off_pn,
    ix_pn hr h2 (g_ne p q (ne_of_pull p q h1))]

theorem fresh_in (h : S43.U6_1a) (hr : ∀ n, rationalPoint n ≠ q) {W : Window}
    (hW : S43.BoundedDisk W) (hq : q ∈ W) (c : ℝ) :
    ∀ᵐ k ∂gffLaw W (fun _ => c),
      Same (pull p q W) (src p q W c k) (tgt p q W (P38.rootLayer W c k)) := by
  have P := punct p q hW hq hr
  have hU := pull_dirichlet p q hW hq hr
  have hg := gap_pos
  have hF := P38.rootLayer_map h.1 hW c
  have h1 := P201.coup_toU P hU hF.2 (P201.point_null P.dir hg hg hF.2 P.qD)
  have h2 := (h.2.1 _ hU c _ _ hg hg (by linarith)).2 _ h1
  have hm : Measurable fun x : Fld W × Layer => (P201.rf P x.1,
      P201.tr W (pull p q W) (P201.pn W q) (pull p q W) (f p q) (g p q) x.2) :=
    ((P201.meas_rf P).comp measurable_fst).prodMk ((P201.meas_tr P.toU).comp measurable_snd)
  have h3 := ae_of_ae_map (measurable_id.prodMk hF.1).aemeasurable (ae_of_ae_map hm.aemeasurable h2)
  filter_upwards [h3] with k hk
  have hs := tr_same (p := p) hr hW hq (P38.rootLayer W c k)
  refine ⟨hk.1.symm.trans hs.1, fun i hi => ?_⟩
  exact (hk.2 i ((P38.cellIndex_of_trace_eq _ hs.1 i).2 hi)).symm.trans (hs.2 i hi)

theorem fresh_out_aux (h : S43.U6_1a) {U V W : Window} (e : V = W) (hU : S43.BoundedDisk U)
    (hW : S43.BoundedDisk W) (F : Sph ≃ₜ Sph) (hF : IsUniformization F (onSphere U) (onSphere W))
    (hb : IsConformalBijection (localCoord F) U V) (c : ℝ) :
    ∀ᵐ k ∂gffLaw W (fun _ => c), Same U (P38.rootLayer U c (distPullback hb (restrictField V k)))
      (P38.conformalPullLayer U V (localCoord F) (P38.rootLayer W c k)) := by
  subst e
  have hg := gap_pos
  filter_upwards [P38.s43_twoValued_conformal h hU hW F hF c _ _ hg hg (by linarith)] with k hk
  rw [P202.restrict_self]
  exact hk

theorem fresh (h : S43.U6_1a) (hr : ∀ n, rationalPoint n ≠ q) (W : Window)
    (hW : S43.BoundedDisk W) (c : ℝ) : ∀ᵐ k ∂gffLaw W (fun _ => c), Ok p q W c k := by
  by_cases hq : q ∈ W
  · exact (fresh_in h hr hW hq c).mono fun k hk _ => hk
  by_cases hf : q ∈ frontier (points W)
  · exact ae_of_all _ fun k h => (h hf).elim
  have hc : q ∉ closure (points W) := by
    rw [closure_eq_self_union_frontier]; exact fun h => h.elim hq hf
  exact (fresh_out_aux h (pn_eq q hq) (pull_disk p q hW hc) hW (M p q) (pull_unif p q hW hc)
    (pull_bij p q W) c).mono fun k hk _ => hk

end CriticalFK.P1121
