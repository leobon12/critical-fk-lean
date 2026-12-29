import CriticalFK.P124Chain
import CriticalFK.P124Ext
import AllChargeCovariance.PlaneExists
import IGBlueprint.Fields

/-! P124, part 4. A field on `U` is good for the local functional `G` if near every point of `U` the
functional reads the internal metrics of one length metric of the plane. The metric `met G k` glued
from all these local metrics. Deterministic. -/

noncomputable section
open Set Filter Topology MeasureTheory LQGMetric PositiveQMetric IGBlueprint
open scoped ENNReal
open AllChargeCovariance AllChargeCovariance.Plane
namespace CriticalFK.P124

/-- The local functionals. -/
abbrev LocalFun := ∀ U : Window, Fld U → ℂ → ℂ → ℝ≥0∞

variable {G : LocalFun} {U V : Window} {k : Fld U}

/-- On the ball the functional reads the metric `M`. -/
structure Wit (G : LocalFun) {U : Window} (k : Fld U) where
  c : ℂ
  ρ : ℝ
  M : ContMetric
  sub : Metric.ball c ρ ⊆ points U
  len : M.IsLength
  read : ∀ W : Window, points W ⊆ Metric.ball c ρ → ∀ x y, G W (restrictField W k) x y = M.internal (points W) x y

namespace Wit
def ball (w : Wit G k) : Set ℂ := Metric.ball w.c w.ρ
theorem isOpen_ball (w : Wit G k) : IsOpen w.ball := Metric.isOpen_ball
end Wit

def Good (G : LocalFun) {U : Window} (k : Fld U) : Prop := ∀ z ∈ points U, ∃ w : Wit G k, z ∈ w.ball

/-- The glued metric, on all of the plane (`∞` off `U`). -/
def met (G : LocalFun) {U : Window} (k : Fld U) (x y : ℂ) : ℝ≥0∞ :=
  glue (fun w : Wit G k => intDist (toExt w.M) w.ball) x y

theorem Wit.agree (w w' : Wit G k) {S : Set ℂ} (h : S ⊆ w.ball ∩ w'.ball) (x y : ℂ) :
    intDist (toExt w.M) S x y = intDist (toExt w'.M) S x y := by
  let W : Window := ⟨w.ball ∩ w'.ball, w.isOpen_ball.inter w'.isOpen_ball⟩
  refine intDist_congr_subset (S := points W) h (fun x _ y _ => ?_) x y
  rw [← internal_eq, ← internal_eq, ← w.read W inter_subset_left, ← w'.read W inter_subset_right]

theorem Good.data (H : Good G k) :
    GlueData (points U) (fun w : Wit G k => w.ball) (fun w => w.ball) fun w => toExt w.M where
  isOpen w := w.isOpen_ball
  sub _ := subset_rfl
  subU w := w.sub
  cover z hz := mem_iUnion.2 (H z hz)
  cont w := continuous_val_toExt w.M
  compat w w' := w.agree w' subset_rfl

theorem Good.glue_eq (H : Good G k) (x y : points U) : met G k x y = H.data.glueMet (x, y) := rfl

/-- **Near a point the glued metric is the local one.** -/
theorem Good.eventually (H : Good G k) (w : Wit G k) {x : ℂ} (hx : x ∈ w.ball) :
    ∀ᶠ z in 𝓝 x, met G k x z = ENNReal.ofReal (w.M.1 (x, z)) := by
  obtain ⟨h1, h2⟩ := eventually_internal w.M w.len w.isOpen_ball hx
  obtain ⟨δ, hδ, h3⟩ := H.data.key w hx one_pos
  have h4 : ∀ z, met G k x z ≤ w.M.internal w.ball x z := fun z => by
    rw [internal_eq]; exact glue_le (fun w : Wit G k => intDist (toExt w.M) w.ball) w x z
  filter_upwards [h1, h2.eventually (gt_mem_nhds hδ)] with z hz hz'
  refine le_antisymm ((h4 z).trans hz.le) ?_
  rw [← hz, internal_eq]
  exact (h3 z ((h4 z).trans_lt hz')).2

theorem Good.tendsto (H : Good G k) {x : ℂ} (hx : x ∈ points U) : Tendsto (met G k x) (𝓝 x) (𝓝 0) := by
  obtain ⟨w, hw⟩ := H x hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (eventually_internal w.M w.len w.isOpen_ball hw).2 (fun _ => bot_le) fun z => ?_
  show met G k x z ≤ _
  rw [internal_eq]
  exact glue_le (fun w : Wit G k => intDist (toExt w.M) w.ball) w x z

theorem met_tri : Tri (met G k) := by
  have h := glue_tri (fun w : Wit G k => intDist (toExt w.M) w.ball)
  exact h

theorem met_comm (x y : ℂ) : met G k x y = met G k y x := by
  have h := glue_comm (M := fun w : Wit G k => intDist (toExt w.M) w.ball)
    (fun w a b => intDist_comm (toExt w.M) w.ball a b) x y
  exact h

/-- A Euclidean path is a curve for the glued metric. -/
theorem Good.isCurve (H : Good G k) {p : ℝ → ℂ} (hc : ContinuousOn p (Icc 0 1))
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ points U) : H.data.glueMet.IsCurve (lift p hp) 0 1 := by
  refine ⟨zero_le_one, fun t ht => tendsto_iff_edist_tendsto_0.2 ?_⟩
  have h1 : Tendsto (fun s => met G k (p t) (p s)) (𝓝[Icc 0 1] t) (𝓝 0) := (H.tendsto (hp t ht)).comp (hc t ht)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [edist_comm]
  show _ = met G k (lift p hp t) (lift p hp s)
  rw [lift_val hp ht, lift_val hp hs]

/-- **The glued metric has the properties of clause 2.** -/
theorem Good.interior (H : Good G k) (hU : IsConnected (points U)) : S06.InteriorMetric (points U) (met G k) := by
  have hself : ∀ x ∈ points U, met G k x x = 0 := fun x hx => H.data.glue_zero hx
  have hfin : ∀ x ∈ points U, ∀ y ∈ points U, met G k x y < ∞ := by
    intro x hx
    have h1 : ∀ z ∈ points U, ∀ᶠ u in 𝓝 z, met G k z u < ∞ := fun z hz =>
      (H.tendsto hz).eventually (gt_mem_nhds ENNReal.zero_lt_top)
    refine fun y hy => hU.isPreconnected.induction₂' (fun x y => met G k x y < ∞) (fun z hz => ?_)
      (fun a b c _ _ _ h h' => (met_tri a b c).trans_lt (ENNReal.add_lt_top.2 ⟨h, h'⟩)) hx hy
    refine (h1 z hz).filter_mono nhdsWithin_le_nhds |>.mono fun u hu => ⟨hu, ?_⟩
    rw [met_comm]; exact hu
  refine ⟨hself, fun x hx y hy => ⟨hfin x hx y hy, H.data.glue_eq_zero hx, fun h => h ▸ hself x hx⟩,
    fun x _ y _ => met_comm x y, fun x _ y _ z _ => met_tri x y z, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine (ENNReal.tendsto_nhds (hfin x hx y hy).ne).2 fun ε hε => ?_
    have h2 := ENNReal.half_pos hε.ne'
    have h3 := ((H.tendsto hx).eventually (gt_mem_nhds h2)).prod_nhds ((H.tendsto hy).eventually (gt_mem_nhds h2))
    refine h3.filter_mono nhdsWithin_le_nhds |>.mono fun p hp => ⟨tsub_le_iff_right.2 ?_, ?_⟩
    · calc met G k x y ≤ met G k x p.1 + (met G k p.1 p.2 + met G k p.2 y) :=
            (met_tri _ _ _).trans (add_le_add le_rfl (met_tri _ _ _))
        _ ≤ ε / 2 + (met G k p.1 p.2 + ε / 2) :=
            add_le_add hp.1.le (add_le_add le_rfl (by rw [met_comm]; exact hp.2.le))
        _ = met G k p.1 p.2 + (ε / 2 + ε / 2) := by ring
        _ = _ := by rw [ENNReal.add_halves]
    · calc met G k p.1 p.2 ≤ met G k p.1 x + (met G k x y + met G k y p.2) :=
            (met_tri _ _ _).trans (add_le_add le_rfl (met_tri _ _ _))
        _ ≤ ε / 2 + (met G k x y + ε / 2) :=
            add_le_add (by rw [met_comm]; exact hp.1.le) (add_le_add le_rfl hp.2.le)
        _ = met G k x y + (ε / 2 + ε / 2) := by ring
        _ = _ := by rw [ENNReal.add_halves]
  · intro x hx ε hε
    obtain ⟨w, hw⟩ := H x hx
    obtain ⟨δ, hδ, h⟩ := H.data.key w hw (half_pos hε)
    refine ⟨(min δ 1).toReal, ENNReal.toReal_pos (lt_min hδ one_pos).ne' (by simp), fun y _ hy => ?_⟩
    rw [ENNReal.ofReal_toReal (by simp)] at hy
    have := (h y (hy.trans_le (min_le_left _ _))).1
    rw [dist_comm]; linarith
  · intro x hx y hy
    apply le_antisymm
    · refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => ?_
      rw [length_eq_len H.data.glueMet H.glue_eq p.2, H.glue_eq ⟨x, hx⟩ ⟨y, hy⟩]
      have h2 := H.data.glueMet.le_len (lift p.1 p.2) zero_le_one
      have e0 : lift p.1 p.2 0 = ⟨x, hx⟩ := Subtype.ext ((lift_val p.2 (by simp)).trans h0)
      have e1 : lift p.1 p.2 1 = ⟨y, hy⟩ := Subtype.ext ((lift_val p.2 (by simp)).trans h1)
      rwa [e0, e1] at h2
    · have h3 := intDist_univ H.data.isLength_glueMet ⟨x, hx⟩ ⟨y, hy⟩
      rw [H.glue_eq ⟨x, hx⟩ ⟨y, hy⟩, ← h3]
      refine le_intDist _ fun P hP _ h0 h1 _ => ?_
      have hc : ContinuousOn (fun t => (P t : ℂ)) (Icc 0 1) :=
        (continuous_subtype_val.comp H.data.continuous_val_glueMet).comp_continuousOn hP.2
      let q : C(ℝ, ℂ) := ⟨fun t => (P (projIcc 0 1 zero_le_one t) : ℂ),
        (continuousOn_iff_continuous_domRestrict.1 hc).comp (continuous_projIcc (h := zero_le_one))⟩
      have hq : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ points U := fun t _ => (P _).2
      have e : ∀ t ∈ Icc (0 : ℝ) 1, lift q hq t = P t := fun t ht => Subtype.ext (by
        rw [lift_val hq ht]; show ((P (projIcc 0 1 zero_le_one t) : points U) : ℂ) = _; rw [projIcc_of_mem _ ht])
      refine iInf_le_of_le ⟨q, hq⟩ <| iInf_le_of_le ?_ <| iInf_le_of_le ?_ ?_
      · have e0 := (lift_val hq (left_mem_Icc.2 zero_le_one)).symm.trans (congrArg Subtype.val ((e 0 (by simp)).trans h0))
        exact e0
      · have e1 := (lift_val hq (right_mem_Icc.2 zero_le_one)).symm.trans (congrArg Subtype.val ((e 1 (by simp)).trans h1))
        exact e1
      · rw [length_eq_len H.data.glueMet H.glue_eq hq]
        exact le_of_eq (eVariationOn.congr fun t ht => congrArg _ (e t ht))

end CriticalFK.P124
