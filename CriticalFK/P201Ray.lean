import CriticalFK.P201Mono
import CriticalFK.P201Line
import CriticalFK.P25Cover

/-! P201: charts which preserve the left boundary ray: the real function on this ray. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore shore_cases)
namespace CriticalFK.P201
open CriticalFK.P25

/-- A chart which preserves the left ray and moves the arguments towards it. -/
structure Lft (f : SphereMap) : Prop where
  gd : Gd f
  ray : MapsTo f (Side.left).physicalRay (Side.left).physicalRay
  arg : ∀ w ∈ H, w.arg ≤ (localCoord f w).arg

/-- The chart on the real line. -/
def rv (f : SphereMap) (a : ℝ) : ℝ := (value (f (realPt a))).re

theorem mem_rayL {x : ℝ} (h : x < 0) : realPt x ∈ (Side.left).physicalRay :=
  ⟨x, show (0 : ℝ) < -1 * x by linarith, rfl⟩

theorem rayL {z : Sph} (h : z ∈ (Side.left).physicalRay) : ∃ x : ℝ, x < 0 ∧ z = realPt x := by
  obtain ⟨x, hx, rfl⟩ := h
  have : (0 : ℝ) < -1 * x := hx
  exact ⟨x, by linarith, rfl⟩

theorem realPt_inj {x y : ℝ} (h : realPt x = realPt y) : x = y :=
  Complex.ofReal_injective (OnePoint.coe_injective h)

namespace Lft
variable {f g : SphereMap}

theorem id : Lft _root_.id := ⟨gd_id, mapsTo_id _, fun _ _ => le_rfl⟩

theorem comp (hf : Lft f) (hg : Lft g) : Lft (f ∘ g) :=
  ⟨hf.gd.comp hg.gd, hf.ray.comp hg.ray, fun w hw => by
    rw [comp_coord hg.gd hw]; exact (hg.arg w hw).trans (hf.arg _ (hg.gd.coe hw).1)⟩

theorem shore (hf : Lft f) : MapsTo f (shore .left) (shore .left) := fun _ hz =>
  closure_mono (show f '' (Side.left).physicalRay ⊆ (Side.left).physicalRay from image_subset_iff.2 hf.ray)
    ((hf.gd.cont.mono IGBlueprint.Lib.N5_3Fin.shore_subset).image_closure ⟨_, hz, rfl⟩)

theorem spec (hf : Lft f) {a : ℝ} (ha : a < 0) : f (realPt a) = realPt (rv f a) ∧ rv f a < 0 := by
  obtain ⟨x, hx, e⟩ := rayL (hf.ray (mem_rayL ha))
  have : rv f a = x := by
    unfold rv; rw [e]; exact Complex.ofReal_re x
  rw [this]; exact ⟨e, hx⟩

theorem lt (hf : Lft f) {a b : ℝ} (hab : a < b) (hb : b < 0) : rv f a < rv f b ∧ rv f a / rv f b ≤ a / b := by
  have ha := hab.trans hb
  obtain ⟨e1, h1⟩ := hf.spec ha
  obtain ⟨e2, h2⟩ := hf.spec hb
  rcases lt_trichotomy (rv f a) (rv f b) with h | h | h
  · exact ⟨h, (chart_ratio hf.gd hf.shore hf.arg ha hb e1 e2 h h2).2.1⟩
  · exfalso
    have hc : ∀ {x : ℝ}, x < 0 → realPt x ∈ closure half := fun hx =>
      IGBlueprint.Lib.N5_3Fin.shore_subset (mem_shoreL hx.le)
    exact hab.ne (realPt_inj (hf.gd.inj (hc ha) (hc hb) (by rw [e1, e2, h])))
  · exact absurd (chart_ratio hf.gd hf.shore hf.arg hb ha e2 e1 h h1).1 (not_lt.2 hab.le)

theorem cont (hf : Lft f) : ContinuousOn (rv f) (Iio 0) := fun a ha => by
  have h1 : ContinuousWithinAt (fun t : ℝ => f (realPt t)) (Iio 0) a :=
    (hf.gd.cont _ (IGBlueprint.Lib.N5_3Fin.shore_subset (mem_shoreL (le_of_lt ha)))).comp
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.continuousWithinAt
      fun t ht => IGBlueprint.Lib.N5_3Fin.shore_subset (mem_shoreL (le_of_lt ht))
  have h2 : f (realPt a) ≠ pole := by rw [(hf.spec ha).1]; exact OnePoint.coe_ne_infty _
  exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
    (ContinuousAt.comp_continuousWithinAt (g := value) (IGBlueprint.Lib.N4_5.continuousAt_value h2) h1)

theorem surj (hf : Lft f) {a b s : ℝ} (hab : a ≤ b) (hb : b < 0) (hs : s ∈ Icc (rv f a) (rv f b)) :
    ∃ t ∈ Icc a b, rv f t = s :=
  intermediate_value_Icc hab (hf.cont.mono fun _ ht => ht.2.trans_lt hb) hs

end Lft

/-- The children on the left side: they preserve the left ray, and the line does not meet the images of
this ray. -/
theorem kd_lft {l r : ℝ} {i : Ix} {c : Curve} (hi : c ∈ oks l r i) (hs : i.1 = .left) :
    Lft (kd l r i c) ∧ Disjoint (kd l r i c '' (Side.left).physicalRay) c.trace := by
  have hp := hi.1.1
  have hside : (pk l r i.1 i.2 c).side = .left := hi.1.2.1.trans hs
  have hb : (pk l r i.1 i.2 c).base = kd l r i c '' (Side.left).physicalRay := by
    rw [kd_eq hi]; unfold Pocket.base bank; rw [hside]
  have h1 := hp.2.2.2.2.2.1
  have h2 := hp.2.2.2.2.2.2.1
  rw [hb, hside] at h1
  rw [hb] at h2
  refine ⟨⟨kd_gd i c, fun z hz => h1 (mem_image_of_mem _ hz), fun w hw => ?_⟩, h2⟩
  have h3 := pocket_arg hp hw
  rw [kd_eq hi]
  rw [hside] at h3
  exact h3.1 rfl

end CriticalFK.P201
