import CriticalFK.P29SphereTurn
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
open Set Topology Filter Metric IGBlueprint

namespace CriticalFK.P29
open S15

theorem dist_convexComb_left_le (a b s : Time) :
    dist (Icc.convexComb a b s) a ≤ dist b a := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, Icc.coe_convexComb]
  rw [show (1 - (s : ℝ)) * a + s * b - a = (s : ℝ) * ((b : ℝ) - a) by ring,
    abs_mul, abs_of_nonneg s.2.1]
  exact mul_le_of_le_one_left (abs_nonneg _) s.2.2

/-- Local orientation is locally constant along a family of sphere embeddings. -/
theorem sphereLocalTurn_locallyConstant (H : C(Time × ST2.Sphere, ST2.Sphere))
    (hi : ∀ t, Function.Injective (fun p => H (t, p))) (x v : ℂ) :
    IsLocallyConstant (fun t => SphereLocalTurn (fun p => H (t, p)) x v) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro a
  obtain ⟨b, hb⟩ := exists_turnChart (H (a, pt x))
  let G : Time × ℂ → ST2.Sphere := fun p => turnChart b (H (p.1, pt p.2))
  have hG : Continuous G := (turnChart b).continuous.comp
    (H.continuous.comp (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd)))
  have hO : IsOpen {p | G p ≠ pole} := isClosed_singleton.isOpen_compl.preimage hG
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.mp hO (a, x) hb
  filter_upwards [Metric.ball_mem_nhds a (half_pos hδ)] with t ht
  have ht' : dist t a < δ / 2 := ht
  have hfin : ∀ s z, z ∈ closedBall x (δ / 2) →
      G (Icc.convexComb a t s, z) ≠ pole := by
    intro s z hz
    apply hd
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_convexComb_left_le a t s).trans_lt (ht'.trans (half_lt_self hδ)),
      (mem_closedBall.mp hz).trans_lt (half_lt_self hδ)⟩
  let F : Time × ℂ → ℂ := fun p => (G (Icc.convexComb a t p.1, p.2)).elim 0 id
  have hGc : Continuous (fun p : Time × ℂ => G (Icc.convexComb a t p.1, p.2)) :=
    hG.comp (((Icc.continuous_convexComb a t).comp continuous_fst).prodMk continuous_snd)
  have hc : ContinuousOn F (univ ×ˢ closedBall x (δ / 2)) := fun p hp =>
    (ContinuousAt.comp (f := fun q : Time × ℂ => G (Icc.convexComb a t q.1, q.2))
      (x := p) (continuousAt_elim (hfin p.1 p.2 hp.2)) hGc.continuousAt).continuousWithinAt
  have hinj : ∀ s, InjOn (fun z => F (s, z)) (closedBall x (δ / 2)) := by
    intro s z hz w hw he
    have e := congrArg pt he
    change pt ((G _).elim 0 id) = pt ((G _).elim 0 id) at e
    rw [pt_elim (hfin s z hz), pt_elim (hfin s w hw)] at e
    exact OnePoint.coe_injective (hi _ ((turnChart b).injective e))
  have hx : x ∈ closedBall x (δ / 2) := mem_closedBall_self (half_pos hδ).le
  have hb' : turnChart b (H (t, pt x)) ≠ pole := by
    simpa only [G, Icc.convexComb_one] using hfin 1 x hx
  have hloc := localTurn_homotopy F x (half_pos hδ) hc hinj v
  have hloc' : LocalTurn (turnRead b (fun p => H (a, p))) x v ↔
      LocalTurn (turnRead b (fun p => H (t, p))) x v := by
    change LocalTurn (fun z => (turnChart b (H (a, pt z))).elim 0 id) x v ↔
      LocalTurn (fun z => (turnChart b (H (t, pt z))).elim 0 id) x v
    simpa only [F, G, Icc.convexComb_zero, Icc.convexComb_one] using hloc
  apply propext
  exact (sphereLocalTurn_iff (g := fun p => H (t, p))
    (H.continuous.comp (continuous_const.prodMk continuous_id)) b hb').trans
      (hloc'.symm.trans (sphereLocalTurn_iff (g := fun p => H (a, p))
        (H.continuous.comp (continuous_const.prodMk continuous_id)) b hb).symm)

/-- An isotopy from the identity preserves the positive turn of a small circle. -/
theorem positiveOrientation_localTurn (g : ST2.Sphere ≃ₜ ST2.Sphere)
    (ho : S16.PositiveOrientation g) {x : ℂ} (hx : g (pt x) ≠ pole) :
    LocalTurn (S16.planarVersion g) x (2 * Real.pi * Complex.I) := by
  obtain ⟨H, h0, h1, hh⟩ := ho
  have hi : ∀ t, Function.Injective (fun p => H (t, p)) := by
    intro t
    obtain ⟨e, he⟩ := hh t
    exact fun p q hpq => e.injective (by simpa only [he] using hpq)
  let L : LocallyConstant Time Prop :=
    ⟨fun t => SphereLocalTurn (fun p => H (t, p)) x (2 * Real.pi * Complex.I),
      sphereLocalTurn_locallyConstant H hi x _⟩
  have he := L.apply_eq_of_preconnectedSpace 0 1
  change SphereLocalTurn (fun p => H (0, p)) x (2 * Real.pi * Complex.I) =
    SphereLocalTurn (fun p => H (1, p)) x (2 * Real.pi * Complex.I) at he
  have hs0 : SphereLocalTurn (fun p => H (0, p)) x (2 * Real.pi * Complex.I) := by
    simp only [h0]
    refine ⟨false, OnePoint.coe_ne_infty x, ?_⟩
    exact localTurn_id x
  have hs1 : SphereLocalTurn (fun p => H (1, p)) x (2 * Real.pi * Complex.I) := he ▸ hs0
  simp only [h1] at hs1
  exact (sphereLocalTurn_iff g.continuous false hx).mp hs1

end CriticalFK.P29
