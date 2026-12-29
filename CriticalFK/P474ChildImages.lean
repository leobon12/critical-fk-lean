import CriticalFK.P474ListChildren

/-! The boundary parametrization of an actual pinch child is determined by its
marked disk, chart, side, sign and perimeter. No boundary regularity is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05 S07

theorem offspring_prime {γ : ℝ} {d : MarkedD} {g : Geometry}
    {n : ℕ} {ch : PinchDisk S05.D}
    (hn : (pinchRun γ d g).offspring n = some ch) (q : ℝ) :
    ch.prime q = S04.boundaryLabel ch.disk.1.2.2 ch.disk.2
      ((if ch.side != ch.positive then q else -q) / ch.perimeter) := by
  change (rawCut γ d g n).map (pinchChild γ d g) = some ch at hn
  obtain ⟨ch₀, _, rfl⟩ := Option.map_eq_some_iff.1 hn
  rfl

theorem offspring_image_eq {γ δ : ℝ} {d e : MarkedD} {g h : Geometry}
    {n m : ℕ} {ch dh : PinchDisk S05.D}
    (hn : (pinchRun γ d g).offspring n = some ch)
    (hm : (pinchRun δ e h).offspring m = some dh)
    (hd : ch.disk = dh.disk) (hc : ch.chart = dh.chart)
    (hs : ch.side = dh.side) (hp : ch.positive = dh.positive)
    (hl : ch.perimeter = dh.perimeter) (q : ℝ) : ch.image q = dh.image q := by
  change ch.chart (ch.prime q) = dh.chart (dh.prime q)
  rw [offspring_prime hn, offspring_prime hm, hd, hc, hs, hp, hl]

/-- All boundary images match as soon as the side flags match. The other
payload equalities have already been obtained from the common geometric prefix. -/
theorem list_child_images (ht : S44.Q13_target) (htr : S44.Q13_transport)
    (h : S44.P5_3) (hm : S44.P5_3_mixed)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i j,
      let b := S44.branchInField (freshMarked w.2.1.1 (w.1 i)) c w.2.2
      let b' := S44.branchInField (freshMarked w.2.1.1 (w.1 j)) c w.2.2
      ∀ H : ℝ≥0, (H : ℝ≥0∞) < b.exploration.lifetime →
        Unseparated b b'.parent.target H → ∀ n ch dh,
        b.exploration.offspring n = some ch →
        b'.exploration.offspring n = some dh → ch.time ≤ H →
        ch.side = dh.side → ∀ q, ch.image q = dh.image q := by
  filter_upwards [list_children_closed ht htr h hm hz c μ hu] with w hw
  intro i j
  dsimp only
  intro H hH hU n ch dh hn hd htime hside q
  obtain ⟨ch', hn', _, hc, hdk, _, hl, hp⟩ := hw i j H hH hU n ch hn htime
  have he : ch' = dh := Option.some.inj (hn'.symm.trans hd)
  subst ch'
  exact offspring_image_eq hn hd hdk.symm hc.symm hside hp.symm hl.symm q

end CriticalFK.P474
