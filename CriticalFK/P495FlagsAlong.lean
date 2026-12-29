import CriticalFK.P495CollarFlags
import CriticalFK.P495PairLimits

/-! P495: flag estimates are uniform over the moving boundary root. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem flags_tolerance_along {r : CutRecord} (hr : RecordGood r) (side : Bool)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {x : ℕ → FiniteMarked}
    {c : ℕ → P191.CutCode}
    (hnear : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) (recordPair r))
    (H : Sphere ≃ₜ Sphere) {S : Set Sphere} (hS : H '' closedDisc = S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ j in atTop, ∀ (u : ℝ) (t : ST1.Flag (x j).1.1) (e), CutDarts (x j) t (c j) e →
      ∀ (F : Frame (codeDisk (c j) side)) (G : Source (x j).1 ≃ₜ Sphere)
        (η : SourceLoop (x j).1 → ParametrizedLoop), Collar (x j) (c j) e side F G η →
        BoundaryNear δ F (sideDisk (recordPair r) side u) → FlagsNear δ ∅ F →
        ∀ v p q, (G.trans H) (ST1.flagInclusion _ v p) ∈ S →
          (G.trans H) (ST1.flagInclusion _ v q) ∈ S →
          dist ((G.trans H) (ST1.flagInclusion _ v p)) ((G.trans H) (ST1.flagInclusion _ v q)) < ε := by
  have hs : 0 < r.2.1.1.1 := hr.valid.1.1
  obtain ⟨a, ha, hm⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H.continuous) ε hε
  obtain ⟨β, hβ, hb⟩ := neighbor_label_near (hr.regular side) (show 0 < a / 8 by positivity)
  have hk := pair_perimeter_top hn hs hnear side
  have hi : Tendsto (fun j => 1 / ((codeDisk (c j) side).1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hk
  refine ⟨a / 8, by positivity, ?_⟩
  filter_upwards [hi.eventually (gt_mem_nhds hβ), hk.eventually (eventually_ge_atTop 1)]
    with j hj hkj u t e hcut F G η hc hbd hfl
  apply chart_flags_near H hS (fun z w hzw => hm hzw)
  intro v p q hp hq
  have hnb : ∀ (i : Fin ((c j).1.1 + (c j).1.2)) (m : ℕ), m ≤ 2 →
      dist (OnePoint.some ((sideDisk (recordPair r) side u).label
        (((ringSlot (c j) side i + (codeDisk (c j) side).1 - 1 + m) %
          (codeDisk (c j) side).1 : ℕ) / ((codeDisk (c j) side).1 : ℝ))) : Sphere)
        (OnePoint.some ((sideDisk (recordPair r) side u).label
          ((ringSlot (c j) side i : ℝ) / (codeDisk (c j) side).1))) < a / 8 := by
    intro i m hm
    rw [sideDisk_eq_reroot hs]
    exact hb u _ _ m (by omega) hm hj
  have hh := collar_flags_near hcut hc (by positivity) (by positivity) hbd hfl hnb v p q hp hq
  exact hh.trans (by linarith)

#print axioms flags_tolerance_along
end CriticalFK.P495
