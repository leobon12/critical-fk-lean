import CriticalFK.P471Prefix
import CriticalFK.P229Tip
import CriticalFK.P155Same

/-! The prime end at the tip is determined by the common decreasing domains. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05

/-- The field of the parent is irrelevant to its remaining geometric domains. -/
theorem geometric_target (d : MarkedD) (g : Geometry) (s : ℝ≥0) :
    targetComponent d g s = targetComponent (S07.geometricMarks d.1.2 d.2) g s := by
  exact congrFun (congrFun (P155.s_target
    (S07.geometricMarks d.1.2 d.2).1.1 d.1.1) g) s

/-- Common domains, including arbitrarily close later domains, have the same source. -/
theorem source_eq_of_domains {d d' : MarkedD} {g g' : Geometry} {s t : ℝ≥0}
    (hd : P112.Marks d) (hd' : P112.Marks d') (hg : P106.Gen g) (hg' : P106.Gen g')
    (he : targetComponent d g s = targetComponent d' g' t)
    (hl : ∀ δ > (0 : ℝ≥0), ∃ u v, s ≤ u ∧ u < s + δ ∧ t < v ∧ v < t + δ ∧
      targetComponent d g u = targetComponent d' g' v) :
    (stateAt 2 d g s).source = (stateAt 2 d' g' t).source := by
  have key : ∀ ε > 0, ∃ z : ℂ,
      ‖z - (P100.state 2 d g s).1.2‖ < ε ∧
      ‖z - (P100.state 2 d' g' t).1.2‖ < ε := by
    intro ε hε
    obtain ⟨δ, hδ, h1⟩ := P229.source_limit hd hg s hε
    obtain ⟨δ', hδ', h2⟩ := P229.source_limit hd' hg' t hε
    obtain ⟨u, v, hu, hu', hv, hv', he'⟩ := hl (min δ δ') (lt_min hδ hδ')
    have hss : ¬ targetComponent d' g' t ⊆ targetComponent d' g' v := fun h =>
      hv.ne (P229.target_inj hd' hg' (h.antisymm (P229.target_anti hd' hg' hv.le)))
    obtain ⟨p, hp, hpn⟩ := not_subset.1 hss
    obtain ⟨z, hz, rfl⟩ := (P100.target_chart hd' hg' t).bij.surjOn hp
    rw [← P104.ball_eq] at hz
    refine ⟨z, h1 u hu (hu'.trans_le (by gcongr; exact min_le_left _ _)) z hz ?_,
      h2 v hv.le (hv'.trans_le (by gcongr; exact min_le_right _ _)) z hz hpn⟩
    rwa [he, he']
  choose z hz hz' using fun n : ℕ => key (1 / ((n : ℝ) + 1)) (by positivity)
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto z atTop (𝓝 (P100.state 2 d g s).1.2) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hz n).le) h0)
  have h2 : Tendsto z atTop (𝓝 (P100.state 2 d' g' t).1.2) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hz' n).le) h0)
  exact tendsto_nhds_unique h1 h2

/-- Interior times of a common prefix have the same source prime end. -/
theorem sources_along_domains {d d' : MarkedD} {g g' : Geometry}
    {φ : ℝ≥0 → ℝ≥0} {S : ℝ≥0}
    (hd : P112.Marks d) (hd' : P112.Marks d') (hg : P106.Gen g) (hg' : P106.Gen g')
    (hc : ContinuousOn φ (Icc 0 S)) (hm : StrictMonoOn φ (Icc 0 S))
    (he : ∀ r ≤ S, targetComponent d g r = targetComponent d' g' (φ r))
    {r : ℝ≥0} (hr : r < S) :
    (stateAt 2 d g r).source = (stateAt 2 d' g' (φ r)).source := by
  apply source_eq_of_domains hd hd' hg hg' (he r hr.le)
  intro δ hδ
  let u : ℕ → ℝ≥0 := fun n => r + (S - r) * (1 / ((n : ℝ≥0) + 1))
  have hpos : 0 < S - r := tsub_pos_of_lt hr
  have hu : ∀ n, r < u n ∧ u n ≤ S := by
    intro n
    refine ⟨lt_add_of_pos_right _ (mul_pos hpos (by positivity)), ?_⟩
    have h1 : (1 : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by simp)
    calc
      u n ≤ r + (S - r) * 1 := by dsimp only [u]; gcongr
      _ = S := by rw [mul_one, add_tsub_cancel_of_le hr.le]
  have ht : Tendsto u atTop (𝓝 r) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul (S - r))
  have hφ : Tendsto (fun n => φ (u n)) atTop (𝓝 (φ r)) :=
    (hc r ⟨zero_le, hr.le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun n => ⟨zero_le, (hu n).2⟩⟩)
  obtain ⟨n, hn, hn'⟩ := ((ht.eventually (gt_mem_nhds (lt_add_of_pos_right r hδ))).and
    (hφ.eventually (gt_mem_nhds (lt_add_of_pos_right (φ r) hδ)))).exists
  exact ⟨u n, φ (u n), (hu n).1.le, hn,
    hm ⟨zero_le, hr.le⟩ ⟨zero_le, (hu n).2⟩ (hu n).1, hn', he _ (hu n).2⟩

/-- A common geometric prefix carries the exact marked source, before its last time. -/
theorem sameUntil_sources {d d' : MarkedD} {g g' : Geometry} {s t : ℝ≥0}
    (hd : P112.Marks d) (hd' : P112.Marks d') (hx : d'.1.2 = d.1.2)
    (hg : P106.Gen g) (hg' : P106.Gen g')
    (h : S44.SameUntil d.1.2 d.2 d'.2 g g' s t)
    (hcol : targetCollar (targetComponent d g s) d'.2) :
    ∃ φ : ℝ≥0 → ℝ≥0, ContinuousOn φ (Icc 0 s) ∧ StrictMonoOn φ (Icc 0 s) ∧
      φ 0 = 0 ∧ φ s = t ∧ ∀ r < s,
        (stateAt 2 d g r).source = (stateAt 2 d' g' (φ r)).source := by
  rw [geometric_target] at hcol
  have hd'' : S44.GoodMarks d.1.2 d'.2 := hx ▸ hd'
  obtain ⟨φ, hc, hm, h0, hs, he⟩ := sameUntil_domains hd hd'' hg.tame hg'.tame h hcol
  refine ⟨φ, hc, hm, h0, hs, fun r hr => sources_along_domains hd hd' hg hg' hc hm ?_ hr⟩
  intro u hu
  rw [geometric_target d, geometric_target d', hx]
  exact he u hu

#print axioms source_eq_of_domains
#print axioms sameUntil_sources
end CriticalFK.P471
