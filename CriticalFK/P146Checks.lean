import CriticalFK.S07StatementsComplete

/-! Edge-case and readout checks for L5.4b. In particular, the total
continuous-map adapter must not be used to infer continuity or noncollapse. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P146
open S07

lemma closureMap_apply_of_continuousOn {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall 0 1)) (z : ClosedDisk) :
    closureMap f z = f z.val := by
  have hc : Continuous (fun z : ClosedDisk => f z.val) := continuousOn_iff_continuous_domRestrict.1 hf
  simp [closureMap, hc]

lemma closureMap_of_not_continuous {f : ℂ → ℂ}
    (hf : ¬ Continuous (fun z : ClosedDisk => f z.val)) : closureMap f = 0 := by
  simp [closureMap, hf]

lemma constant_not_noncollapsed (a : ℂ) : ¬ Noncollapsed (fun _ => a) := by
  intro h
  have h0 : (0 : ℂ) ∈ IGBlueprint.D := by simp [IGBlueprint.D]
  have hhalf : (1 / 2 : ℂ) ∈ IGBlueprint.D := by norm_num [IGBlueprint.D, Metric.mem_ball, dist_eq_norm]
  have he := h.2.2 h0 hhalf rfl
  norm_num at he

lemma absent_post_diameter (b : CriticalBranch) (t : ℝ≥0)
    (h : b.exploration.remaining t = none) : postDiameter b t = 0 := by
  simp [postDiameter, h]

lemma post_diameter_eq (b : CriticalBranch) (t : ℝ≥0) (c : S05.Component S05.D)
    (h : b.exploration.remaining t = some c) :
    postDiameter b t = Metric.ediam (c.chart '' Metric.closedBall (0 : ℂ) 1) := by
  simp [postDiameter, h]

lemma no_compact_window_at_lifetime (b : CriticalBranch) (H : ℝ≥0) (ε M : ℝ)
    (h : b.exploration.lifetime ≤ (H : ℝ≥0∞)) : ¬ compactWindow b H ε M := by
  intro hw
  exact (not_lt_of_ge h) hw.2.2.1

/-- Closure is tested on the actual sample, not on the law of raw records. -/
lemma goodSplit_closure_at {γ : ℝ} {z : ℝ × ℝ} (h : GoodSplit γ z) (t : ℝ≥0) :
    ∀ᵐ p ∂cutSampleLaw γ z,
      (∀ c, (cutReadout γ p).exploration.remaining t = some c →
        ContinuousOn c.chart (Metric.closedBall 0 1) ∧
          c.chart '' Metric.closedBall 0 1 = closure (c.chart '' IGBlueprint.D)) ∧
      (∀ j c, (cutReadout γ p).exploration.offspring j = some c →
        ContinuousOn c.chart (Metric.closedBall 0 1) ∧
          c.chart '' Metric.closedBall 0 1 = closure (c.chart '' IGBlueprint.D)) := by
  have ha : S05.AdmissibleStates (S05.pinchExplorationLaw γ z)
      (fun (_ : ℕ) (_ : S05.E) => t) := fun _ => Or.inl ⟨t, rfl⟩
  have hs := h.2.2.2.2.2.1 (fun (_ : ℕ) (_ : S05.E) => t) ha
  exact hs.mono fun _ hp => ⟨hp.1.1 0, hp.1.2.1⟩

/-- The prime target belongs to the closed physical post domain whenever
its chart has the closure identity; no boundary injectivity is used. -/
lemma target_mem_closure {c : S05.Component S05.D} {target : ℂ}
    (hc : c.chart '' Metric.closedBall (0 : ℂ) 1 = closure (c.chart '' IGBlueprint.D))
    (ht : c.target ∈ S04.boundaryCircle) (he : c.chart c.target = target) :
    target ∈ closure (c.chart '' IGBlueprint.D) := by
  rw [← hc, ← he]
  exact mem_image_of_mem _ (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_eq ht)

/-- At a fixed time the good-split assumptions give a genuine univalent
post map, not just continuity of the total adapter. -/
theorem goodSplit_post_noncollapsed {γ : ℝ} {z : ℝ × ℝ}
    (h : GoodSplit γ z) (t : ℝ≥0) :
    ∀ᵐ p ∂cutSampleLaw γ z, ∀ c,
      (cutReadout γ p).exploration.remaining t = some c → Noncollapsed c.chart := by
  filter_upwards [goodSplit_closure_at h t, h.2.2.2.2.2.2.2.2.1] with p hp hr
  intro c hc
  exact ⟨(hp.1 c hc).1, (hr.1 t c hc).1.1, (hr.1 t c hc).1.2.injOn⟩

/-- The target is in the closure of the post domain at each fixed time. -/
theorem goodSplit_post_target {γ : ℝ} {z : ℝ × ℝ}
    (h : GoodSplit γ z) (t : ℝ≥0) :
    ∀ᵐ p ∂cutSampleLaw γ z, ∀ c,
      (cutReadout γ p).exploration.remaining t = some c →
      (cutReadout γ p).parent.target ∈ closure (c.chart '' IGBlueprint.D) := by
  filter_upwards [goodSplit_closure_at h t, h.2.2.2.2.2.2.2.2.1] with p hp hr
  intro c hc
  have hd := hr.1 t c hc
  exact target_mem_closure (hp.1 c hc).2 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.1

#print axioms goodSplit_post_noncollapsed
#print axioms goodSplit_post_target

/-- The same facts hold jointly for an admissible countable family,
including completed length stopping jumps. -/
theorem goodSplit_admissible_posts {γ : ℝ} {z : ℝ × ℝ}
    (h : GoodSplit γ z) (S : ℕ → S05.E → ℝ≥0)
    (hS : S05.AdmissibleStates (S05.pinchExplorationLaw γ z) S) :
    ∀ᵐ p ∂cutSampleLaw γ z, ∀ n c,
      (cutReadout γ p).exploration.remaining (S n (cutReadout γ p).exploration) = some c →
      Noncollapsed c.chart ∧
        (cutReadout γ p).parent.target ∈ closure (c.chart '' IGBlueprint.D) := by
  filter_upwards [h.2.2.2.2.2.1 S hS, h.2.2.2.2.2.2.2.2.1] with p hp hr
  intro n c hc
  have hd := hr.1 (S n (cutReadout γ p).exploration) c hc
  have hb := hp.1.1 n c hc
  exact ⟨⟨hb.1, hd.1.1, hd.1.2.injOn⟩,
    target_mem_closure hb.2 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.1⟩

#print axioms goodSplit_admissible_posts

end CriticalFK.P146
