import CriticalFK.P228Avoid
import CriticalFK.P149ChildSeparation
import CriticalFK.S11DefsReadouts
import MoT.S05M3J

/-! U6.birthAttachments, returns: two branches with the same source which are not yet
separated when the first one cuts a child have the same child, root and prefix. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P228
open S07 S11

open InteractingSLE.WangWu LQGMetric.JordanMap in
/-- A bounded connected open set whose frontier is a Jordan curve is its inside. -/
theorem inside_of_frontier {V J : Set ℂ} (hJ : IsJordanCurve J) (hV : IsOpen V)
    (hb : Bornology.IsBounded V) (hc : IsConnected V) (hf : frontier V = J) : V = jordanIn J := by
  have hdis : Disjoint V J := by
    rw [← hf]; exact disjoint_iff_inter_eq_empty.2 hV.inter_frontier_eq
  have key : ∀ {A : Set ℂ}, IsPreconnected A → Disjoint A J → (A ∩ V).Nonempty → A ⊆ V :=
    fun hA hd hn => IGBlueprint.Lib.N29_8Lens.sub_of_frontier hA hn (hf ▸ hd)
  obtain ⟨w, hw⟩ := hc.nonempty
  have hin : V ⊆ jordanIn J := by
    rcases IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ hc.isPreconnected hdis with h | h
    · exact h
    · exact absurd (hb.subset (key (isPreconnected_jordanOut hJ)
        (disjoint_left.2 fun z hz => hz.1) ⟨w, h hw, hw⟩)) (JordanSides hJ).2.2.2.2.2.2.1
  exact Subset.antisymm hin (key (isPreconnected_jordanIn hJ)
    (disjoint_left.2 fun z hz => hz.1) ⟨w, hin hw, hw⟩)

variable {p p' : CutSample}

/-- The boundary of a child is a Jordan curve, and the child is its inside. -/
theorem child_jordan (hg : Good p) {k : ℕ} {c : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c) :
    LQGMetric.JordanMap.IsJordanCurve (c.image '' Icc 0 c.perimeter) ∧
      c.chart '' IGBlueprint.D =
        InteractingSLE.WangWu.jordanIn (c.image '' Icc 0 c.perimeter) := by
  obtain ⟨hC, y, hy, -, ν, ε, hper, H, hprime⟩ := child_spec hg hk
  have hnc : Noncollapsed c.chart := ⟨hC.cont, hC.diff, hC.bij.injOn⟩
  have hJ := (hg.jumps k c hk).1
  have hm : ∀ q, c.prime q ∈ S04.boundaryCircle := fun q => by
    rw [hprime]; exact P91.label_mem _ hy _
  -- the labels cover the circle
  have hcov : ∀ z ∈ S04.boundaryCircle, ∃ q ∈ Icc 0 c.perimeter, c.prime q = z := by
    intro z hz'
    set τ := P91.cdf ν c.perimeter y (S04.turn y z)
    have hτ : τ ∈ Icc (0 : ℝ) 1 := P91.cdf_mem hper H ⟨(P91.turn_mem y z).1, (P91.turn_mem y z).2.le⟩
    have hl : S04.boundaryLabel ν y τ = z := P91.label_cdf_turn hper H hy hz'
    cases ε with
    | true =>
      refine ⟨τ * c.perimeter, ⟨mul_nonneg hτ.1 hper.le, by nlinarith [hτ.2]⟩, ?_⟩
      rw [hprime]; simp only [ite_true]
      rw [mul_div_cancel_right₀ _ hper.ne', hl]
    | false =>
      refine ⟨(1 - τ) * c.perimeter, ⟨mul_nonneg (by linarith [hτ.2]) hper.le, by nlinarith [hτ.1]⟩, ?_⟩
      rw [hprime]
      have : (if false = true then (1 - τ) * c.perimeter else -((1 - τ) * c.perimeter)) / c.perimeter
          = τ - 1 := by
        simp only [Bool.false_eq_true, ite_false]; field_simp; ring
      rw [this, ← P91.label_add_one, sub_add_cancel, hl]
  have hends : c.prime c.perimeter = c.prime 0 := by
    rw [hprime, hprime]
    cases ε
    · simp only [Bool.false_eq_true, ite_false, neg_zero, zero_div]
      rw [neg_div, div_self hper.ne', ← P91.label_add_one, neg_add_cancel]
    · simp only [ite_true, zero_div]
      rw [div_self hper.ne', ← P91.label_add_one ν y 0, zero_add]
  have hcov' : ∀ z ∈ S04.boundaryCircle, ∃ q ∈ Ico 0 c.perimeter, c.prime q = z := by
    intro z hz
    obtain ⟨q, hq, e⟩ := hcov z hz
    rcases eq_or_lt_of_le hq.2 with h | h
    · exact ⟨0, ⟨le_rfl, hper⟩, by rw [← hends, ← h, e]⟩
    · exact ⟨q, ⟨hq.1, h⟩, e⟩
  have hs : ∀ z : ℂ, z ∈ Metric.sphere (0 : ℂ) 1 ↔ z ∈ S04.boundaryCircle := fun z =>
    mem_sphere_zero_iff_norm
  have himg : c.chart '' Metric.sphere 0 1 = c.image '' Icc 0 c.perimeter := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hcov z ((hs z).1 hz)
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, -, rfl⟩
      exact ⟨_, (hs _).2 (hm q), rfl⟩
  have hjc : LQGMetric.JordanMap.IsJordanCurve (c.image '' Icc 0 c.perimeter) := by
    refine ⟨c.chart, ?_, ?_, ?_⟩
    · exact hC.cont.mono Metric.sphere_subset_closedBall
    · intro z hz w hw e
      obtain ⟨q, hq, rfl⟩ := hcov' z ((hs z).1 hz)
      obtain ⟨r, hr, rfl⟩ := hcov' w ((hs w).1 hw)
      rw [hJ.2.2.2 hq hr e]
    · exact himg
  refine ⟨hjc, ?_⟩
  have hin := (P149.offspring_inside_parent hk hnc).1
  have ho : IsOpen (c.chart '' IGBlueprint.D) := (P149.noncollapsed_cht hnc).uo
  refine inside_of_frontier hjc ho (Metric.isBounded_ball.subset hin) ?_ ?_
  · exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩).image _
      (hC.cont.mono Metric.ball_subset_closedBall)
  · rw [frontier, ho.interior_eq, closure_child hg hk, union_sdiff_left]
    refine sdiff_eq_left.2 (disjoint_left.2 ?_)
    rintro _ ⟨q, -, rfl⟩
    exact P149.offspring_image_off_child hg.marks hg.tame hg.start hk hk hnc hnc q

/-- Two children with the same boundary points are the same domain. -/
theorem same_domain (hg : Good p) (hg' : Good p') {k k' : ℕ} {c c' : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c)
    (hk' : (cutReadout 2 p').exploration.offspring k' = some c')
    (h : c.image '' Icc 0 c.perimeter = c'.image '' Icc 0 c'.perimeter) :
    c.chart '' IGBlueprint.D = c'.chart '' IGBlueprint.D := by
  rw [(child_jordan hg hk).2, (child_jordan hg' hk').2, h]

/-- Children of one branch with the same domain are the same. -/
theorem same_child (hg : Good p) {k k' : ℕ} {c c' : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c)
    (hk' : (cutReadout 2 p).exploration.offspring k' = some c')
    (h : c.chart '' IGBlueprint.D = c'.chart '' IGBlueprint.D) : c = c' := by
  have hC := (child_spec hg hk).1
  have hC' := (child_spec hg hk').1
  by_cases e : k = k'
  · subst e; exact Option.some.inj (hk.symm.trans hk')
  · have := P149.offspring_interior_disjoint hk hk' ⟨hC.cont, hC.diff, hC.bij.injOn⟩
      ⟨hC'.cont, hC'.diff, hC'.bij.injOn⟩ e
    rw [← h, disjoint_self] at this
    have h0 : c.chart 0 ∈ c.chart '' IGBlueprint.D := ⟨0, Metric.mem_ball_self one_pos, rfl⟩
    rw [this] at h0; exact absurd h0 (notMem_empty _)

lemma segment_congr {b d : CriticalBranch} (f : ℂ → IGBlueprint.Sph) {t : ℝ≥0}
    (h : ∀ s ≤ t, b.exploration.geometry.trunk s = d.exploration.geometry.trunk s) :
    branchSegment b f 0 t = branchSegment d f 0 t := by
  unfold branchSegment IGBlueprint.Curve.ofFun
  congr 1; congr 1
  funext q
  refine propext (forall_congr' fun u => ?_)
  have hu : (((0 : ℝ≥0) : ℝ) + (u : ℝ) * ((t : ℝ) - ((0 : ℝ≥0) : ℝ))).toNNReal ≤ t := by
    rw [Real.toNNReal_le_iff_le_coe]
    have h1 := u.2.2
    have h2 : (0 : ℝ) ≤ t := t.2
    simp only [NNReal.coe_zero, zero_add, sub_zero]
    nlinarith
  simp only [h _ hu]

/-- **Common child cut before the separation.** -/
theorem common_prefix (hg : Good p) (hg' : Good p')
    (hdisk : p.1.1 = p'.1.1)
    (hcomp : CompatibleBranches (cutReadout 2 p) (cutReadout 2 p'))
    {k k' : ℕ} {c c' : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c)
    (hk' : (cutReadout 2 p').exploration.offspring k' = some c')
    (hV : c.chart '' IGBlueprint.D = c'.chart '' IGBlueprint.D)
    (hun : Unseparated (cutReadout 2 p) (cutReadout 2 p').parent.target c.time) :
    c.time = c'.time ∧ c.root = c'.root ∧ ∀ f : ℂ → IGBlueprint.Sph,
      branchSegment (cutReadout 2 p) f 0 c.time = branchSegment (cutReadout 2 p') f 0 c'.time := by
  obtain ⟨a, -, hj, -, -, hc⟩ := jump_child hg.matched hk
  have hdk : (cutReadout 2 p).parent.disk = (cutReadout 2 p').parent.disk := hdisk
  obtain ⟨h1, h2⟩ := hcomp (congrArg Prod.snd hdisk) hdk c.time hj.2.1 hun
  obtain ⟨e, he, -, hper, himg⟩ := h2 c.time le_rfl a c hc
  obtain ⟨n, hn⟩ := P149.jumpComponent_mem he
  have hdom := same_domain hg hg' hk hn (by
    rw [← hper]; exact image_congr himg)
  obtain rfl : e = c' := same_child hg' hn hk' (hdom.symm.trans hV)
  have htime : e.time = c.time := by
    unfold jumpComponent at he
    split_ifs at he with hx
    obtain ⟨c2, hc2, ht, -⟩ := Nat.find_spec hx
    rw [hc2] at he; rw [← Option.some.inj he]; exact ht
  refine ⟨htime.symm, ?_, fun f => ?_⟩
  · rw [← (root_and_avoid hg hk).1, ← (root_and_avoid hg' hk').1, htime]
    exact (h1 _ le_rfl).1
  · rw [htime]; exact segment_congr f fun s hs => (h1 s hs).1

end CriticalFK.P228
