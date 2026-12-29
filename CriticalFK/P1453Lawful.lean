import CriticalFK.P1453Circle
import CriticalFK.P568Plan
import CriticalFK.P348Sel
import CriticalFK.P40DiskProcess

/-! P1453: the global shadow rule is lawful: Borel, of bounded overlap, blind to the recipes, with Borel bad events. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1453
open I01 P568

/-- The alignment of one shell. -/
def al (p : Parameters) (c : S15.GridCode) : Set FieldPair :=
  {F | S15.Aligned wideGeometry (fun z r => quantumCircle F.1 z r) p.height (actualShell c)}

/-- The coarser shells which can shadow c. -/
def Sh (p : Parameters) (c d : S15.GridCode) : Prop :=
  candidate p d ∧ (actualShell d).label = (actualShell c).label ∧ d.1 + p.stride * p.delay < c.1 ∧
    (S15.enlargedDisk shellGeometry (actualShell d) ∩ S15.enlargedDisk shellGeometry (actualShell c)).Nonempty

theorem mem_aligned {p : Parameters} {c : S15.GridCode} {F : FieldPair} :
    F ∈ aligned p c ↔ candidate p c ∧ F ∈ al p c ∧ ∀ d, Sh p c d → F ∉ al p d :=
  ⟨fun h => ⟨h.1, h.2.1, fun d hd => h.2.2 d hd.1 hd.2.1 hd.2.2.1 hd.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, fun d h1 h2 h3 h4 => h.2.2 d ⟨h1, h2, h3, h4⟩⟩⟩

theorem radius_eq (c : S15.GridCode) : (actualShell c).radius = (2 : ℝ) ^ (-(c.1 : ℤ)) := by
  change ((2 : ℕ) : ℝ) ^ (-(c.1 : ℤ)) = _
  norm_num

theorem radius_pos (c : S15.GridCode) : 0 < (actualShell c).radius := by
  rw [radius_eq]; positivity

theorem radius_le {c d : S15.GridCode} (h : d.1 ≤ c.1) : (actualShell c).radius ≤ (actualShell d).radius := by
  rw [radius_eq, radius_eq]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- Centres of intersecting enlarged disks. -/
theorem centers {c d : S15.GridCode}
    (h : (S15.enlargedDisk shellGeometry (actualShell d) ∩ S15.enlargedDisk shellGeometry (actualShell c)).Nonempty) :
    dist (actualShell c).center (actualShell d).center < 4 * (actualShell d).radius + 4 * (actualShell c).radius := by
  obtain ⟨x, h1, h2⟩ := h
  have h1' : dist x (actualShell d).center < 4 * (actualShell d).radius := h1
  have h2' : dist x (actualShell c).center < 4 * (actualShell c).radius := h2
  have := dist_triangle_left (actualShell c).center (actualShell d).center x
  linarith

theorem measurable_al (p : Parameters) (c : S15.GridCode) : MeasurableSet (al p c) := by
  have m1 : Measurable fun F : FieldPair =>
      quantumCircle F.1 (actualShell c).center (wideGeometry.outerCircle * (actualShell c).radius) :=
    (P40.measurable_circle _ _ _).comp measurable_fst
  unfold al S15.Aligned
  exact (MeasurableSet.const _).inter (measurableSet_le ((m1.add_const _).add_const _).abs measurable_const)

theorem aligned_eq (p : Parameters) (c : S15.GridCode) :
    aligned p c = {F | candidate p c} ∩ (al p c ∩ ⋂ d, {F | Sh p c d → F ∉ al p d}) := by
  ext F
  rw [mem_aligned]
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]

theorem measurable_aligned (p : Parameters) (c : S15.GridCode) : MeasurableSet (aligned p c) := by
  rw [aligned_eq]
  refine (MeasurableSet.const _).inter ((measurable_al p c).inter (MeasurableSet.iInter fun d => ?_))
  by_cases hd : Sh p c d
  · simp only [hd, true_imp_iff]; exact (measurable_al p d).compl
  · simp only [hd, false_imp_iff]; exact MeasurableSet.const _

/-! ### Recipes -/

theorem al_change (p : Parameters) {c d : S15.GridCode} {r : S18.Recipe}
    (hr : r.Supported (Metric.closedBall 0 (shellGeometry.inner - shellGeometry.clearance)) (Metric.ball 0 2))
    (h : dist (actualShell c).center (actualShell d).center + 2 * (actualShell c).radius < 30 * (actualShell d).radius)
    (F : FieldPair) : S16.changedFields (r.placed (actualShell c)) F ∈ al p d ↔ F ∈ al p d := by
  obtain ⟨h1, h2, -, -, -, h6⟩ := hr
  have hc : Continuous (r.placed (actualShell c)) := by
    have h7 : Continuous r.shift := h1.continuous.sub (continuous_const.mul h2.continuous)
    exact h7.comp ((continuous_id.sub continuous_const).div_const _)
  have hp := radius_pos c
  have e : quantumCircle (F.1 + regular ⊤ (r.placed (actualShell c))) (actualShell d).center (30 * (actualShell d).radius) =
      quantumCircle F.1 (actualShell d).center (30 * (actualShell d).radius) := by
    refine qc_change hc F.1 (by linarith [radius_pos d]) h fun w hw => ?_
    have h8 := h6 (subset_tsupport _ hw)
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_lt_iff₀ hp, ← dist_eq_norm] at h8
    have := dist_triangle w (actualShell c).center (actualShell d).center
    linarith
  exact P348.aligned_congr (g := wideGeometry) (s := actualShell d)
    (q := fun z r' => quantumCircle (F.1 + regular ⊤ (r.placed (actualShell c))) z r') (q' := fun z r' => quantumCircle F.1 z r') e

theorem aligned_change (p : Parameters) (c : S15.GridCode) (r : S18.Recipe)
    (hr : r.Supported (Metric.closedBall 0 (shellGeometry.inner - shellGeometry.clearance)) (Metric.ball 0 2))
    (F : FieldPair) (hF : F ∈ aligned p c) : S16.changedFields (r.placed (actualShell c)) F ∈ aligned p c := by
  rw [mem_aligned] at hF ⊢
  refine ⟨hF.1, (al_change p hr ?_ F).2 hF.2.1, fun d hd h => hF.2.2 d hd ((al_change p hr ?_ F).1 h)⟩
  · rw [dist_self]; linarith [radius_pos c]
  · have h1 := centers hd.2.2.2
    have h2 := radius_le (c := c) (d := d) (by have := hd.2.2.1; omega)
    linarith [radius_pos c]

/-! ### Overlap -/

theorem overlap {p : Parameters} (hp : p.Valid) (F : FieldPair) (S : Finset S15.GridCode) (hS : ∀ c ∈ S, F ∈ aligned p c) :
    S15.OverlapAtMost shellGeometry (multiplicity p) (S.image actualShell) := by
  intro i x
  have hk0 : 0 < p.stride := hp.1
  have hμ : 0 < shellGeometry.gridMesh := by norm_num [shellGeometry]
  have hM : 2 ≤ shellGeometry.base ^ p.stride := by
    change 2 ≤ 2 ^ p.stride
    exact Nat.le_self_pow hk0.ne' 2
  set S' := S.filter fun c => (actualShell c).label = i ∧ x ∈ S15.enlargedDisk shellGeometry (actualShell c) with hS'
  have h1 : (S.image actualShell).filter (fun s : S15.Shell => s.label = i ∧ x ∈ S15.enlargedDisk shellGeometry s) = S'.image actualShell := by
    rw [hS', Finset.filter_image]
  rw [h1]
  refine Finset.card_image_le.trans ?_
  rcases S'.eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp
  obtain ⟨c0, hc0, hmin⟩ := Finset.exists_min_image S' (fun c => c.1) h0
  have hcand : ∀ c ∈ S', ∃ j, ∃ n, c = P348.cd p.stride j n i ∧ x ∈ S15.enlargedDisk shellGeometry (actualShell c) ∧ c ∈ S := fun c hc => by
    obtain ⟨hcS, hl, hx⟩ := Finset.mem_filter.1 hc
    obtain ⟨j, hj⟩ := (mem_aligned.1 (hS c hcS)).1.1
    exact ⟨j, (c.2.1, c.2.2.1), Prod.ext hj (Prod.ext rfl (Prod.ext rfl hl)), hx, hcS⟩
  obtain ⟨j0, n0, rfl, hx0, hc0S⟩ := hcand c0 hc0
  have hsub : S' ⊆ (Finset.Icc j0 (j0 + p.delay)).biUnion fun j =>
      (P348.near shellGeometry.enlargement shellGeometry.gridMesh (shellGeometry.base ^ p.stride) x j).image fun n => P348.cd p.stride j n i := by
    intro c hc
    obtain ⟨j, n, rfl, hx, hcS⟩ := hcand c hc
    have h2 : p.stride * j0 ≤ p.stride * j := hmin _ hc
    have h3 : j0 ≤ j := Nat.le_of_mul_le_mul_left h2 hk0
    have h4 : j ≤ j0 + p.delay := by
      by_contra h
      have a0 := mem_aligned.1 (hS _ hc0S)
      refine (mem_aligned.1 (hS _ hcS)).2.2 _ ⟨a0.1, rfl, ?_, ⟨x, hx0, hx⟩⟩ a0.2.1
      change p.stride * j0 + p.stride * p.delay < p.stride * j
      rw [← mul_add]; exact Nat.mul_lt_mul_of_pos_left (by omega) hk0
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨h3, h4⟩, Finset.mem_image.2 ⟨n, P348.mem_near hμ hM ?_, rfl⟩⟩
    rw [actualShell, P348.cd_shell] at hx
    have h6 : dist x (P348.lat shellGeometry.gridMesh (shellGeometry.base ^ p.stride) j n) <
      shellGeometry.enlargement * P348.rr (shellGeometry.base ^ p.stride) j := hx
    rw [dist_comm, dist_eq_norm] at h6
    exact h6.le
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ ((⌊2 * (shellGeometry.enlargement / shellGeometry.gridMesh)⌋₊ + 1) ^ 2)
    fun j _ => Finset.card_image_le.trans (P348.card_near x j)).trans ?_
  rw [Nat.card_Icc, smul_eq_mul, P568.multiplicity, show j0 + p.delay + 1 - j0 = p.delay + 1 by omega]

/-! ### The bad events -/

theorem measurable_bad (p : Parameters) (K : Set ℂ) (N : ℕ) : MeasurableSet (bad p K N) := by
  have e : bad p K N = (⋃ S : Finset S15.GridCode, (⋂ c ∈ S, {v : Record | admissible p N c ∧ v.1 ∈ aligned p c ∧ v.2 c = true}) ∩
      {_v | ∀ z ∈ K, p.density * N ≤
        ((S.filter (fun c => z ∈ S15.shellHole shellGeometry (actualShell c))).card : ℝ)})ᶜ := by
    ext v
    simp only [bad, covered, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_iInter]
  rw [e]
  refine (MeasurableSet.iUnion fun S => (Finset.measurableSet_biInter _ fun c _ => ?_).inter (MeasurableSet.const _)).compl
  exact (MeasurableSet.const _).inter ((measurable_fst (measurable_aligned p c)).inter
    (measurableSet_eq_fun ((measurable_pi_apply c).comp measurable_snd) measurable_const))

theorem lawful {p : Parameters} (hp : p.Valid) : Lawful p :=
  ⟨measurable_aligned p, overlap hp, aligned_change p, measurable_bad p⟩

end CriticalFK.P1453
