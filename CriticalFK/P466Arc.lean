import CriticalFK.P112Parent
import CriticalFK.P227Interval

/-! P466: the closed arc of the circle between two targets, on the side which does not contain the source. A path from the source has not
separated the two targets as long as it has not met this arc (`collar_of_disjoint`), and only so long (`disjoint_of_collar`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P466
open CriticalFK.S05

/-- The arc between `y` and `y'` which avoids `x`. -/
def arc (x y y' : ℂ) : Set ℂ :=
  S04.circleFrom x '' Icc (min (S04.turn x y) (S04.turn x y')) (max (S04.turn x y) (S04.turn x y'))

variable {x y y' : ℂ}

theorem arc_comm (x y y' : ℂ) : arc x y y' = arc x y' y := by
  unfold arc; rw [min_comm, max_comm]

theorem circleFrom_cont (x : ℂ) : Continuous (S04.circleFrom x) := by unfold S04.circleFrom; fun_prop

theorem arc_compact (x y y' : ℂ) : IsCompact (arc x y y') := isCompact_Icc.image (circleFrom_cont x)

theorem arc_conn (x y y' : ℂ) : IsPreconnected (arc x y y') :=
  isPreconnected_Icc.image _ (circleFrom_cont x).continuousOn

theorem arc_norm (hx : ‖x‖ = 1) {z : ℂ} (hz : z ∈ arc x y y') : ‖z‖ = 1 := by
  obtain ⟨t, -, rfl⟩ := hz
  exact P91.circleFrom_mem hx t

theorem left_mem (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : y ∈ arc x y y' :=
  ⟨S04.turn x y, ⟨min_le_left _ _, le_max_left _ _⟩, P91.circleFrom_turn hx hy⟩

theorem right_mem (hx : ‖x‖ = 1) (hy' : ‖y'‖ = 1) : y' ∈ arc x y y' := arc_comm x y' y ▸ left_mem hx hy'

theorem source_notMem (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) (h : x ≠ y) (h' : x ≠ y') : x ∉ arc x y y' := by
  rintro ⟨t, ht, e⟩
  have h1 : 0 < t := (lt_min (P227.turn_ne_zero hx hy h) (P227.turn_ne_zero hx hy' h')).trans_le ht.1
  have h2 : t < 1 := ht.2.trans_lt (max_lt (P91.turn_mem x y).2 (P91.turn_mem x y').2)
  have h3 := P91.turn_circleFrom (x := x) hx ⟨h1.le, h2⟩
  have h4 := P91.turn_circleFrom (x := x) hx ⟨le_rfl, one_pos⟩
  rw [e] at h3; rw [P91.circleFrom_zero] at h4
  linarith

/-- **As long as the arc is not met, the two targets lie in one component.** -/
theorem collar_of_disjoint (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) {K U : Set ℂ} (hK : IsClosed K)
    (hU : IsComp (IGBlueprint.D \ K) U) (h : Disjoint K (arc x y y')) (hc : targetCollar U y) : targetCollar U y' := by
  obtain ⟨δ, hδ, hd⟩ := (arc_compact x y y').exists_thickening_subset_open hK.isOpen_compl
    (fun z hz hzK => disjoint_left.1 h hzK hz)
  let N : Set ℂ := (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Ioo (max 0 (1 - δ)) 1 ×ˢ arc x y y')
  have hN : IsPreconnected N := (isPreconnected_Ioo.prod (arc_conn x y y')).image _ (by fun_prop)
  have hsub : N ⊆ IGBlueprint.D \ K := by
    rintro _ ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩
    have h1 := arc_norm hx hz
    have h3 := (le_max_left _ _).trans_lt hr.1
    have h4 := (le_max_right _ _).trans_lt hr.1
    refine ⟨mem_ball_zero_iff.2 ?_, hd (Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩)⟩
    · show ‖(r : ℂ) * z‖ < 1
      rw [norm_mul, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg h3.le]; exact hr.2
    · show dist ((r : ℂ) * z) z < δ
      rw [dist_eq_norm, show (r : ℂ) * z - z = ((r - 1 : ℝ) : ℂ) * z by push_cast; ring, norm_mul, h1, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hr.2])]
      linarith
  obtain ⟨ε, hε, he⟩ := hc
  obtain ⟨r, hr, hr1⟩ := exists_between (show max (max 0 (1 - ε)) (max 0 (1 - δ)) < 1 from
    max_lt (max_lt one_pos (by linarith)) (max_lt one_pos (by linarith)))
  have hNU : N ⊆ U := P112.comp_max hU hN hsub
    (z := (r : ℂ) * y) ⟨(r, y), ⟨⟨(le_max_right _ _).trans_lt hr, hr1⟩, left_mem hx hy⟩, rfl⟩
    (he r ⟨(le_max_left _ _).trans_lt hr, hr1⟩)
  exact ⟨δ, hδ, fun r hr => hNU ⟨(r, y'), ⟨hr, right_mem hx hy'⟩, rfl⟩⟩

/-- The end of a collar as a compact connected set. -/
theorem collar_seg {U : Set ℂ} {z : ℂ} (hc : targetCollar U z) : ∃ r : ℝ, r < 1 ∧ (r : ℂ) * z ∈ U ∧
    ∀ q ∈ (fun s : ℝ => (s : ℂ) * z) '' Icc r 1, q = z ∨ q ∈ U := by
  obtain ⟨ε, hε, he⟩ := hc
  obtain ⟨r, hr, hr1⟩ := exists_between (show max 0 (1 - ε) < 1 from max_lt one_pos (by linarith))
  refine ⟨r, hr1, he r ⟨hr, hr1⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rcases hs.2.eq_or_lt with h | h
  · left; simp [h]
  · right; exact he s ⟨hr.trans_le hs.1, h⟩

/-- **As long as the two targets lie in one component, the arc is not met.** -/
theorem disjoint_of_collar (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) (hxy : x ≠ y) (hxy' : x ≠ y') (hne : y ≠ y')
    {K U : Set ℂ} (hK : IsPreconnected K) (hKb : K ⊆ Metric.closedBall 0 1) (hxK : x ∈ K) (hyK : y ∉ K) (hyK' : y' ∉ K)
    (hUo : IsOpen U) (hU : IsPreconnected U) (hUD : U ⊆ IGBlueprint.D \ K)
    (h1 : targetCollar U y) (h2 : targetCollar U y') : Disjoint K (arc x y y') := by
  wlog hl : S04.turn x y < S04.turn x y' generalizing y y'
  · rw [arc_comm]
    refine this hy' hy hxy' hxy hne.symm hyK' hyK h2 h1 (lt_of_le_of_ne (not_lt.1 hl) fun h => hne ?_)
    rw [← P91.circleFrom_turn hx hy, ← P91.circleFrom_turn hx hy', h]
  refine disjoint_left.2 fun u huK hu => ?_
  have hu1 := arc_norm hx hu
  obtain ⟨t, ht, e⟩ := hu
  rw [min_eq_left hl.le, max_eq_right hl.le] at ht
  have ht1 : t ∈ Ico (0 : ℝ) 1 := ⟨(P91.turn_mem x y).1.trans ht.1, ht.2.trans_lt (P91.turn_mem x y').2⟩
  have hut : S04.turn x u = t := by rw [← e]; exact P91.turn_circleFrom hx ht1
  have a1 : S04.turn x y < S04.turn x u := lt_of_le_of_ne (hut ▸ ht.1) fun h => hyK (by
    rw [← P91.circleFrom_turn hx hy, h, hut, e]; exact huK)
  have a2 : S04.turn x u < S04.turn x y' := lt_of_le_of_ne (hut ▸ ht.2) fun h => hyK' (by
    rw [← P91.circleFrom_turn hx hy', ← h, hut, e]; exact huK)
  have hneg := P227.side_neg hx hy hy' hu1 hxy a1 a2
  -- a compact connected set in the component which joins the targets
  obtain ⟨r, hr, hrU, hrs⟩ := collar_seg h1
  obtain ⟨r', hr', hrU', hrs'⟩ := collar_seg h2
  have hpc : IsPathConnected U := (hUo.isConnected_iff_isPathConnected).1 ⟨⟨_, hrU⟩, hU⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ hrU _ hrU'
  set S := (fun s : ℝ => (s : ℂ) * y) '' Icc r 1
  set S' := (fun s : ℝ => (s : ℂ) * y') '' Icc r' 1
  set Q := S ∪ range γ ∪ S' with hQ
  have cS : IsCompact S := isCompact_Icc.image (by fun_prop)
  have cS' : IsCompact S' := isCompact_Icc.image (by fun_prop)
  have hQc : IsCompact Q := (cS.union (isCompact_range γ.continuous)).union cS'
  have pS : IsPreconnected S := isPreconnected_Icc.image _ (by fun_prop)
  have pS' : IsPreconnected S' := isPreconnected_Icc.image _ (by fun_prop)
  have hQp : IsPreconnected Q := by
    refine IsPreconnected.union ((r' : ℂ) * y') (Or.inr ⟨1, by simp⟩) ⟨r', ⟨le_rfl, hr'.le⟩, rfl⟩ ?_ pS'
    exact IsPreconnected.union ((r : ℂ) * y) ⟨r, ⟨le_rfl, hr.le⟩, rfl⟩ ⟨0, by simp⟩ pS (isPreconnected_range γ.continuous)
  have hQm : ∀ q ∈ Q, q = y ∨ q = y' ∨ q ∈ U := by
    rintro q ((h | ⟨s, rfl⟩) | h)
    · exact (hrs q h).imp_right Or.inr
    · exact Or.inr (Or.inr (hγ s))
    · exact Or.inr (hrs' q h)
  have hcl : pt '' Metric.closedBall (0 : ℂ) 1 = closure disc := P103.closure_disk.symm
  have hQb : Q ⊆ Metric.closedBall 0 1 := fun q hq => by
    rcases hQm q hq with rfl | rfl | h
    · simp [hy]
    · simp [hy']
    · exact Metric.ball_subset_closedBall (hUD h).1
  have hKQ : Disjoint K Q := disjoint_left.2 fun q hq hq' => by
    rcases hQm q hq' with rfl | rfl | h
    · exact hyK hq
    · exact hyK' hq
    · exact (hUD h).2 hq
  have hfin := P227.not_interlaced (C := pt '' K) (T := pt '' Q)
    (hK.image _ P103.pt_emb.continuous.continuousOn) (hQp.image _ P103.pt_emb.continuous.continuousOn)
    (hQc.image P103.pt_emb.continuous).isClosed (hcl ▸ image_mono hKb) (hcl ▸ image_mono hQb)
    ((disjoint_image_iff P103.pt_emb.injective).2 hKQ) hx hu1 hy hy' ⟨x, hxK, rfl⟩ ⟨u, huK, rfl⟩
    ⟨y, Or.inl (Or.inl ⟨1, ⟨hr.le, le_rfl⟩, by simp⟩), rfl⟩ ⟨y', Or.inr ⟨1, ⟨hr'.le, le_rfl⟩, by simp⟩, rfl⟩ hne
  linarith

end CriticalFK.P466
