import CriticalFK.P1877Defs
import CriticalFK.P378Access

/-! P1877: the two ways of a room (`Access`). The end t j of the way j is a point of its tip ball outside closure V; from there it runs on
the ray which comes from a point o of V in the OTHER tip ball. Such a ray avoids closure V and the other ball (convexity), and the two
rays do not meet, else the segments from o to t in the two disjoint balls would cross. Outside the disk around the room: S18.U9_4c. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01 P567 H20

/-- The part behind t of the ray from o through t. -/
def ray (o t : ℂ) : Set ℂ := {y | ∃ s : ℝ, 1 ≤ s ∧ y = o + s * (t - o)}

theorem ray_avoid {C : Set ℂ} (hC : Convex ℝ C) {o t : ℂ} (ho : o ∈ C) (ht : t ∉ C) : ∀ y ∈ ray o t, y ∉ C := by
  rintro y ⟨s, hs, rfl⟩ hy
  have hs0 : 0 < s := by linarith
  have hsc : (s:ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  refine ht ?_
  have h := hC ho hy (show 0 ≤ 1 - 1/s by rw [sub_nonneg, div_le_one hs0]; exact hs) (show 0 ≤ 1/s by positivity) (by ring)
  convert h using 1
  simp only [Complex.real_smul]
  push_cast; field_simp; ring

theorem rays_disjoint {C C' : Set ℂ} (hC : Convex ℝ C) (hC' : Convex ℝ C') (hd : Disjoint C C') {o t o' t' : ℂ} (ho : o ∈ C) (ht : t ∈ C)
    (ho' : o' ∈ C') (ht' : t' ∈ C') : Disjoint (ray o' t) (ray o t') := by
  refine disjoint_left.2 ?_
  rintro y ⟨s, hs, e1⟩ ⟨s', hs', e2⟩
  have hp : 0 < s + s' - 1 := by linarith
  -- one point of both segments
  have h1 := hC ho ht (show 0 ≤ (s' - 1) / (s + s' - 1) from div_nonneg (by linarith) hp.le)
    (show 0 ≤ s / (s + s' - 1) from div_nonneg (by linarith) hp.le) (by field_simp; ring)
  have h2 := hC' ho' ht' (show 0 ≤ (s - 1) / (s + s' - 1) from div_nonneg (by linarith) hp.le)
    (show 0 ≤ s' / (s + s' - 1) from div_nonneg (by linarith) hp.le) (by field_simp; ring)
  refine disjoint_left.1 hd h1 ?_
  convert h2 using 1
  have hpc : ((s:ℂ) + s' - 1) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Complex.real_smul]
  push_cast
  field_simp
  linear_combination e1.symm.trans e2

/-- A ray from inside a ball leaves it; up to the exit it is inside. -/
theorem ray_exit {o t z : ℂ} {ρ : ℝ} (ht : t ∈ Metric.ball z ρ) (hne : t ≠ o) :
    ∃ q, dist q z = ρ ∧ q ∈ ray o t ∧ ∀ y ∈ segment ℝ t q, y ∈ ray o t ∧ (y ∈ Metric.ball z ρ ∨ y = q) := by
  let g : ℝ → ℂ := fun s => o + s * (t - o)
  have hg : Continuous g := by fun_prop
  have hn : 0 < ‖t - o‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h1 : dist (g 1) z < ρ := by simpa [g] using Metric.mem_ball.1 ht
  have hb : ∃ S : ℝ, 1 ≤ S ∧ ρ ≤ dist (g S) z := by
    have hρ : 0 ≤ ρ := dist_nonneg.trans h1.le
    refine ⟨1 + 2 * ρ / ‖t - o‖, by have : 0 ≤ 2 * ρ / ‖t - o‖ := by positivity
                                    linarith, ?_⟩
    have h2 : dist (g (1 + 2 * ρ / ‖t - o‖)) (g 1) = 2 * ρ := by
      rw [dist_eq_norm]
      have : g (1 + 2 * ρ / ‖t - o‖) - g 1 = ((2 * ρ / ‖t - o‖ : ℝ) : ℂ) * (t - o) := by simp only [g]; push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp
    have h3 := dist_triangle (g (1 + 2 * ρ / ‖t - o‖)) z (g 1)
    rw [dist_comm z] at h3
    linarith
  obtain ⟨S, hS, hS'⟩ := hb
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hS (f := fun s => dist (g s) z) (hg.dist continuous_const).continuousOn ⟨h1.le, hS'⟩
  refine ⟨g u, hu', ⟨u, hu.1, rfl⟩, ?_⟩
  rintro y ⟨α, β, hα, hβ, hαβ, rfl⟩
  constructor
  · refine ⟨α + β * u, by nlinarith [hu.1], ?_⟩
    simp only [Complex.real_smul, g]
    have : (α:ℂ) + β = 1 := by exact_mod_cast hαβ
    push_cast
    linear_combination o * this
  · rcases hα.eq_or_lt with h0 | h0
    · right
      have : β = 1 := by linarith
      rw [← h0, this]; simp
    · left
      have h5 : g u ∈ Metric.closedBall z ρ := hu'.le
      have hρ : ρ ≠ 0 := (dist_nonneg.trans_lt h1).ne'
      have h6 := (convex_closedBall z ρ).combo_interior_self_mem_interior (by rw [interior_closedBall z hρ]; exact ht) h5 h0 hβ hαβ
      rwa [interior_closedBall z hρ] at h6

/-- **`Access`.** -/
theorem Access_of : Access := by
  intro r x hr hx hne
  obtain ⟨z, ρ, hρ, hB, hz⟩ := hr.inside
  choose o ho using hr.meets
  choose t ht using hr.sticks
  have hR : ∀ j, Metric.ball (r.tip j) r.R ⊆ Metric.closedBall (r.tip j) r.Q := fun j =>
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr.wide)
  have hap : ∀ i j : Fin 2, i ≠ j → Disjoint (Metric.closedBall (r.tip i) r.Q) (Metric.closedBall (r.tip j) r.Q) := fun i j hij => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hr.apart
    · exact hr.apart.symm
    · exact absurd rfl hij
  have hj : ∀ j : Fin 2, j + 1 ≠ j := by decide
  have hij : ∀ i j : Fin 2, i ≠ j → i = j + 1 := by decide
  have a1 : ∀ j, ∀ y ∈ ray (o (j+1)) (t j), y ∉ closure r.V := fun j =>
    ray_avoid hr.convex.closure (subset_closure (ho _).2) (ht j).2
  have a2 : ∀ j, ∀ y ∈ ray (o (j+1)) (t j), y ∉ Metric.closedBall (r.tip (j+1)) r.Q := fun j =>
    ray_avoid (convex_closedBall _ _) (hR _ (ho _).1) (disjoint_right.1 (hap _ _ (hj j)) (hR _ (ht j).1))
  have a3 : Disjoint (ray (o 1) (t 0)) (ray (o 0) (t 1)) :=
    rays_disjoint (convex_closedBall _ _) (convex_closedBall _ _) hr.apart (hR _ (ho 0).1) (hR _ (ht 0).1) (hR _ (ho 1).1) (hR _ (ht 1).1)
  have htB : ∀ j, t j ∈ Metric.ball z ρ := fun j => hB (hr.tips j (hR _ (ht j).1))
  have hto : ∀ j, t j ≠ o (j+1) := fun j h => (ht j).2 (h ▸ subset_closure (ho _).2)
  choose q hq1 hq2 hq3 using fun j => ray_exit (htB j) (hto j)
  have hq : q 0 ≠ q 1 := fun h => disjoint_left.1 a3 (hq2 0) (h ▸ hq2 1)
  have hzn : ∀ y ∈ Metric.closedBall z ρ, 5/4 < ‖y‖ ∧ ‖y‖ < 7/4 := fun y hy => hz hy
  obtain ⟨γ, hγ, hγd⟩ := P378.U9_4c_of.1 1 ρ z x q one_pos hρ
    (fun y hy => by rw [mem_ball_zero_iff]; linarith [(hzn y hy).2])
    (disjoint_left.2 fun y hy hy' => by have := mem_closedBall_zero_iff.1 hy'; linarith [(hzn y hy).1])
    (fun j => ⟨hx j, hq1 j⟩) hne hq
  have hxz : ∀ j, x j ∉ Metric.closedBall z ρ := fun j h => by have := hzn _ h; rw [hx] at this; linarith [this.2]
  -- the outer pieces stay outside the ball
  have hout : ∀ j s, (γ j s ∉ Metric.closedBall z ρ ∨ γ j s = q j) ∧ 1 < ‖γ j s‖ ∧ (0 < s → ‖γ j s‖ < 2) := fun j s => by
    obtain ⟨h0, h1, -, h⟩ := hγ j
    rcases (unitInterval.nonneg' (t := s)).eq_or_lt with e | e
    · rw [← e, h0]; exact ⟨Or.inl (hxz j), by rw [hx]; norm_num, fun h => absurd h (lt_irrefl _)⟩
    rcases (unitInterval.le_one' (t := s)).eq_or_lt with e' | e'
    · rw [e', h1]
      have := hzn _ (hq1 j).le
      exact ⟨Or.inr rfl, by linarith [this.1], fun _ => by linarith [this.2]⟩
    · obtain ⟨k1, k2⟩ := h s e e'
      rw [mem_union, not_or] at k2
      exact ⟨Or.inl k2.2, by simpa using k2.1, fun _ => by simpa using k1⟩
  let p : ∀ j, Path (x j) (q j) := fun j => ⟨γ j, (hγ j).1, (hγ j).2.1⟩
  let g : ∀ j, Path (q j) (t j) := fun j =>
    ⟨⟨fun s => q j + (s.1:ℂ) * (t j - q j), by fun_prop⟩, by simp, by simp⟩
  have hg : ∀ j s, g j s ∈ segment ℝ (t j) (q j) := fun j s => by
    refine ⟨s.1, 1 - s.1, s.2.1, by linarith [s.2.2], by ring, ?_⟩
    change _ = q j + (s.1:ℂ) * (t j - q j)
    simp only [Complex.real_smul]; push_cast; ring
  have hgB : ∀ j s, g j s ∈ ray (o (j+1)) (t j) ∧ (g j s ∈ Metric.ball z ρ ∨ g j s = q j) := fun j s => hq3 j _ (hg j s)
  -- all points of a way
  have hall : ∀ j s, (∃ u, (p j).trans (g j) s = γ j u ∧ (0 < s → 0 < u)) ∨ ∃ u, (p j).trans (g j) s = g j u := fun j s => by
    rw [Path.trans_apply]
    split_ifs with h
    · exact Or.inl ⟨_, rfl, fun hs => by
        change (0:ℝ) < 2 * s.1
        have : (0:ℝ) < s.1 := hs
        linarith⟩
    · exact Or.inr ⟨_, rfl⟩
  have hsub : ∀ j s, ((p j).trans (g j) s ∉ Metric.ball z ρ ∨ (p j).trans (g j) s ∈ ray (o (j+1)) (t j)) := fun j s => by
    rcases hall j s with ⟨u, hu, -⟩ | ⟨u, hu⟩
    · rw [hu]
      rcases (hout j u).1 with h | h
      · exact Or.inl fun h' => h (Metric.ball_subset_closedBall h')
      · rw [h]; exact Or.inr (hq2 j)
    · rw [hu]; exact Or.inr (hgB j u).1
  refine ⟨fun j => ((p j).trans (g j)).toContinuousMap, ⟨fun j => ((p j).trans (g j)).source, fun j => ?_, fun j s hs => ?_,
    fun j s => ?_, fun j s h => ?_, fun i j hne s h => ?_, ?_⟩⟩
  · have : ((p j).trans (g j)) 1 = t j := ((p j).trans (g j)).target
    change ((p j).trans (g j)) 1 ∈ _
    rw [this]; exact (ht j).1
  · change ‖(p j).trans (g j) s‖ < 2
    rcases hall j s with ⟨u, hu, hu'⟩ | ⟨u, hu⟩
    · rw [hu]; exact (hout j u).2.2 (hu' hs)
    · rw [hu]
      rcases (hgB j u).2 with h | h
      · linarith [(hzn _ (Metric.ball_subset_closedBall h)).2]
      · rw [h]; linarith [(hzn _ (hq1 j).le).2]
  · change 1 < ‖(p j).trans (g j) s‖
    rcases hall j s with ⟨u, hu, hu'⟩ | ⟨u, hu⟩
    · rw [hu]; exact (hout j u).2.1
    · rw [hu]
      rcases (hgB j u).2 with h | h
      · linarith [(hzn _ (Metric.ball_subset_closedBall h)).1]
      · rw [h]; linarith [(hzn _ (hq1 j).le).1]
  · rcases hsub j s with h' | h'
    · exact h' (hB (hr.sub h))
    · exact a1 j _ h' h
  · rw [hij i j hne] at h
    rcases hsub j s with h' | h'
    · exact h' (hB (hr.tips _ h))
    · exact a2 j _ h' h
  · refine disjoint_left.2 ?_
    rintro y ⟨s, hs⟩ ⟨s', hs'⟩
    have e1 : (p 0).trans (g 0) s = y := hs
    have e2 : (p 1).trans (g 1) s' = y := hs'
    rcases hall 0 s with ⟨u, hu, -⟩ | ⟨u, hu⟩ <;> rcases hall 1 s' with ⟨v, hv, -⟩ | ⟨v, hv⟩ <;> rw [e1] at hu <;> rw [e2] at hv
    · exact disjoint_left.1 hγd ⟨u, hu.symm⟩ ⟨v, hv.symm⟩
    · -- outer piece of the way 0, ray of the way 1
      rcases (hout 0 u).1 with h | h
      · rcases (hgB 1 v).2 with h' | h'
        · exact h (by rw [← hu, hv]; exact Metric.ball_subset_closedBall h')
        · exact h (by rw [← hu, hv, h']; exact (hq1 1).le)
      · exact disjoint_left.1 a3 (hq2 0) (by rw [← h, ← hu, hv]; exact (hgB 1 v).1)
    · rcases (hout 1 v).1 with h | h
      · rcases (hgB 0 u).2 with h' | h'
        · exact h (by rw [← hv, hu]; exact Metric.ball_subset_closedBall h')
        · exact h (by rw [← hv, hu, h']; exact (hq1 0).le)
      · exact disjoint_left.1 a3 (by rw [← h, ← hv, hu]; exact (hgB 0 u).1) (hq2 1)
    · exact disjoint_left.1 a3 (show y ∈ _ by rw [hu]; exact (hgB 0 u).1) (by rw [hv]; exact (hgB 1 v).1)

end CriticalFK.P1877
