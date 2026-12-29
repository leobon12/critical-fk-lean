import CriticalFK.P215Connected
import CriticalFK.P215LoopArcs
import CriticalFK.P215Stability
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N17_2Glue

/-! Ordered finite approximation for a path contained in one graph ball.
The concatenation estimate retains the order of all the chosen pieces. -/
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P215
open S10 IGBlueprint.Lib

theorem fd_join_le {a b a' b' : Curve} (hab : a.finish = b.start)
    (hab' : a'.finish = b'.start) {ε : ℝ}
    (ha : a.fd a' ≤ ε) (hb : b.fd b' ≤ ε) :
    (a.join b).fd (a'.join b') ≤ ε := by
  have h := CurveMeas.dist_join_le hab hab'
  simp only [CurveBorel.dist_eq_fd] at h
  exact h.trans (max_le ha hb)

theorem fd_le_of_ball {a b : Curve} {x : Sph} {r : ℝ} (hr : 0 < r)
    (ha : a.trace ⊆ Metric.ball x r) (hb : b.trace ⊆ Metric.ball x r) :
    a.fd b ≤ 2 * r := by
  apply (N17_2Glue.fd_le_sDiam ha hb
    ⟨Real.pi, fun _ ⟨u, _, v, _, he⟩ => he ▸ CurveBorel.sdist_le_pi u v⟩).trans
  apply diameter_le_of_pairwise ⟨x, Metric.mem_ball_self hr⟩
  intro u hu v hv
  change dist u v ≤ 2 * r
  have h := dist_triangle u x v
  rw [dist_comm x v] at h
  have hu' : dist u x < r := hu
  have hv' : dist v x < r := hv
  linarith

/-- Subdivide using the spherical distance, the metric of `Curve.fd`. -/
theorem exists_spherical_disks (a : Curve) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∀ i < n,
      ∀ t ∈ Icc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n),
        a.run t ∈ Metric.ball (a.run ((i : ℝ) / n)) r := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (N17_2Window.continuous_run a).continuousOn (s := Icc (0 : ℝ) 1)
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 hu r hr
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  refine ⟨m + 1, Nat.succ_pos m, fun i hi t ht => ?_⟩
  have h2 : ((i + 1 : ℕ) : ℝ) / (m + 1 : ℕ) =
      (i : ℝ) / (m + 1 : ℕ) + 1 / ((m : ℝ) + 1) := by push_cast; ring
  have h3 : ((i + 1 : ℕ) : ℝ) / (m + 1 : ℕ) ≤ 1 :=
    (div_le_one hn).2 (Nat.cast_le.2 hi)
  have h4 : 0 ≤ (i : ℝ) / (m + 1 : ℕ) := by positivity
  rw [h2] at ht h3
  refine h1 t ⟨h4.trans ht.1, ht.2.trans h3⟩ _
    ⟨h4, (ht.1.trans ht.2).trans h3⟩ ?_
  rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
  linarith [ht.2]

theorem part_diag (a : Curve) (t : ℝ) : a.part t t = Curve.const (a.run t) := by
  apply N1_2.ofFun_congr
  intro u hu
  simp

/-- A finite partition and matching finite-arc replacements glue with the
maximum, rather than the sum, of their Fréchet errors. -/
theorem approximation_of_partition {G : WallGraph} {j n : ℕ} (a : Curve)
    (t : ℕ → ℝ) (h0 : t 0 = 0) (h1 : t n = 1)
    (ht : ∀ i < n, t i ≤ t (i + 1))
    (hs : a.start ∈ graphBall G j) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ i < n, ∃ b : Curve, FiniteWallArcs G j b ∧
      b.start = a.run (t i) ∧ b.finish = a.run (t (i + 1)) ∧
      (a.part (t i) (t (i + 1))).fd b ≤ ε) :
    ∃ b : Curve, FiniteWallArcs G j b ∧ b.start = a.start ∧
      b.finish = a.finish ∧ a.fd b ≤ ε := by
  have hnonneg : ∀ i ≤ n, 0 ≤ t i := by
    intro i hi
    induction i with
    | zero => rw [h0]
    | succ i ih => exact (ih (by omega)).trans (ht i (by omega))
  have hind : ∀ k ≤ n, ∃ b : Curve, FiniteWallArcs G j b ∧
      b.start = a.start ∧ b.finish = a.run (t k) ∧ (a.part 0 (t k)).fd b ≤ ε := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Curve.const a.start, .point a.start hs, DefectA06.start_const _, ?_, ?_⟩
      · rw [const_finish, h0]; rfl
      · rw [h0, part_diag]
        change (Curve.const a.start).fd (Curve.const a.start) ≤ ε
        simpa only [N1_1J.fd_self] using hε
    | succ k ih =>
      obtain ⟨b, hb, hbs, hbf, hbd⟩ := ih (by omega)
      obtain ⟨c, hc, hcs, hcf, hcd⟩ := hp k (by omega)
      have hbc : b.finish = c.start := hbf.trans hcs.symm
      have haa : (a.part 0 (t k)).finish = (a.part (t k) (t (k + 1))).start := by
        rw [N60_4Fin.part_finish, N60_4Fin.part_start]
      refine ⟨b.join c, .join hb hc hbc,
        (N31_6.start_join hbc).trans hbs, (N31_6.finish_join hbc).trans hcf, ?_⟩
      have h := fd_join_le haa hbc hbd hcd
      rwa [N60_4Fin.join_adj a (hnonneg k (by omega)) (ht k (by omega))] at h
  obtain ⟨b, hb, hbs, hbf, hbd⟩ := hind n le_rfl
  rw [h1, N60_4Fin.part_all] at hbd
  exact ⟨b, hb, hbs, by rw [hbf, h1]; rfl, hbd⟩

/-- No finite length or finite number of self-intersections is imposed on
the path being approximated. Only its containment in this ball is used. -/
theorem finite_arcs_dense_in_ball {G : WallGraph} {j : ℕ}
    (h : ShortConnections G j) {a : Curve} (ha : a.trace ⊆ graphBall G j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Curve, FiniteWallArcs G j b ∧ b.start = a.start ∧
      b.finish = a.finish ∧ a.fd b < ε := by
  obtain ⟨n, hn, hdisk⟩ := exists_spherical_disks a (show 0 < ε / 3 by positivity)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmon : ∀ i : ℕ, (i : ℝ) / n ≤ ((i + 1 : ℕ) : ℝ) / n := fun i =>
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hn'.le
  have hp : ∀ i < n, ∃ c : Curve, FiniteWallArcs G j c ∧
      c.start = a.run ((i : ℝ) / n) ∧ c.finish = a.run (((i + 1 : ℕ) : ℝ) / n) ∧
      (a.part ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n)).fd c ≤ 2 * (ε / 3) := by
    intro i hi
    have hlo : 0 ≤ (i : ℝ) / n := by positivity
    have hhi : ((i + 1 : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hi)
    let K := a.run '' Icc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n)
    have hK : IsPreconnected K := isPreconnected_Icc.image _
      (N17_2Window.continuous_run a).continuousOn
    have hKball : K ⊆ graphBall G j := by
      rintro _ ⟨t, ht, rfl⟩
      exact ha ⟨t, ⟨hlo.trans ht.1, ht.2.trans hhi⟩, rfl⟩
    have hKN : K ⊆ Metric.ball (a.run ((i : ℝ) / n)) (ε / 3) := by
      rintro _ ⟨t, ht, rfl⟩
      exact hdisk i hi t ht
    obtain ⟨c, hc, hcs, hcf, hcN⟩ := wallJoin_of_preconnected h Metric.isOpen_ball
      hK hKball hKN (mem_image_of_mem _ (left_mem_Icc.mpr (hmon i)))
        (mem_image_of_mem _ (right_mem_Icc.mpr (hmon i)))
    refine ⟨c, hc, hcs, hcf, fd_le_of_ball (by positivity) ?_ hcN⟩
    rw [N60_4Fin.part_tr a hlo (hmon i) hhi]
    exact hKN
  obtain ⟨b, hb, hbs, hbf, hbd⟩ := approximation_of_partition (n := n) a
    (fun i => (i : ℝ) / n) (by simp) (by simp [hn'.ne'])
    (fun i _ => hmon i) (ha (curve_start_mem a)) (show 0 ≤ 2 * (ε / 3) by positivity) hp
  exact ⟨b, hb, hbs, hbf, hbd.trans_lt (by linarith)⟩

end CriticalFK.P215
