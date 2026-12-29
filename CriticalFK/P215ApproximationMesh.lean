import CriticalFK.P215Excursions
import CriticalFK.P215ApproximationReduction

/-! Ordered approximation from small excursion sets with connected reached
boundaries. The construction never concatenates infinitely many paths. -/
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P215
open S10 IGBlueprint.Lib

theorem approximation_of_excursionMesh {G : WallGraph} {j : ℕ} {a : Curve}
    (hc : IsCompact (graphBall G j)) (hl : ShortConnections G j)
    (has : a.start ∈ graphBall G j) (haf : a.finish ∈ graphBall G j)
    {r : ℝ} (hr : 0 < r) (hm : ExcursionMesh G j a r) :
    ∃ b : Curve, FiniteWallArcs G j b ∧ b.start = a.start ∧
      b.finish = a.finish ∧ a.fd b ≤ 6 * r := by
  let K : Set ℝ := {t | t ∈ Icc 0 1 ∧ a.run t ∈ graphBall G j}
  have hK : IsCompact K := hitting_times_compact hc a
  have hKI : K ⊆ Icc 0 1 := fun _ h => h.1
  have h0K : 0 ∈ K := ⟨⟨le_rfl, zero_le_one⟩, has⟩
  have h1K : 1 ∈ K := ⟨⟨zero_le_one, le_rfl⟩, haf⟩
  obtain ⟨l, hl0, hl1, hlmono, hlast⟩ := exists_last_time_map hK hKI h0K h1K
  have hround : ∀ (t : unitInterval) (u : ℝ), l t ≤ u → u ≤ t →
      dist (a.run u) (a.run t) ≤ r := by
    intro t u hlu hut
    rcases last_time_gap hK h1K (hlast t).1 (hlast t).2.1 t.property.2
      (hlast t).2.2 with he | ⟨v, hv, htv, hlv, hgap⟩
    · have hu : u = t := le_antisymm hut (he ▸ hlu)
      rw [hu, dist_self]
      exact hr.le
    · obtain ⟨C, _, _, _, _, hdiam⟩ := hm (l t) v (hKI (hlast t).1).1
        hlv (hKI hv).2 (hlast t).1.2 hv.2 (fun w hw hwB =>
          Set.disjoint_left.mp hgap hw ⟨⟨(hKI (hlast t).1).1.trans hw.1.le,
            hw.2.le.trans (hKI hv).2⟩, hwB⟩)
      exact (sdist_le_diameter (Or.inr ⟨u, ⟨hlu, hut.trans htv⟩, rfl⟩)
        (Or.inr ⟨t, ⟨(hlast t).2.1, htv⟩, rfl⟩)).trans hdiam
  obtain ⟨n, hn, hdisk⟩ := exists_spherical_disks a hr
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let q : ℕ → unitInterval := fun i =>
    ⟨min ((i : ℝ) / n) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hq : ∀ i ≤ n, (q i : ℝ) = (i : ℝ) / n := fun i hi =>
    min_eq_left ((div_le_one hn').mpr (by exact_mod_cast hi))
  have hq0 : q 0 = 0 := by apply Subtype.ext; simp [q]
  have hq1 : q n = 1 := by apply Subtype.ext; simp [q, hn'.ne']
  have hqmono : Monotone q := by
    intro i k hik
    exact min_le_min (div_le_div_of_nonneg_right (by exact_mod_cast hik) hn'.le) le_rfl
  have hpieces : ∀ i < n, ∃ c : Curve, FiniteWallArcs G j c ∧
      c.start = a.run (l (q i)) ∧ c.finish = a.run (l (q (i + 1))) ∧
      (a.part (l (q i)) (l (q (i + 1)))).fd c ≤ 6 * r := by
    intro i hi
    have hlo := (hKI (hlast (q i)).1).1
    have hhi := (hKI (hlast (q (i + 1))).1).2
    have hmon : l (q i) ≤ l (q (i + 1)) := hlmono (hqmono (Nat.le_succ i))
    have hsmall : ∀ u ∈ Icc (l (q i)) (l (q (i + 1))),
        dist (a.run u) (a.run (q i)) ≤ r := by
      intro u hu
      rcases le_total u (q i : ℝ) with hut | htu
      · exact hround (q i) u hu.1 hut
      · have ht : u ∈ Icc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n) := by
          rw [← hq i hi.le, ← hq (i + 1) hi]
          exact ⟨htu, hu.2.trans (hlast (q (i + 1))).2.1⟩
        have h := hdisk i hi u ht
        rw [← hq i hi.le] at h
        exact h.le
    obtain ⟨c, hc', hcs, hcf, hcN⟩ := wallJoin_of_mesh_portion hc hl hr hm hlo hmon hhi
      (hlast (q i)).1.2 (hlast (q (i + 1))).1.2 hsmall
    refine ⟨c, hc', hcs, hcf, ?_⟩
    have haN : (a.part (l (q i)) (l (q (i + 1)))).trace ⊆
        Metric.ball (a.run (q i)) (3 * r) := by
      rw [N60_4Fin.part_tr a hlo hmon hhi]
      rintro _ ⟨u, hu, rfl⟩
      exact (hsmall u hu).trans_lt (by linarith)
    have hd := fd_le_of_ball (show 0 < 3 * r by positivity) haN hcN
    linarith
  exact approximation_of_partition (n := n) a (fun i => l (q i))
    (by rw [hq0, hl0]) (by rw [hq1, hl1])
    (fun i _ => hlmono (hqmono (Nat.le_succ i))) has (by positivity) hpieces

/-- The remaining geometric obligation for the full gasket approximation
is precisely the small-excursion certificate, at arbitrarily fine scales.
This is a deterministic implication, not a skeleton wrapper. -/
theorem orderedApproximation_of_excursionMeshes {G : WallGraph}
    (hp : pole ∉ G.gasket)
    (hl : ∀ j, IsCompact (graphBall G j) ∧ ShortConnections G j)
    (hm : ∀ a : Curve, a.trace ⊆ G.gasket →
      (∃ j, a.start ∈ graphBall G j ∧ a.finish ∈ graphBall G j) →
      ∀ r > 0, ∃ j, a.start ∈ graphBall G j ∧ a.finish ∈ graphBall G j ∧
        ExcursionMesh G j a r) : OrderedApproximation G := by
  apply orderedApproximation_of_fd hp
  intro a ha hend ε hε
  obtain ⟨j, hjs, hjf, hjm⟩ := hm a ha hend (ε / 7) (by positivity)
  obtain ⟨b, hb, hbs, hbf, hbd⟩ := approximation_of_excursionMesh
    (hl j).1 (hl j).2 hjs hjf (show 0 < ε / 7 by positivity) hjm
  exact ⟨j, b, hb, hbs, hbf, hbd.trans_lt (by linarith)⟩

end CriticalFK.P215
