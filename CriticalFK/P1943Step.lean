import CriticalFK.P1943Nodes
import CriticalFK.P650Final
import CriticalFK.P491Aperture
import CriticalFK.P660Fill
import CriticalFK.P1230Rank
import CriticalFK.P230Good

/-! P1943: one sample of P650 is a good step (`StepFacts`), almost surely. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1943
open P1854 P650
open S07 (jumpEnumeration jumpSize branchPath IsJump sideJump CornerRegular)
open S48 (bySize)

theorem component_spec {b : S07.CriticalBranch} {t : ℝ≥0} {a : S07.Side} {c : S05.PinchDisk S05.D} (h : S07.jumpComponent b t a = some c) :
    ∃ n, b.exploration.offspring n = some c ∧ c.time = t ∧ c.side = S07.toBool a := by
  unfold S07.jumpComponent at h
  split_ifs at h with hx
  obtain ⟨c', h1, h2, h3⟩ := Nat.find_spec hx
  obtain rfl : c' = c := Option.some.inj (h1.symm.trans h)
  exact ⟨_, h1, h2, h3⟩

/-- The order of the jumps by size, on a typical path. -/
theorem sizes_of {v : S07.CornerPath} (hv : v ∈ P660.RankSet) (ht : v.1 < ⊤) (i : ℕ) : ∃ j, jumpEnumeration v (bySize v i) = some j ∧
    {l | IsJump v l ∧ |sideJump v j.2 j.1| < |sideJump v l.2 l.1|}.encard = i ∧
    ∀ l, IsJump v l → |sideJump v l.2 l.1| = |sideJump v j.2 j.1| → l = j := by
  have hinj : InjOn (jumpSize v) {n | (jumpEnumeration v n).isSome} := fun n hn m hm e => hv.1 n m hn hm e
  have hinf : {n | (jumpEnumeration v n).isSome}.Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
    obtain ⟨n, h1, h2⟩ := hv.2 (N + 1)
    have := hN h2; omega
  have hE := P142.isJumpEnumeration.2 v
  have hs := P660.allRanks_of ht hinj hinf i
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hs
  have hr : {m | jumpSize v (bySize v i) < jumpSize v m}.Finite ∧ {m | jumpSize v (bySize v i) < jumpSize v m}.ncard = i := by
    by_cases he : ∃ n, (jumpEnumeration v n).isSome ∧ {m | jumpSize v n < jumpSize v m}.Finite ∧ {m | jumpSize v n < jumpSize v m}.ncard = i
    · have e : bySize v i = he.choose := by unfold bySize; rw [dite_eq_left he]
      rw [e]; exact he.choose_spec.2
    · refine absurd ?_ he
      have hf : ∀ n ∈ {n | (jumpEnumeration v n).isSome}, {m | jumpSize v n < jumpSize v m}.Finite := fun n hn =>
        (P1230.large_finite ht (P660.jump_pos hn)).subset fun m hm => by
          have hm : jumpSize v n < jumpSize v m := hm
          refine ⟨?_, hm.le⟩
          by_contra h0
          exact absurd (P660.jump_pos hn) (by rw [P660.jump_zero h0] at hm; linarith)
      obtain ⟨n, hn, k⟩ := P660.rank_exists hinj hinf (fun n hn m hm => by rw [P660.jump_zero hn]; exact P660.jump_pos hm) hf i
      exact ⟨n, hn, hf n hn, k⟩
  refine ⟨j, hj, ?_, fun l hl e => ?_⟩
  · have hb : BijOn (fun m => (jumpEnumeration v m).getD (0, .left)) {m | jumpSize v (bySize v i) < jumpSize v m}
        {l | IsJump v l ∧ |sideJump v j.2 j.1| < |sideJump v l.2 l.1|} := by
      have hsome : ∀ m, jumpSize v (bySize v i) < jumpSize v m → ∃ l, jumpEnumeration v m = some l := fun m hm => by
        by_contra hn
        have h0 : jumpSize v m = 0 := P660.jump_zero (by rwa [Option.isSome_iff_exists])
        exact absurd (P660.jump_pos hs) (by linarith)
      refine ⟨fun m hm => ?_, fun m hm m' hm' e => ?_, fun l hl => ?_⟩
      · obtain ⟨l, h⟩ := hsome m hm
        have hm : jumpSize v (bySize v i) < jumpSize v m := hm
        rw [P660.jumpSize_eq hj, P660.jumpSize_eq h] at hm
        show (jumpEnumeration v m).getD (0, .left) ∈ _
        rw [h]; exact ⟨(hE.1 l).2 ⟨m, h⟩, hm⟩
      · obtain ⟨l, h⟩ := hsome m hm
        obtain ⟨l', h'⟩ := hsome m' hm'
        simp only [h, h', Option.getD_some] at e
        subst e
        exact hE.2 m m' l h h'
      · obtain ⟨m, h⟩ := (hE.1 l).1 hl.1
        refine ⟨m, ?_, by simp only [h, Option.getD_some]⟩
        show jumpSize v (bySize v i) < jumpSize v m
        rw [P660.jumpSize_eq hj, P660.jumpSize_eq h]; exact hl.2
    rw [← hb.image_eq, hb.injOn.encard_image, ← hr.1.cast_ncard_eq, hr.2]
  · obtain ⟨m, h⟩ := (hE.1 l).1 hl
    have h1 := hv.1 m (bySize v i) (by rw [h]; rfl) hs (by rw [P660.jumpSize_eq hj, P660.jumpSize_eq h, e])
    rw [h1, hj] at h
    exact (Option.some.inj h).symm

theorem hang_of {w : Smp} (h : Explored w) {n : ℕ} {j : ℝ≥0 × S07.Side} {c : S05.PinchDisk S05.D}
    (hj : jumpEnumeration (path w) n = some j) (hc : pc w n = some c) : c.image 0 = (br w).exploration.geometry.trunk j.1 := by
  have hJ := ((P142.isJumpEnumeration.2 (path w)).1 j).2 ⟨n, hj⟩
  have hc' : S07.jumpComponent (br w) j.1 j.2 = some c := by unfold pc at hc; rw [hj] at hc; exact hc
  obtain ⟨k, hk, ht, hs⟩ := component_spec hc'
  obtain ⟨a, e1, e2, e3, e4, e5⟩ := P228.jump_child h.matched hk
  obtain rfl : a = j.2 := P230.toBool_inj (e1.trans hs)
  have := (P491.trunk_jump h.labels ⟨e1, e5, e2, e3, e4, (h.jumps k c hk).1⟩).1
  rw [← ht]; exact this.symm

/-- **`StepAE`.** -/
theorem step_ae (h1 : S44.P5_3) (h2 : S44.TourUnique) (h3 : S44.Q13_fresh) (h4 : S44.Q17_return) (h5 : S44.Q17_clock) (h6 : S44.CritMap_exists)
    (h7 : S44.Q13_dense) (h8 : S44.R_coupling) (h9 : S44.R_marked) (h10 : S44.P5_3_mixed) (h11 : S44.Q13_grid) (h12 : S09.LabelInput_critical)
    (h13 : S44.Q16_source) : StepAE := by
  have r : Roots := P1717.Gap1_of h1 h2 h3 h4 h5
  have f : FitsAE := P1718.Gap2_of h6 h2 h1 h4 r
  have m : ChartsMeas := P1719.Gap3_of r f
  have a : FreshAll := P1720.Gap4_of h3 h6 r f m
  have hM : Meas := ⟨r.1, dsk_meas r, m.1, m.2⟩
  have hD := disks_of r
  have hf := fresh_of r m a
  have hE := explored_ae h1 h10 h12 h13 r.1
  have hR : ∀ᵐ w ∂law, path w ∈ P660.RankSet := by
    have k1 : ∀ᵐ x ∂law.map (fun w => (path w, dsk w)), x.1 ∈ P660.RankSet := by
      rw [hD]; exact Measure.quasiMeasurePreserving_fst.ae P660.rankSet_ae
    exact ae_of_ae_map (r.1.prodMk (AEMeasurable.of_eval (dsk_meas r))) k1
  filter_upwards [disk_ae ae_diskOK, fld_ae ae_loopsIn, kids_ae hM hD hf, hE, f, P1721.Gap5_of r f m, P1722.Gap6_of h6 h7 h5 h8 h9 r f,
    P1724.Gap8_of h1 h10 h2 h3 h4 h11 r f (P1723.Gap7_of r f m a), hR] with w a b c d e f g h k
  refine ⟨step_geometry a b c d e f g h, d.labels.1, ?_, fun n c' hc => ⟨e n c' hc, ⟨(c n).1.read, (c n).1.form, (c n).1.len, (c n).2.1, (c n).2.2⟩⟩,
    fun n j c' hj hc => hang_of d hj hc, sizes_of k d.labels.1.2.1⟩
  show ((path w).2.val 0).1 = _
  rw [d.start]

end CriticalFK.P1943
#print axioms CriticalFK.P1943.step_ae
