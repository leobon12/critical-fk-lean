import CriticalFK.P1022StoppedDefs
import CriticalFK.P1022Coalesce
import CriticalFK.P1022Variation
import CriticalFK.P1019Lattice

/-! Uniform common cells from three single-hierarchy stopping estimates.
The two stopping indices are never chosen from each other's observations.
Alignment offsets are inserted pointwise after the probability estimate. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1022
open S10 P801 P203 P38

theorem height_lattice_iff (p e f : Bool) (u v s : ℤ) :
    diskBoundary p e + (u : ℝ) * (2 * heightGap) =
      diskBoundary p f + (v : ℝ) * (2 * heightGap) - (s : ℝ) * commonPeriod ↔
      u + (if e then 1 else 0) = v + (if f then 1 else 0) - 2 * s := by
  have hg : heightGap ≠ 0 := heightGap_pos.ne'
  have he : (diskBoundary p e + (u : ℝ) * (2 * heightGap)) -
      (diskBoundary p f + (v : ℝ) * (2 * heightGap) - (s : ℝ) * commonPeriod) =
      (((u + (if e then 1 else 0) - (v + (if f then 1 else 0) - 2 * s) : ℤ) : ℝ) * 2) *
        heightGap := by
    cases p <;> cases e <;> cases f <;>
      simp [diskBoundary, integerHeight, commonPeriod] <;> ring
  rw [← sub_eq_zero, he, mul_eq_zero, or_iff_left hg, mul_eq_zero,
    or_iff_left (by norm_num : (2 : ℝ) ≠ 0), Int.cast_eq_zero, sub_eq_zero]

theorem uniformCommonCells_of_stopped (hF : S43.U6_1a) (hB : BoundaryComparison)
    (hw : StoppedWalks) (hi : StoppedInradius) (ho : StoppedOutradius) :
    UniformCommonCells := by
  intro p r ε hr hε
  let δ := ε / 6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨b, hb, hinner0⟩ := hi δ hδ 0
  obtain ⟨C, hC, M, houter⟩ := ho δ b hδ hb
  obtain ⟨m, hm⟩ := coalesce_localized_offsets M hδ
  obtain ⟨d, hd, hinnerm⟩ := hi δ hδ m
  let a := r / d + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hrad : r ≤ a * d := by dsimp [a]; rw [add_mul, div_mul_cancel₀ _ hd.ne']; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max r a) (a * C))
  have hrn : r < (n : ℝ) + 1 := by
    have := (le_max_left r a).trans (le_max_left (max r a) (a * C)); linarith
  have han : a < (n : ℝ) + 1 := by
    have := (le_max_right r a).trans (le_max_left (max r a) (a * C)); linarith
  have hCn : a * C ≤ (n : ℝ) + 1 := by have := le_max_right (max r a) (a * C); linarith
  refine ⟨n, n + 1, hrn, Nat.lt_succ_self n, ?_⟩
  intro R T hR hT e f P flags G hA
  letI : MeasurableSpace (DiskPair R T) := Prod.instMeasurableSpace
  letI := hA.probability
  have haR : a < (R : ℝ) + 1 := han.trans_le (by exact_mod_cast Nat.add_le_add_right (Nat.le_of_succ_le hR) 1)
  have haT : a < (T : ℝ) + 1 := han.trans_le (by exact_mod_cast Nat.add_le_add_right (Nat.le_of_succ_le hT) 1)
  have hlaw := fullGibbs_field hF hA.left
  have hrlaw := fullGibbs_field hF hA.right
  obtain ⟨q, hq, hqreg⟩ := hw a ha R haR (diskBoundary p e)
  obtain ⟨w, hw', hwreg⟩ := hw a ha T haT (diskBoundary p f)
  let Q := fun j (x : DiskPair R T) => points (stoppedDomain a (fieldBall R) (diskBoundary p e) x.1 j)
  let W := fun j (x : DiskPair R T) => points (stoppedDomain a (fieldBall T) (diskBoundary p f) x.2 j)
  obtain ⟨Z, hZ, hZprob, hcoal⟩ := hm (DiskPair R T) inferInstance P Q W
    (fun j x => q j x.1) (fun j x => w j x.2)
    (fairSteps_comp measurable_fst hlaw hq) (fairSteps_comp measurable_snd hrlaw hw')
  let A₀ : Set (DiskPair R T) := {x | ¬ Metric.closedBall (0 : ℂ) (a * b) ⊆ Q 0 x}
  let B₀ : Set (DiskPair R T) := {x | ¬ Metric.closedBall (0 : ℂ) (a * b) ⊆ W 0 x}
  let A₁ : Set (DiskPair R T) := {x | ¬ (Q 0 x ⊆ Metric.ball 0 (a * C) ∧ Q M x ⊆ Metric.ball 0 (a * b))}
  let B₁ : Set (DiskPair R T) := {x | ¬ (W 0 x ⊆ Metric.ball 0 (a * C) ∧ W M x ⊆ Metric.ball 0 (a * b))}
  let A₂ : Set (DiskPair R T) := {x | ¬ Metric.closedBall (0 : ℂ) (a * d) ⊆ Q m x}
  have hA₀ : P A₀ ≤ ENNReal.ofReal δ := by
    have hh := Measure.le_map_apply (μ := P) measurable_fst.aemeasurable
      {h | ¬ Metric.closedBall (0 : ℂ) (a * b) ⊆ points (stoppedDomain a (fieldBall R) (diskBoundary p e) h 0)}
    rw [hlaw] at hh
    exact hh.trans (hinner0 a ha R haR _)
  have hB₀ : P B₀ ≤ ENNReal.ofReal δ := by
    have hh := Measure.le_map_apply (μ := P) measurable_snd.aemeasurable
      {h | ¬ Metric.closedBall (0 : ℂ) (a * b) ⊆ points (stoppedDomain a (fieldBall T) (diskBoundary p f) h 0)}
    rw [hrlaw] at hh
    exact hh.trans (hinner0 a ha T haT _)
  have hA₁ : P A₁ ≤ ENNReal.ofReal δ := by
    have hh := Measure.le_map_apply (μ := P) measurable_fst.aemeasurable
      {h | ¬ (points (stoppedDomain a (fieldBall R) (diskBoundary p e) h 0) ⊆ Metric.ball 0 (a * C) ∧
        points (stoppedDomain a (fieldBall R) (diskBoundary p e) h M) ⊆ Metric.ball 0 (a * b))}
    rw [hlaw] at hh
    exact hh.trans (houter a ha R haR _)
  have hB₁ : P B₁ ≤ ENNReal.ofReal δ := by
    have hh := Measure.le_map_apply (μ := P) measurable_snd.aemeasurable
      {h | ¬ (points (stoppedDomain a (fieldBall T) (diskBoundary p f) h 0) ⊆ Metric.ball 0 (a * C) ∧
        points (stoppedDomain a (fieldBall T) (diskBoundary p f) h M) ⊆ Metric.ball 0 (a * b))}
    rw [hrlaw] at hh
    exact hh.trans (houter a ha T haT _)
  have hA₂ : P A₂ ≤ ENNReal.ofReal δ := by
    have hh := Measure.le_map_apply (μ := P) measurable_fst.aemeasurable
      {h | ¬ Metric.closedBall (0 : ℂ) (a * d) ⊆ points (stoppedDomain a (fieldBall R) (diskBoundary p e) h m)}
    rw [hlaw] at hh
    exact hh.trans (hinnerm a ha R haR _)
  have hstar := (hB.2 (DiskPair R T) _ _ flags P (fieldBall R) (fieldBall T)
    (fieldBall n) (fieldBall_boundedDisk R) (fieldBall_boundedDisk T)
    (diskBoundary p e) (diskBoundary p f) Prod.fst Prod.snd _ _ G hA).1
  rw [← hlaw] at hqreg
  rw [← hrlaw] at hwreg
  have hsub : P (MissingCell p e f r n R T) ≤ P (Gᶜ ∪ (A₀ ∪ (B₀ ∪ (A₁ ∪ (B₁ ∪ (A₂ ∪ Z)))))) := by
    apply measure_mono_ae
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hqreg,
      ae_of_ae_map measurable_snd.aemeasurable hwreg, hA.aligned, hstar, hcoal]
      with x hqreg hwreg hal hs hc
    intro hbad
    by_contra hnot
    have hG : x ∈ G := by simpa only [mem_union, mem_compl_iff, not_or, not_not] using
      (show ¬ x ∈ Gᶜ from fun hh => hnot (Or.inl hh))
    have hxA₀ : Metric.closedBall (0 : ℂ) (a * b) ⊆ Q 0 x := by
      by_contra hh; exact hnot (Or.inr (Or.inl hh))
    have hxB₀ : Metric.closedBall (0 : ℂ) (a * b) ⊆ W 0 x := by
      by_contra hh; exact hnot (Or.inr (Or.inr (Or.inl hh)))
    have hxA₁ : Q 0 x ⊆ Metric.ball 0 (a * C) ∧ Q M x ⊆ Metric.ball 0 (a * b) := by
      by_contra hh; exact hnot (Or.inr (Or.inr (Or.inr (Or.inl hh))))
    have hxB₁ : W 0 x ⊆ Metric.ball 0 (a * C) ∧ W M x ⊆ Metric.ball 0 (a * b) := by
      by_contra hh; exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))
    have hxA₂ : Metric.closedBall (0 : ℂ) (a * d) ⊆ Q m x := by
      by_contra hh; exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))
    have hxZ : x ∉ Z := fun hh => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh))))))
    have hQO : stoppedDomain a (fieldBall R) (diskBoundary p e) x.1 0 ≤ fieldBall n := by
      change Q 0 x ⊆ points (fieldBall n)
      rw [points_fieldBall]
      exact hxA₁.1.trans (Metric.ball_subset_ball hCn)
    have hWO : stoppedDomain a (fieldBall T) (diskBoundary p f) x.2 0 ≤ fieldBall n := by
      change W 0 x ⊆ points (fieldBall n)
      rw [points_fieldBall]
      exact hxB₁.1.trans (Metric.ball_subset_ball hCn)
    obtain ⟨al⟩ := hal hG
    obtain ⟨hsQ, hsW, -⟩ := hs hG al
    have hWQ : ∀ j i, W j x ⊆ Q i x → w j x.2 + ((if f then 1 else 0) - 2 * al.shift) ≠
        q i x.1 + (if e then 1 else 0) → W j x ⊆ Q (i + 1) x := by
      intro j i hh hn
      apply stopped_star hqreg.1 hwreg.1 hsQ hQO hWO j i hh
      rw [hqreg.2, hwreg.2]
      apply P1019.height_gap_of_multiple
        (P1019.aligned_height_multiple al.shift (P1019.diskBoundary_same_lattice p e f)
          ⟨q i x.1, rfl⟩ ⟨w j x.2, rfl⟩)
      intro he
      have he' := (height_lattice_iff p e f (q i x.1) (w j x.2) al.shift).1 he
      exact hn (by omega)
    have hQW : ∀ j i, Q i x ⊆ W j x → q i x.1 + (if e then 1 else 0) ≠
        w j x.2 + ((if f then 1 else 0) - 2 * al.shift) → Q i x ⊆ W (j + 1) x := by
      intro j i hh hn
      apply stopped_star hwreg.1 hqreg.1 hsW hWO hQO i j hh
      rw [hwreg.2, hqreg.2]
      have hmultiple := P1019.aligned_height_multiple (-al.shift)
        (P1019.diskBoundary_same_lattice p f e) ⟨w j x.2, rfl⟩ ⟨q i x.1, rfl⟩
      apply P1019.height_gap_of_multiple
        (by simpa only [Int.cast_neg, neg_mul] using hmultiple)
      intro he
      have he' := (height_lattice_iff p e f (q i x.1) (w j x.2) al.shift).1 (by linarith)
      exact hn (by omega)
    obtain ⟨j, hj, i, hi, he⟩ := hc (if e then 1 else 0) ((if f then 1 else 0) - 2 * al.shift)
      hqreg.1.2 hwreg.1.2 hWQ hQW
      ⟨M, le_rfl, hxB₁.2.trans (Metric.ball_subset_closedBall.trans hxA₀)⟩
      ⟨M, le_rfl, hxA₁.2.trans (Metric.ball_subset_closedBall.trans hxB₀)⟩ hxZ
    apply hbad
    refine ⟨stoppedAddress a (fieldBall R) (diskBoundary p e) x.1 i,
      stoppedAddress a (fieldBall T) (diskBoundary p f) x.2 j,
      (hqreg.1.1 i).1, (hwreg.1.1 j).1, ?_, ?_, ?_⟩
    · exact SetLike.coe_injective he.symm
    · exact (Metric.closedBall_subset_closedBall hrad).trans
        (hxA₂.trans (stoppedDomain_antitone a _ _ _ hi))
    · exact (stoppedDomain_antitone a _ _ _ (Nat.zero_le i)).trans hQO
  calc
    _ ≤ P (Gᶜ ∪ (A₀ ∪ (B₀ ∪ (A₁ ∪ (B₁ ∪ (A₂ ∪ Z)))))) := hsub
    _ ≤ P Gᶜ + (P A₀ + (P B₀ + (P A₁ + (P B₁ + (P A₂ + P Z))))) := by
      refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
      refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
      refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
      refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
      refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
      exact measure_union_le _ _
    _ ≤ P Gᶜ + (ENNReal.ofReal δ + (ENNReal.ofReal δ + (ENNReal.ofReal δ +
        (ENNReal.ofReal δ + (ENNReal.ofReal δ + ENNReal.ofReal δ))))) := by
      gcongr
    _ = P Gᶜ + ENNReal.ofReal ε := by
      congr 1
      rw [← ENNReal.ofReal_add hδ.le hδ.le,
        ← ENNReal.ofReal_add hδ.le (by positivity),
        ← ENNReal.ofReal_add hδ.le (by positivity),
        ← ENNReal.ofReal_add hδ.le (by positivity),
        ← ENNReal.ofReal_add hδ.le (by positivity)]
      congr 1
      dsimp [δ]
      ring

end CriticalFK.P1022
