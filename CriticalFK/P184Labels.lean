import CriticalFK.P183Labels

/-! U5.B: a sustained height keeps its physical label, and the prefix label is the
continuing frontier label whenever linked approximating contours converge. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P184
open CriticalFK.S07 CriticalFK.S09

/-- U5.B transmission with no hypothesis: every choice for the earlier state is a
choice for the later one. -/
theorem U5_B_transmission_of : S09.U5_B_transmission := by
  intro D b hb a u v h h0 huv hv hh hs
  have hr := P183.sSup_mem_choices hb a
    (P183.choices_nonempty hb a h0 (huv.trans hv) hh (hs u ⟨le_rfl, huv⟩))
  refine P183.point_eq_B hb a ⟨hr.1, hr.2.1.trans huv, hv, hr.2.2.2.1, fun s hx => ?_⟩
  rcases le_total s u with hsu | hsu
  · exact hr.2.2.2.2 s ⟨hx.1, hsu⟩
  · exact hs s ⟨hsu, hx.2⟩

/-- U5.B identification with no named hypothesis: a subsequence of the linked
approximating points converges, and its limit is an admissible prefix choice. -/
theorem U5_B_frontier_of : S09.U5_B_frontier := by
  intro D b hb t c ht hc a h h0 hh hA
  obtain ⟨e, q, u, r, h', hu, hh', hconv, hlink, hq⟩ := hA
  have hm := P183.coordinate_mem hb a true ht
  have hfc := (hb.2.2.2 a).1
  have hpc := (hb.2.2.2 a).2
  simp only [stateCoordinate, ite_true] at hm
  rw [Bstate]
  simp only [stateCoordinate, ite_true]
  set E := contourEnd (branchPath b) a
  set f := contourHeight (branchPath b) a
  set v := contourAfter (branchPath b) a t
  have hE : 0 < E := by linarith [hm.1, hm.2]
  have hmem : ∀ s : ContourTime, (s : ℝ) * E ∈ Icc 0 E := fun s =>
    ⟨mul_nonneg s.2.1 hE.le, mul_le_of_le_one_left hE.le s.2.2⟩
  have hsc : Continuous fun s : ContourTime => (s : ℝ) * E := by fun_prop
  have hF : Continuous fun s : ContourTime => f (s * E) := hfc.comp_continuous hsc hmem
  have hG : Continuous fun s : ContourTime => branchPoint b a (s * E) :=
    hpc.comp_continuous hsc hmem
  obtain ⟨x, -, φ, hφ, hx⟩ := isCompact_univ.tendsto_subseq (x := r) fun _ => mem_univ _
  have hφt := hφ.tendsto_atTop
  -- moving points: approximating values converge to the limiting value
  have key : ∀ (s : ℕ → ContourTime) (y : ContourTime), Tendsto s atTop (𝓝 y) →
      Tendsto (fun n => e (φ n) (s n)) atTop (𝓝 (f (y * E))) := by
    intro s y hs
    have h1 := (hF.tendsto y).comp hs
    refine h1.congr_dist (Metric.tendsto_atTop.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hφt.eventually (hconv ε hε))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
    exact (hN n hn (s n)).1
  have hq' : Tendsto (fun n => q (φ n) (r (φ n))) atTop (𝓝 (branchPoint b a (x * E))) := by
    have h1 := (hG.tendsto x).comp hx
    refine h1.congr_dist (Metric.tendsto_atTop.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hφt.eventually (hconv ε hε))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
    exact (hN n hn (r (φ n))).2
  rw [← tendsto_nhds_unique hq' (hq.comp hφt)]
  have hu' : Tendsto (fun n => (u (φ n) : ℝ)) atTop (𝓝 (v / E)) := hu.comp hφt
  have hxr : Tendsto (fun n => (r (φ n) : ℝ)) atTop (𝓝 (x : ℝ)) :=
    (continuous_subtype_val.tendsto x).comp hx
  have hxv : (x : ℝ) ≤ v / E := le_of_tendsto_of_tendsto' hxr hu' fun n => (hlink (φ n)).1
  have hfx : f (x * E) = h :=
    tendsto_nhds_unique (key _ x hx) ((hh'.comp hφt).congr fun n => ((hlink (φ n)).2.1).symm)
  refine (P183.point_eq_B hb a ⟨(hmem x).1, (le_div_iff₀ hE).1 hxv, hm.2.le, hfx,
    fun s hs => ?_⟩).symm
  have hs0 : 0 ≤ s := (hmem x).1.trans hs.1
  have hy : s / E ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs0 hE.le, (div_le_one hE).2 (hs.2.trans hm.2.le)⟩
  let y : ContourTime := ⟨s / E, hy⟩
  have hyE : (y : ℝ) * E = s := div_mul_cancel₀ s hE.ne'
  have hxy : (x : ℝ) ≤ y := (le_div_iff₀ hE).2 hs.1
  have hyv : (y : ℝ) ≤ v / E := div_le_div_of_nonneg_right hs.2 hE.le
  let s' : ℕ → ContourTime := fun n => max (r (φ n)) (min y (u (φ n)))
  have hs' : Tendsto s' atTop (𝓝 y) := by
    rw [tendsto_subtype_rng]
    have h1 := hxr.max ((tendsto_const_nhds (x := (y : ℝ))).min hu')
    rw [min_eq_left hyv, max_eq_right hxy] at h1
    refine h1.congr fun n => ?_
    have hmono : Monotone (Subtype.val : ContourTime → ℝ) := fun _ _ hab => hab
    simp only [s', hmono.map_max, hmono.map_min]
  have h2 := le_of_tendsto_of_tendsto' (hh'.comp hφt) (key s' y hs') fun n =>
    (hlink (φ n)).2.2 (s' n) (le_max_left _ _) (max_le (hlink (φ n)).1 (min_le_right _ _))
  rwa [hyE] at h2

end CriticalFK.P184
