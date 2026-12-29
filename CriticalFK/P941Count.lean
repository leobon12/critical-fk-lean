import CriticalFK.P941Track
import CriticalFK.P937Disk

/-! P941, part 6 (deterministic): along the disks which approach the sphere, the areas outside the loops and the numbers `bigger` converge; every loop of the
disks with area at least `a` outside comes from such a loop of the sphere. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P941
open S49 P616 P723
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- What is used of the sphere. -/
structure Fine (y : Ball) : Prop where
  simple : y.2.IsSimpleDisjoint
  good : P47.CriticalGood y.1
  null : ∀ L ∈ Lp deletedPlane y.2, S41.area 2 y.1 (flat L.trace) = 0
  fin : mass 2 y.1 < ⊤
  unb : Unbounded y.2
  tiny : P937.Tiny y.2

/-- What is used of a disk. -/
structure Track (y : Ball) (K : ℝ) (c : ℂ) (x : Core) : Prop where
  seen : Seen K c x y
  simple : x.2.IsSimpleDisjoint
  good : P47.CriticalGood x.1
  null : ∀ L ∈ Lp pWin x.2, S41.area 2 x.1 (flat L.trace) = 0

theorem trace_bdd {L : Loop} (hp : pole ∉ L.trace) : ∃ R : ℝ, 0 < R ∧ L.trace ⊆ S43.disk R := by
  have h1 : L.trace ⊆ range (OnePoint.some : ℂ → Sph) := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd hx hp
    | coe z => exact ⟨z, rfl⟩
  have hc : IsCompact {z : ℂ | (OnePoint.some z : Sph) ∈ L.trace} :=
    (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff h1).2 (P170.trace_isCompact L)
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : ℂ)
  refine ⟨max R 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
  obtain ⟨z, rfl⟩ := h1 hx
  exact ⟨z, Metric.ball_subset_ball (le_max_left _ _) (hR hx), rfl⟩

theorem disk_mono {r R : ℝ} (h : r ≤ R) : S43.disk r ⊆ S43.disk R := image_mono (Metric.ball_subset_ball h)

theorem window_ev {L : Loop} (hp : pole ∉ L.trace) {K : ℕ → ℝ} (hK : Tendsto K atTop atTop) : ∀ᶠ j in atTop, L.trace ⊆ S43.disk (Real.exp (K j)) := by
  obtain ⟨R, -, hR⟩ := trace_bdd hp
  filter_upwards [hK.eventually_ge_atTop R] with j hj
  exact hR.trans (disk_mono (by linarith [Real.add_one_le_exp (K j)]))

section one
variable {y : Ball} (Y : Fine y) {a : ℝ}
include Y

/-- A loop with little area outside. -/
theorem outer_loop (ha : 0 < a) : ∃ L ∈ Lp deletedPlane y.2, ar y.1 L < ENNReal.ofReal a := by
  let A : ℕ → Set ℂ := fun n => {z | (n : ℝ) ≤ ‖z‖}
  have mA : ∀ n, MeasurableSet (A n) := fun n => measurableSet_le measurable_const measurable_norm
  have hA : Antitone A := fun n m h z hz => by
    have h1 : (n : ℝ) ≤ m := Nat.cast_le.2 h
    have h2 : (m : ℝ) ≤ ‖z‖ := hz
    exact h1.trans h2
  have h0 : ⋂ n, A n = ∅ := eq_empty_of_forall_notMem fun z hz => by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact (mem_iInter.1 hz n).not_gt hn
  have ht := tendsto_measure_iInter_atTop (μ := S41.area 2 y.1) (fun n => (mA n).nullMeasurableSet) hA
    ⟨0, ((measure_mono (subset_univ _)).trans_lt Y.fin).ne⟩
  rw [h0, measure_empty] at ht
  obtain ⟨n, hn, h1⟩ := ((ht.eventually_lt_const (ENNReal.ofReal_pos.2 ha)).and (eventually_ge_atTop 1)).exists
  obtain ⟨i, hi, hp⟩ := Y.unb n
  have hz : S08.surroundsZero (occurrenceLoop i) := hi ⟨0, Metric.mem_ball_self (by exact_mod_cast h1), rfl⟩
  refine ⟨_, mem_Lp_plane ⟨i, rfl⟩ hz hp, (measure_mono fun z hz => ?_).trans_lt hn⟩
  show (n : ℝ) ≤ ‖z‖
  by_contra hlt
  exact hi ⟨z, mem_ball_zero_iff.2 (not_le.1 hlt), rfl⟩ (Or.inr hz.2)

/-- A loop with nearly all the area outside. -/
theorem inner_loop (ha : ENNReal.ofReal a < mass 2 y.1) : ∃ L ∈ Lp deletedPlane y.2, ENNReal.ofReal a ≤ ar y.1 L := by
  let A : ℕ → Set ℂ := fun n => {z | 1 / ((n : ℝ) + 1) ≤ ‖z‖}
  have hA : Monotone A := fun n m h z hz => by
    have h1 : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ h
    have h2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) h1
    have h3 : 1 / ((n : ℝ) + 1) ≤ ‖z‖ := hz
    exact h2.trans h3
  have h0 : points deletedPlane ⊆ ⋃ n, A n := fun z hz => by
    rw [P626.points_deleted] at hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (show z ≠ 0 from hz))
    exact mem_iUnion.2 ⟨n, hn.le⟩
  have h1 : S41.area 2 y.1 (⋃ n, A n) = mass 2 y.1 :=
    measure_of_measure_compl_eq_zero (measure_mono_null (compl_subset_compl.2 h0) (P617.area_supported y.1))
  have ht := tendsto_measure_iUnion_atTop (μ := S41.area 2 y.1) hA
  rw [h1] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_const_lt ha).exists
  have he : 0 < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨i, h2, h3⟩ := Y.tiny _ he
  have hp := P937.disk_sub h3
  refine ⟨_, mem_Lp_plane ⟨i, rfl⟩ h2 hp, hn.le.trans ?_⟩
  refine measure_mono fun z hz => ?_
  have hnd : pt z ∉ S43.disk (1 / ((n : ℝ) + 1)) := fun ⟨w, hw, e⟩ => by
    rw [show w = z from OnePoint.coe_injective e] at hw
    exact (mem_ball_zero_iff.1 hw).not_ge hz
  refine ⟨?_, ?_⟩
  · rw [P626.points_deleted]
    rintro (rfl : z = 0)
    have : 1 / ((n : ℝ) + 1) ≤ ‖(0 : ℂ)‖ := hz
    rw [norm_zero] at this
    exact this.not_gt he
  · by_contra ho
    by_cases h4 : pt z ∈ (occurrenceLoop i).trace
    · exact hnd (h3 h4)
    · exact hnd (P937.inner_disk he h3 fun h => h.elim h4 ho)

theorem below_big {L M : Loop} (hL : L ∈ Lp deletedPlane y.2) (hM : M ∈ Lp deletedPlane y.2) (h1 : ar y.1 L < ENNReal.ofReal a)
    (h2 : ENNReal.ofReal a ≤ ar y.1 M) : M.trace ⊆ loopInterior L := by
  rcases nested_or Y.simple hM hL (by rintro rfl; exact h1.not_ge h2) with h | h
  · exact h
  · exact absurd (h2.trans (ar_anti Y.simple hL h)) h1.not_ge

theorem Big_finite (ha : 0 < a) {L : Loop} (hL : L ∈ Lp deletedPlane y.2) : (Big a y.1 y.2 L).Finite := by
  obtain ⟨Λ, hΛ, h1⟩ := outer_loop Y ha
  obtain ⟨R, hR0, hR⟩ := trace_bdd (Lp.pole hΛ)
  refine (finite_between (isCompact_closedBall (0 : ℂ) R) Y.simple hL.2.1 (Lp.pole hL)).subset fun M hM => ⟨hM.1, ?_, hM.2.1⟩
  exact ((below_big Y hΛ hM.1 h1 hM.2.2).trans (P937.inner_disk hR0 hR)).trans (image_mono Metric.ball_subset_closedBall)

end one

section seq
variable {y : Ball} (Y : Fine y) {a : ℝ} {K : ℕ → ℝ} {c : ℕ → ℂ} {x : ℕ → Core} (hK : Tendsto K atTop atTop)
  (T : ∀ᶠ j in atTop, Track y (K j) (c j) (x j)) (hm : Tendsto (fun j => mass 2 (x j).1) atTop (𝓝 (mass 2 y.1)))
include Y hK T

theorem image_ev {L : Loop} (hL : L ∈ Lp deletedPlane y.2) : ∀ᶠ j in atTop, mv (c j) L ∈ Lp pWin (x j).2 := by
  filter_upwards [T, window_ev (Lp.pole hL) hK] with j t h
  exact seen_fwd t.seen t.simple Y.simple hL h

include hm

/-- The areas outside converge. -/
theorem ar_tendsto {L : Loop} (hL : L ∈ Lp deletedPlane y.2) : Tendsto (fun j => ar (x j).1 (mv (c j) L)) atTop (𝓝 (ar y.1 L)) := by
  have hs := Lp.simple Y.simple hL
  have h1 := area_split (Or.inr rfl) hs hL.2.2 (Y.null L hL)
  have hf : S41.area 2 y.1 (inside L) ≠ ⊤ := ((measure_mono (subset_univ _)).trans_lt Y.fin).ne
  rw [ENNReal.eq_sub_of_add_eq hf h1.symm]
  refine (ENNReal.Tendsto.sub hm tendsto_const_nhds (Or.inr hf)).congr' ?_
  filter_upwards [T, window_ev (Lp.pole hL) hK, image_ev Y hK T hL] with j t h h2
  have h3 := area_split (Or.inl rfl) (mv_simple (c := c j) hs) h2.2.2 (t.null _ h2)
  rw [inside_seen t.seen t.good Y.good hs h] at h3
  exact (ENNReal.eq_sub_of_add_eq hf h3.symm).symm

variable (ha : 0 < a) (hma : mass 2 y.1 ≠ ENNReal.ofReal a)
include ha hma

/-- **Every loop of the disks with area at least `a` outside comes from such a loop of the sphere.** -/
theorem caught : ∀ᶠ j in atTop, ∀ N ∈ Lp pWin (x j).2, ENNReal.ofReal a ≤ ar (x j).1 N →
    ∃ L ∈ Lp deletedPlane y.2, N = mv (c j) L ∧ ENNReal.ofReal a ≤ ar y.1 L := by
  rcases hma.lt_or_gt with h | h
  · filter_upwards [hm.eventually_lt_const h] with j hj N _ hN
    exact absurd (hN.trans (measure_mono (subset_univ _))) hj.not_ge
  obtain ⟨L₀, hL₀, h0⟩ := inner_loop Y h
  obtain ⟨Λ, hΛ, h1⟩ := outer_loop Y ha
  obtain ⟨R, hR0, hR⟩ := trace_bdd (Lp.pole hΛ)
  let Z : Set Loop := {L | L ∈ Lp deletedPlane y.2 ∧ L.trace ⊆ loopInterior Λ ∧ ar y.1 L < ENNReal.ofReal a}
  have hZ : Z.Finite := by
    refine (finite_between (isCompact_closedBall (0 : ℂ) R) Y.simple hL₀.2.1 (Lp.pole hL₀)).subset fun L hL => ⟨hL.1, ?_, below_big Y hL.1 hL₀ hL.2.2 h0⟩
    exact (hL.2.1.trans (P937.inner_disk hR0 hR)).trans (image_mono Metric.ball_subset_closedBall)
  have hZe : ∀ᶠ j in atTop, ∀ L ∈ Z, ar (x j).1 (mv (c j) L) < ENNReal.ofReal a :=
    (eventually_all_finite hZ).2 fun L hL => (ar_tendsto Y hK T hm hL.1).eventually_lt_const hL.2.2
  filter_upwards [T, window_ev (Lp.pole hΛ) hK, image_ev Y hK T hΛ, (ar_tendsto Y hK T hm hΛ).eventually_lt_const h1, hZe] with j t w hΛ' h2 h3 N hN hA
  have hc := t.seen.scale.1
  have h4 : N.trace ⊆ loopInterior (mv (c j) Λ) := by
    rcases nested_or t.simple hN hΛ' (by rintro rfl; exact h2.not_ge hA) with h | h
    · exact h
    · exact absurd (hA.trans (ar_anti t.simple hΛ' h)) h2.not_ge
  have h5 : N.trace ⊆ S43.disk (‖c j‖ * Real.exp (K j)) :=
    h4.trans (P937.inner_disk (mul_pos (norm_pos_iff.2 hc) (Real.exp_pos _)) (mv_disk hc w))
  obtain ⟨L, hL, -, rfl⟩ := seen_bwd t.seen t.simple Y.simple hN h5
  refine ⟨L, hL, rfl, ?_⟩
  by_contra hlt
  exact (h3 L ⟨hL, (mv_inner hc (Lp.simple Y.simple hΛ) (Lp.pole hΛ)).1 h4, not_le.1 hlt⟩).not_ge hA

variable (hgen : ∀ L ∈ Lp deletedPlane y.2, ar y.1 L ≠ ENNReal.ofReal a)

/-- One inclusion holds for all loops at the same time. -/
theorem Big_sub_ev : ∀ᶠ j in atTop, ∀ L ∈ Lp deletedPlane y.2, Big a (x j).1 (x j).2 (mv (c j) L) ⊆ mv (c j) '' Big a y.1 y.2 L := by
  filter_upwards [T, caught Y hK T hm ha hma] with j t h L hL N hN
  obtain ⟨M, hM, rfl, h1⟩ := h N hN.1 hN.2.2
  exact ⟨M, ⟨hM, (mv_inner t.seen.scale.1 (Lp.simple Y.simple hM) (Lp.pole hM)).1 hN.2.1, h1⟩, rfl⟩

include hgen

/-- **The numbers are finally equal.** -/
theorem Big_ev {L : Loop} (hL : L ∈ Lp deletedPlane y.2) : ∀ᶠ j in atTop, (Big a (x j).1 (x j).2 (mv (c j) L)).encard = (Big a y.1 y.2 L).encard := by
  have hf := Big_finite Y ha hL
  have h1 : ∀ᶠ j in atTop, ∀ M ∈ Big a y.1 y.2 L, mv (c j) M ∈ Lp pWin (x j).2 ∧ ENNReal.ofReal a < ar (x j).1 (mv (c j) M) :=
    (eventually_all_finite hf).2 fun M hM => (image_ev Y hK T hM.1).and
      ((ar_tendsto Y hK T hm hM.1).eventually_const_lt (lt_of_le_of_ne hM.2.2 (hgen M hM.1).symm))
  filter_upwards [T, h1, Big_sub_ev Y hK T hm ha hma] with j t h2 h3
  have hc := t.seen.scale.1
  have he : Big a (x j).1 (x j).2 (mv (c j) L) = mv (c j) '' Big a y.1 y.2 L := by
    refine (h3 L hL).antisymm ?_
    rintro _ ⟨M, hM, rfl⟩
    exact ⟨(h2 M hM).1, (mv_inner hc (Lp.simple Y.simple hM.1) (Lp.pole hM.1)).2 hM.2.1, (h2 M hM).2.le⟩
  rw [he]
  exact InjOn.encard_image fun M hM M' hM' e => mv_inj hc (Lp.simple Y.simple hM.1) (Lp.simple Y.simple hM'.1) e

/-- **The loop with the number `m`**: finally it is the image of the loop of the sphere with this number. -/
theorem select (m : ℕ) : ∀ᶠ j in atTop, ∀ N ∈ Lp pWin (x j).2, ENNReal.ofReal a ≤ ar (x j).1 N → (Big a (x j).1 (x j).2 N).encard = m →
    ∃ L ∈ Lp deletedPlane y.2, N = mv (c j) L ∧ ENNReal.ofReal a ≤ ar y.1 L ∧ (Big a y.1 y.2 L).encard = m := by
  by_cases h : ∃ L ∈ Lp deletedPlane y.2, ENNReal.ofReal a ≤ ar y.1 L ∧ (Big a y.1 y.2 L).encard = m
  · obtain ⟨L, hL, h1, h2⟩ := h
    filter_upwards [T, image_ev Y hK T hL, Big_ev Y hK T hm ha hma hgen hL,
      (ar_tendsto Y hK T hm hL).eventually_const_lt (lt_of_le_of_ne h1 (hgen L hL).symm)] with j t h3 h4 h5 N hN hA hNm
    exact ⟨L, hL, Big.unique t.simple hN h3 hA h5.le hNm (h4.trans h2), h1, h2⟩
  · filter_upwards [caught Y hK T hm ha hma, Big_sub_ev Y hK T hm ha hma] with j h3 h4 N hN hA hNm
    exfalso
    obtain ⟨L, hL, rfl, h1⟩ := h3 N hN hA
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (Big_finite Y ha hL).encard_lt_top.ne
    have h5 : (m : ℕ∞) ≤ n := by
      rw [← hNm, hn]
      exact (encard_le_encard (h4 L hL)).trans (encard_image_le _ _)
    exact h (Big.exists_eq Y.simple n hL h1 hn.symm (by exact_mod_cast h5))

end seq
end CriticalFK.P941
