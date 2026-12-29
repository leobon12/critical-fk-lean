import CriticalFK.P941Order
import CriticalFK.P937Seen
import CriticalFK.P209Sides

/-! P941, part 5 (deterministic): what is carried from the sphere to a disk which agrees with it in a window: areas, loops, order of the loops. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P941
open S49 P616 P723
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- The image of a loop under `z ↦ c z`. -/
def mv (c : ℂ) (L : Loop) : Loop := if hc : c ≠ 0 then L.map (mulS c hc) else L
theorem mv_eq {c : ℂ} (hc : c ≠ 0) (L : Loop) : mv c L = L.map (mulS c hc) := dif_pos hc

variable {K : ℝ} {c : ℂ} {x : Core} {y : Ball} {L M N : Loop}

theorem conf_seen (S : Seen K c x y) : Conf (fun z => c * z) (coreWin K) pWin := by
  have hc := S.scale.1
  apply conf_mul hc
  rw [P937.points_core, P615.points_ringWin]
  rintro z ⟨h1, h2⟩
  refine ⟨norm_pos_iff.2 (mul_ne_zero hc h1), ?_⟩
  rw [norm_mul]
  exact (mul_lt_mul_of_pos_left h2 (norm_pos_iff.2 hc)).trans S.scale.2

theorem area_seen (S : Seen K c x y) (gx : P47.CriticalGood x.1) (gy : P47.CriticalGood y.1) {B : Set ℂ} (hB : B ⊆ points (coreWin K))
    (mB : MeasurableSet B) : S41.area 2 x.1 ((fun z => c * z) '' B) = S41.area 2 y.1 B := by
  have h1 := (P291.ag_chart (conf_seen S) gx).2 B hB mB
  rw [← S.field, P47.criticalChaos_restrict (P937.core_le K) gy, Measure.restrict_apply mB, inter_eq_left.2 hB] at h1
  rw [P291.area_two, P291.area_two, h1]

theorem mv_trace (hc : c ≠ 0) : (mv c L).trace = mulS c hc '' L.trace := by rw [mv_eq hc, mul_trace]
theorem mv_trace_turn (hc : c ≠ 0) : (mv c L).trace = turn c '' L.trace := by rw [mv_trace hc, P937.turn_eq hc]
theorem mv_simple (hs : L.IsSimple) : (mv c L).IsSimple := by
  by_cases hc : c ≠ 0
  · rw [mv_eq hc]; exact mul_simple hs
  · rw [mv, dif_neg hc]; exact hs

theorem mv_disk (hc : c ≠ 0) {R : ℝ} (h : L.trace ⊆ S43.disk R) : (mv c L).trace ⊆ S43.disk (‖c‖ * R) := by
  rw [mv_trace hc]
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨z, hz, rfl⟩ := h hu
  refine ⟨c * z, mem_ball_zero_iff.2 ?_, (mulS_pt z).symm⟩
  rw [norm_mul]
  exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) (norm_pos_iff.2 hc)

theorem mv_inner (hc : c ≠ 0) (hs : M.IsSimple) (hp : pole ∉ M.trace) :
    (mv c L).trace ⊆ loopInterior (mv c M) ↔ L.trace ⊆ loopInterior M := by
  rw [mv_trace hc, mv_eq hc M, (mul_sides hs hp).2]
  exact image_subset_image_iff (mulS c hc).injective

theorem mv_around (hc : c ≠ 0) (hs : L.IsSimple) (hp : pole ∉ L.trace) : S08.surroundsZero (mv c L) ↔ S08.surroundsZero L := by
  have h2 : mulS c hc (pt 0) = pt 0 := by rw [mulS_pt, mul_zero]
  change pt 0 ∈ loopInterior (mv c L) ↔ pt 0 ∈ loopInterior L
  rw [mv_eq hc, (mul_sides hs hp).2]
  constructor
  · rintro ⟨u, hu, e⟩
    rw [← h2] at e
    rwa [← (mulS c hc).injective e]
  · exact fun h => ⟨_, h, h2⟩

theorem mv_inj (hc : c ≠ 0) (hL : L.IsSimple) (hM : M.IsSimple) (e : mv c L = mv c M) : L = M := by
  refine P209.loop_eq_of_trace_eq hL hM ((mulS c hc).injective.image_injective ?_)
  show mulS c hc '' _ = mulS c hc '' _
  rw [← mv_trace hc, ← mv_trace hc, e]

theorem zero_off (h : S08.surroundsZero L) : pt 0 ∉ L.trace := fun h' => h (Or.inl h')

theorem mem_Lp_disk {Γ : LoopCollection} (h : ∃ i : Occurrence Γ, occurrenceLoop i = L) (h0 : S08.surroundsZero L) {R : ℝ} (hR : R ≤ 1)
    (hd : L.trace ⊆ S43.disk R) : L ∈ Lp pWin Γ := by
  refine ⟨h, h0, fun u hu => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hd hu
  refine ⟨z, P603.mem_p.2 ⟨norm_pos_iff.2 ?_, (mem_ball_zero_iff.1 hz).trans_le hR⟩, rfl⟩
  rintro rfl
  exact zero_off h0 hu

theorem mem_Lp_plane {Γ : LoopCollection} (h : ∃ i : Occurrence Γ, occurrenceLoop i = L) (h0 : S08.surroundsZero L) (hp : pole ∉ L.trace) :
    L ∈ Lp deletedPlane Γ := by
  refine ⟨h, h0, fun u hu => ?_⟩
  induction u using OnePoint.rec with
  | infty => exact (hp hu).elim
  | coe z =>
    refine ⟨z, (P626.points_deleted ▸ ?_ : z ∈ points deletedPlane), rfl⟩
    rintro (rfl : z = 0)
    exact zero_off h0 hu

/-- A loop of the sphere in the window is seen in the disk. -/
theorem seen_fwd (S : Seen K c x y) (hx : x.2.IsSimpleDisjoint) (hy : y.2.IsSimpleDisjoint) (hL : L ∈ Lp deletedPlane y.2)
    (hd : L.trace ⊆ S43.disk (Real.exp K)) : mv c L ∈ Lp pWin x.2 := by
  have hc := S.scale.1
  have hs := Lp.simple hy hL
  have hp := Lp.pole hL
  obtain ⟨⟨i, rfl⟩, h0, -⟩ := hL
  obtain ⟨β, hβ⟩ := S.loops
  refine mem_Lp_disk ⟨(β ⟨i, hd⟩).1, ?_⟩ ((mv_around hc hs hp).2 h0) S.scale.2.le (mv_disk hc hd)
  apply P209.loop_eq_of_trace_eq (hx.1 _) (mv_simple hs)
  rw [mv_trace_turn hc]
  exact hβ ⟨i, hd⟩

/-- A loop of the disk in the window comes from the sphere. -/
theorem seen_bwd (S : Seen K c x y) (hx : x.2.IsSimpleDisjoint) (hy : y.2.IsSimpleDisjoint) (hN : N ∈ Lp pWin x.2)
    (hd : N.trace ⊆ S43.disk (‖c‖ * Real.exp K)) : ∃ L ∈ Lp deletedPlane y.2, L.trace ⊆ S43.disk (Real.exp K) ∧ N = mv c L := by
  have hc := S.scale.1
  have hs := Lp.simple hx hN
  obtain ⟨⟨i', rfl⟩, h0, -⟩ := hN
  obtain ⟨β, hβ⟩ := S.loops
  obtain ⟨⟨i, hi⟩, hii⟩ := β.surjective ⟨i', hd⟩
  have hM := hβ ⟨i, hi⟩
  rw [hii] at hM
  have hp := P937.disk_sub hi
  have e : occurrenceLoop i' = mv c (occurrenceLoop i) := by
    apply P209.loop_eq_of_trace_eq hs (mv_simple (hy.1 i))
    rw [mv_trace_turn hc]; exact hM
  exact ⟨_, mem_Lp_plane ⟨i, rfl⟩ ((mv_around hc (hy.1 i) hp).1 (e ▸ h0)) hp, hi, e⟩

theorem inside_seen (S : Seen K c x y) (gx : P47.CriticalGood x.1) (gy : P47.CriticalGood y.1) (hs : L.IsSimple)
    (hd : L.trace ⊆ S43.disk (Real.exp K)) : S41.area 2 x.1 (inside (mv c L)) = S41.area 2 y.1 (inside L) := by
  have hp := P937.disk_sub hd
  rw [mv_eq S.scale.1, mul_inside hs hp]
  exact area_seen S gx gy (P937.inside_core hd) (inside_meas hs hp)

/-- **The core at the same root is the same**, and the charts of the insides differ by the factor `c`. -/
theorem core_seen (S : Seen K c x y) (hs : L.IsSimple) (h0 : S08.surroundsZero L) (hd : L.trace ⊆ S43.disk (Real.exp K)) {q : ℂ} {O O' : Rim} {I I' : Core}
    (H : LoopHole pWin (pt 1) x.1 x.2 (mv c L) q O I) (H' : LoopHole deletedPlane pole y.1 y.2 L (c⁻¹ * q) O' I') {b b' : ℂ → ℂ}
    (hb : RingChart 0 (inside (mv c L)) (flat (mv c L).trace) q b) (hb' : RingChart 0 (inside L) (flat L.trace) (c⁻¹ * q) b') :
    I.1 = I'.1 ∧ EqOn b (fun z => c * b' z) (ring 0 ∪ S04.boundaryCircle) := by
  have hc := S.scale.1
  have hp := P937.disk_sub hd
  have hsM := mv_simple (c := c) hs
  have hpM := P937.disk_sub (mv_disk hc hd)
  have h0M := (mv_around hc hs hp).2 h0
  have hback : ∀ A : Set ℂ, (fun z => c⁻¹ * z) '' ((fun z => c * z) '' A) = A := fun A => by
    rw [image_image]
    simp only [inv_mul_cancel_left₀ hc, image_id']
  have hsc : ∀ {a : ℂ → ℂ}, RingChart 0 (inside (mv c L)) (flat (mv c L).trace) q a → RingChart 0 (inside L) (flat L.trace) (c⁻¹ * q) (fun z => c⁻¹ * a z) :=
    fun {a} ha => by
      have h := ringChart_mul ha (inv_ne_zero hc)
      rwa [mv_eq hc, mul_inside hs hp, hback, mul_trace, flat_mul, hback] at h
  have hu : ∀ {a a' : ℂ → ℂ}, RingChart 0 (inside L) (flat L.trace) (c⁻¹ * q) a → RingChart 0 (inside L) (flat L.trace) (c⁻¹ * q) a' →
      EqOn a a' (ring 0 ∪ S04.boundaryCircle) := fun h h' => P612.inner_chart_unique hs hp h0 h h'
  refine ⟨?_, fun z hz => ?_⟩
  · obtain ⟨a, ha, hI, -⟩ := H.inner
    obtain ⟨a', ha', hI', -⟩ := H'.inner
    have hcore : Conf (fun z => c⁻¹ * a z) pWin (coreWin K) := P626.ringChart_conf (hsc ha) (P937.inside_core hd)
    have h1 : I.1 = chg 2 pWin (fun z => c⁻¹ * a z) y.1 := by
      rw [← MoT.S03S2.chg_rest 2 hcore (P937.core_le K), S.field, chg_comp 2 (conf_seen S) hcore, hI]
      refine MoT.S03S2.chg_congr' 2 (fun z _ => ?_) _
      exact (mul_inv_cancel_left₀ hc (a z)).symm
    rw [h1, hI']
    refine MoT.S03S2.chg_congr' 2 (fun z hz => ?_) _
    rw [P615.points_ringWin] at hz
    exact hu (hsc ha) ha' (Or.inl hz)
  · have h := hu (hsc hb) hb' hz
    show b z = c * b' z
    rw [← h]
    exact (mul_inv_cancel_left₀ hc (b z)).symm

end CriticalFK.P941
