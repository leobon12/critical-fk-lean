import CriticalFK.P1166Plan
import CriticalFK.P1139Surround
import CriticalFK.P1197
import CriticalFK.P38Dilation
import CriticalFK.P38ShieldEvents

/-! P1242: every ball lies on the bounded side of a wall of the sphere law (`P1166.Gap3`).
In every finite disk the loops around 0 shrink, so almost surely one of them lies in the ball of
radius 2 and surrounds a neighbourhood of 0; this passes to the sphere law with no loss. The
probability that a loop surrounds the ball of radius `r` does not depend on `r` (dilations), and it
tends to one as `r` tends to 0. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1242
open S10 P203 P1166

/-- Loops off the pole with the closed ball of radius `r` on the side away from the pole. -/
def ringLoops (r : ℝ) : Set ST3.Loop :=
  {L | pole ∉ L.trace ∧ Metric.closedBall (0 : ℂ) r ⊆ pt ⁻¹' offRegion L pole}

theorem measurableSet_ringLoops (r : ℝ) : MeasurableSet (ringLoops r) := by
  refine MeasurableSet.inter ?_ ?_
  · exact (((measurable_id.prodMk measurable_const) P170.measurableSet_trace) :
      MeasurableSet {L : ST3.Loop | pole ∈ L.trace}).compl
  · have h1 := measurable_offWall pole
      (P206.measurableSet_side (isCompact_closedBall (0 : ℂ) r) .right)
    have he : {L : ST3.Loop | Metric.closedBall (0 : ℂ) r ⊆ pt ⁻¹' offRegion L pole} =
        offWall pole ⁻¹' {W | Metric.closedBall (0 : ℂ) r ⊆ points (sideWindow W .right)} := by
      ext L
      change _ ↔ Metric.closedBall (0 : ℂ) r ⊆ points (sideWindow (offWall pole L) .right)
      rw [P206.points_side]
      rfl
    change MeasurableSet {L : ST3.Loop | Metric.closedBall (0 : ℂ) r ⊆ pt ⁻¹' offRegion L pole}
    rw [he]
    exact h1

theorem ringLoops_anti {r s : ℝ} (h : r ≤ s) : ringLoops s ⊆ ringLoops r :=
  fun _ hL => ⟨hL.1, (Metric.closedBall_subset_closedBall h).trans hL.2⟩

/-- Collections with a loop around the closed ball of radius `r`. -/
def Ringed (r : ℝ) : Set ST3.LoopCollection :=
  {Γ | ∃ V : ST3.NonconstantLoop, Γ.multiplicity V ≠ 0 ∧ V.val ∈ ringLoops r}

theorem measurableSet_ringed (r : ℝ) : MeasurableSet (Ringed r) :=
  P38.measurableSet_exists_loop (measurableSet_ringLoops r)

theorem ringed_anti {r s : ℝ} (h : r ≤ s) : Ringed s ⊆ Ringed r :=
  fun _ ⟨V, hV, hr⟩ => ⟨V, hV, ringLoops_anti h hr⟩

theorem ringLoops_dilation {a r : ℝ} (ha : 0 < a) {L : ST3.Loop} (hL : L ∈ ringLoops r) :
    L.map (P38.dilationSphere a ha) ∈ ringLoops (a * r) := by
  have hp : P38.dilationSphere a ha pole = pole := P38.dilationSphere_infty a ha
  have h1 := offRegion_map (P38.dilationSphere a ha) L hL.1
  rw [hp] at h1
  constructor
  · rw [P38.loop_map_trace]
    rintro ⟨x, hx, he⟩
    exact hL.1 ((P38.dilationSphere a ha).injective (he.trans hp.symm) ▸ hx)
  · intro z hz
    rw [mem_preimage, h1]
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    refine ⟨pt ((a : ℂ)⁻¹ * z), hL.2 ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
      exact (inv_mul_le_iff₀ ha).2 hz
    · refine (P38.dilationSphere_some a ha _).trans ?_
      rw [mul_inv_cancel_left₀ ha0]
      rfl

theorem ringed_dilation {a r : ℝ} (ha : 0 < a) {Γ : ST3.LoopCollection} (h : Γ ∈ Ringed r) :
    ST3.mapCollection (P38.dilationSphere a ha) Γ ∈ Ringed (a * r) := by
  obtain ⟨V, hV, hr⟩ := h
  obtain ⟨e, he⟩ := ST3.mapCollection_spec (P38.dilationSphere a ha) Γ
  let i : ST3.Occurrence Γ := ⟨(V, 0), Nat.pos_of_ne_zero hV⟩
  refine ⟨(e i).val.1, (Nat.zero_le _).trans_lt (e i).property |>.ne', ?_⟩
  have h1 : (e i).val.1.val = V.val.map (P38.dilationSphere a ha) := he i
  rw [h1]
  exact ringLoops_dilation ha hr

/-- If almost every collection has a loop around some neighbourhood of 0, then almost every
collection has a loop around every ball. -/
theorem ae_ringed {μ : Measure ST3.LoopCollection}
    [IsProbabilityMeasure μ]
    (hinv : ∀ (a : ℝ) (ha : 0 < a), μ.map (ST3.mapCollection (P38.dilationSphere a ha)) = μ)
    (h0 : ∀ᵐ Γ ∂μ, ∃ m : ℕ, Γ ∈ Ringed (1 / ((m : ℝ) + 1))) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ Γ ∂μ, Γ ∈ Ringed r := by
  have hle (m : ℕ) : μ (Ringed (1 / ((m : ℝ) + 1))) ≤ μ (Ringed r) := by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have ha : 0 < r * ((m : ℝ) + 1) := mul_pos hr hm
    conv_rhs => rw [← hinv _ ha]
    rw [Measure.map_apply (ST3.mapCollection_continuous _).measurable (measurableSet_ringed r)]
    refine measure_mono fun Γ hΓ => ?_
    have h1 := ringed_dilation ha hΓ
    rwa [show r * ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) = r by field_simp] at h1
  have hmono : Monotone fun m : ℕ => Ringed (1 / ((m : ℝ) + 1)) := fun m n hmn =>
    ringed_anti (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have h1 : μ (⋃ m : ℕ, Ringed (1 / ((m : ℝ) + 1))) = 1 := by
    refine (prob_compl_eq_zero_iff (MeasurableSet.iUnion fun m => measurableSet_ringed _)).1
      (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [h0] with Γ hΓ
    exact fun hn => hn (mem_iUnion.2 hΓ)
  have h2 : μ (Ringed r) = 1 := le_antisymm prob_le_one (by
    rw [← h1, hmono.measure_iUnion]
    exact iSup_le hle)
  exact (prob_compl_eq_zero_iff (measurableSet_ringed r)).2 h2

/-- A small wall around 0, inside the ball of radius 2. -/
def SmallRing (S : WallSystem) : Prop :=
  ∃ m : ℕ, ∃ W, Occurs S W ∧ W.loop.trace ⊆ S43.disk (((1 : ℕ) : ℝ) + 1) ∧
    W ∈ P1139.around (1 / ((m : ℝ) + 1))

theorem disk_smallRing (hF : S43.U6_1a) (p : Bool) (R : ℕ) :
    ∀ᵐ x ∂mixedDiskSamples p R, SmallRing x.2 := by
  have hU := fieldBall_boundedDisk R
  have he (e : Bool) : ∀ᵐ x ∂(gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map
      (signedDiskSample (fieldBall R) (diskBoundary p e)), SmallRing x.2 := by
    refine (signedDiskSample_embedding hF hU.2 _).ae_map_iff.2 ?_
    have hz : (0 : ℂ) ∈ points (fieldBall R) := by
      rw [points_fieldBall]
      exact Metric.mem_ball_self (by positivity)
    filter_upwards [P1139.ae_good hF hU p e,
      P38.s43_ae_exists_annularCell hF hU (diskBoundary p e) hz one_pos] with k G hk
    obtain ⟨δ, hδ, hc⟩ := hk
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    have hc' : P38.AnnularCell (fieldBall R) (diskBoundary p e) k 0 (1 / ((m : ℝ) + 1))
        (((0 : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_zero, zero_add]
      exact P38.annularCell_mono_inner hm.le hc
    obtain ⟨W, hW, hWr⟩ := P1139.around_of_annular G hc'
    exact ⟨m, W, hW.1, hW.2, hWr⟩
  rw [ae_iff, mixedDiskSamples, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    ae_iff.1 (he false), ae_iff.1 (he true)]
  simp

theorem sphere_smallRing (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample}
    (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q) : ∀ᵐ x ∂Q, SmallRing x.2 := by
  rw [ae_iff]
  refine le_antisymm (P1197.transfer_le hF hg hl 1 (P := SmallRing) ?_
    (Eventually.of_forall fun R => (ae_iff.1 (disk_smallRing hF p R)).le)) bot_le
  rintro S T - - he ⟨m, W, hW, ht, hr⟩
  exact ⟨m, W, (he W ht).1 hW, ht, hr⟩

/-- The side of a valid wall off the pole is the region away from the pole. -/
theorem side_eq {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) {s : Side}
    (hs : pole ∉ W.side s) : W.side s = offRegion W.loop pole := by
  have h := P209.sides hW s
  have hp' : pole ∈ W.side s.opp := by
    have h1 : pole ∈ W.side s ∪ W.side s.opp := by rw [h.union]; exact hp
    exact h1.resolve_left hs
  unfold offRegion
  rw [h.symm.compA hp', ← h.union, union_sdiff_right]
  exact h.disj.sdiff_eq_left.symm

theorem exists_side {W : S10.Wall} (hW : W.Valid) :
    ∃ s, pole ∉ W.side s := by
  have h := P209.sides hW .left
  by_cases hs : pole ∈ W.side .left
  · exact ⟨_, disjoint_left.1 h.disj hs⟩
  · exact ⟨_, hs⟩

/-- **Every compact plane set is surrounded by a wall of the sphere law.** -/
theorem Gap3_of : CriticalFK.P1166.Gap3 := by
  intro hF hM p Q hg hl
  have := hg.probability
  have hm : Measurable fun x : WallSample => unmarked x.2 := measurable_unmarked.comp measurable_snd
  have hprob : IsProbabilityMeasure (Q.map fun x => unmarked x.2) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hinv (a : ℝ) (ha : 0 < a) :
      (Q.map fun x => unmarked x.2).map (ST3.mapCollection (P38.dilationSphere a ha)) =
        Q.map fun x => unmarked x.2 := by
    obtain ⟨ν, hν, he⟩ := hg.cle
    rw [he]
    have h := hM ν hν a 0 0 1 (by simpa using ha.ne') (P38.dilationSphere a ha) fun w _ => by
      rw [P38.dilationSphere_some]
      congr 1
      ring
    exact congrArg Subtype.val h
  have h0 : ∀ᵐ Γ ∂(Q.map fun x => unmarked x.2), ∃ m : ℕ, Γ ∈ Ringed (1 / ((m : ℝ) + 1)) := by
    have hB : MeasurableSet {Γ | ∃ m : ℕ, Γ ∈ Ringed (1 / ((m : ℝ) + 1))} := by
      rw [ofPred_exists]
      exact MeasurableSet.iUnion fun m => measurableSet_ringed _
    refine (ae_map_iff hm.aemeasurable hB).2 ?_
    filter_upwards [hg.valid, hg.avoids_pole, sphere_smallRing hF hg hl] with x hv hp hx
    obtain ⟨m, W, hW, -, t, ht, hpt⟩ := hx
    obtain ⟨n, hn⟩ := id hW
    have hWv : W.Valid := P202.valid_of hv hW
    have hWp := hp W hW
    have hd : 0 < W.loop.diameter :=
      Metric.diam_pos (P209.simple_trace_nontrivial hWv.1) (P209.isClosed_trace _).isCompact.isBounded
    refine ⟨m, ⟨W.loop, hd⟩, ?_, hWp, ?_⟩
    · intro hz
      have h1 := valid_enumerates_unmarked hv ⟨W.loop, hd⟩
      rw [hz, Nat.cast_zero, eq_comm, encard_eq_zero] at h1
      exact eq_empty_iff_forall_notMem.1 h1 n ⟨W, hn, rfl⟩
    · rw [← side_eq hWv hWp hpt, ← P206.points_side, ← P202.sw_eq hWv]
      exact ht
  have h1 := ae_all_iff.2 fun n : ℕ => ae_of_ae_map hm.aemeasurable
    (ae_ringed hinv h0 (r := (n : ℝ) + 1) (by positivity))
  filter_upwards [hg.valid, hg.avoids_pole, h1] with x hv hp hx n
  obtain ⟨V, hV, -, hr⟩ := hx n
  have hen := valid_enumerates_unmarked hv V
  have hne : {n | ∃ W, x.2 n = some W ∧ W.loop = V.val}.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h2
    rw [h2, encard_empty] at hen
    exact hV (by exact_mod_cast hen)
  obtain ⟨j, W, hj, hWV⟩ := hne
  have hW : Occurs x.2 W := ⟨j, hj⟩
  have hWv : W.Valid := P202.valid_of hv hW
  obtain ⟨s, hs⟩ := exists_side hWv
  refine ⟨W, s, hW, hs, ?_⟩
  rw [side_eq hWv (hp W hW) hs, hWV]
  rintro _ ⟨z, hz, rfl⟩
  exact hr (Metric.ball_subset_closedBall hz)

#print axioms Gap3_of

end CriticalFK.P1242
