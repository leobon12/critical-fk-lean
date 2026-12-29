import CriticalFK.P2208Disk
import CriticalFK.P2206
import CriticalFK.P2207
import IGBlueprint.Lib.N72_0FinTwn

/-! P2208: **`P2040.Gap3`** (what is left is tame, also without finitely many closed loops). On the sphere the circle with the exploration up to the time u is a locally connected continuum, so its complement
is tame (`P2208.tame_compl`); what is left is an open and closed part of it (`left_part`). A closed loop is a closed disk, so its complement is tame; loops are apart, and tameness is local (`tame_minus`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2208
open I01 S07 P1862 P2207
open K13 (Data IsExploration)
open P1552 (Full Visits Visited Tour life track jump piece)
open P2040 (Tame)

section
variable {f : ℂ → Sph} (E : P229.Emb f)
include E

/-- **The image of the disk without a path from the circle is tame.** -/
theorem tame_disk (hO : IsOpen (f '' Metric.ball 0 1)) (η : C(unitInterval, ℂ)) (h1 : range η ⊆ Metric.closedBall 0 1) (h0 : ‖η 0‖ = 1) :
    Tame (f '' (Metric.ball 0 1 \ range η)) := by
  have hwb : P103.wall η ⊆ Metric.closedBall 0 1 := union_subset Metric.sphere_subset_closedBall h1
  have hwc := P103.wall_compact η
  have hF : IsCompact (f '' P103.wall η) := hwc.image E.cont
  have hconn : IsConnected (P103.wall η) := by
    refine IsConnected.union ⟨η 0, mem_sphere_zero_iff_norm.2 h0, mem_range_self _⟩ ?_ (isConnected_range η.continuous)
    exact isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one
  have hn : (f '' P103.wall η).Nontrivial := by
    refine ⟨f 1, mem_image_of_mem _ (Or.inl (by simp)), f (-1), mem_image_of_mem _ (Or.inl (by simp)), fun e => ?_⟩
    have := E.inj (by simp) (by simp) e
    norm_num at this
  have hl : LocallyConnectedSpace (f '' P103.wall η) := by
    have h2 := P103.wall_loc η
    have h3 : LocallyConnectedSpace (P103.wall η) :=
      (P103.pt_emb.isEmbedding.homeomorphImage (P103.wall η)).symm.isQuotientMap.isCoinducing.locallyConnectedSpace
    have h4 : CompactSpace (P103.wall η) := isCompact_iff_compactSpace.1 hwc
    have h5 := MoT.S31T.locallyConnectedSpace_range_sph (f := fun z : P103.wall η => f z) (E.cont.comp continuous_subtype_val)
    have h6 : range (fun z : P103.wall η => f z) = f '' P103.wall η := by ext z; simp
    rwa [h6] at h5
  have hop : IsOpen (f '' (Metric.ball 0 1 \ range η)) := open_img E hO sdiff_subset (Metric.isOpen_ball.sdiff (isCompact_range η.continuous).isClosed)
  refine tame_part (tame_compl hF (hconn.image _ E.cont.continuousOn) hn hl) ?_ hop ?_
  · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩ ⟨v, hv, e⟩
    obtain rfl := E.inj (hwb hv) (Metric.ball_subset_closedBall hz) e
    rcases hv with hv | hv
    · have := mem_ball_zero_iff.1 hz
      rw [mem_sphere_zero_iff_norm.1 hv] at this; exact lt_irrefl _ this
    · exact hz' hv
  · have e : (f '' P103.wall η)ᶜ \ f '' (Metric.ball 0 1 \ range η) = (f '' Metric.closedBall 0 1)ᶜ := by
      ext z
      constructor
      · rintro ⟨k1, k2⟩ ⟨w, hw, rfl⟩
        rcases (mem_closedBall_zero_iff.1 hw).eq_or_lt with h | h
        · exact k1 ⟨w, Or.inl (mem_sphere_zero_iff_norm.2 h), rfl⟩
        · exact k2 ⟨w, ⟨mem_ball_zero_iff.2 h, fun k => k1 ⟨w, Or.inr k, rfl⟩⟩, rfl⟩
      · intro k
        exact ⟨fun k' => k (image_mono hwb k'), fun k' => k (image_mono (sdiff_subset.trans Metric.ball_subset_closedBall) k')⟩
    rw [e]
    exact ((isCompact_closedBall (0 : ℂ) 1).image E.cont).isClosed.isOpen_compl

omit E in
/-- **The complement of a closed disk is tame.** -/
theorem tame_ball {φ : ℂ → Sph} (hφ : ContinuousOn φ (Metric.closedBall 0 1)) (hn : (φ '' Metric.closedBall 0 1).Nontrivial) : Tame (φ '' Metric.closedBall 0 1)ᶜ := by
  have hK := isCompact_closedBall (0 : ℂ) 1
  refine tame_compl (hK.image_of_continuousOn hφ) (((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩).image _ hφ) hn ?_
  have h4 : CompactSpace (Metric.closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.1 hK
  have h3 : LocallyConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Lib.SphereRiemann.locallyConnectedSpace_of_locConn (Lib.N25_6Land.locConn_of_convex (convex_closedBall _ _))
  have h5 := MoT.S31T.locallyConnectedSpace_range_sph (f := fun z : Metric.closedBall (0 : ℂ) 1 => φ z) (continuousOn_iff_continuous_domRestrict.1 hφ)
  have h6 : range (fun z : Metric.closedBall (0 : ℂ) 1 => φ z) = φ '' Metric.closedBall 0 1 := by ext z; simp
  rwa [h6] at h5
end

/-! ### One caller -/
section
variable {r : P1832.Tour} {n : ℕ} (R : Read r.2 n (marks r n) (height r n) (filling r n)) (N : P2206.Nice r n) (T : Traced (marks r n) (height r n) (filling r n))
include R

theorem free_open {j : ℕ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j) : IsOpen (P2040.free r.2 n j u) := by
  rw [free_eq R hu]
  refine open_img R.emb R.opn sdiff_subset (Metric.isOpen_ball.sdiff (hull_closed (R.board.sound j) ?_))
  rwa [life_eq R] at hu

include T in
theorem tame_free {j : ℕ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j) : Tame (P2040.free r.2 n j u) := by
  have S := R.board.sound j
  have hu' : (u : ℝ≥0∞) < lf (sm (marks r n) (height r n) (filling r n) j) := by rwa [life_eq R] at hu
  obtain ⟨k1, k2⟩ := left_part S hu' (T j u hu')
  have ho := free_open R hu
  rw [free_eq R hu] at ho ⊢
  set p := sm (marks r n) (height r n) (filling r n) j
  have hr := P103.range_pathTo p.1 S.good.tame (S05.completeAt 2 p.1 p.2 u)
  have ht := tame_disk R.emb R.opn (P103.pathTo p.1 S.good.tame (S05.completeAt 2 p.1 p.2 u))
    (by rw [hr]; rintro _ ⟨s, -, rfl⟩; exact mem_closedBall_zero_iff.2 (P100.trace_le S.solid.fine.fair S.good.marks _))
    (by
      have e : P103.pathTo p.1 S.good.tame (S05.completeAt 2 p.1 p.2 u) 0 = S05.parentTrace p.1 p.2 0 := congrArg (S05.parentTrace p.1 p.2) (zero_mul _)
      rw [e]; exact P112.trace_zero S.good.marks S.good.tame S.good.start)
  rw [hr] at ht
  refine tame_part ht (image_mono k1) ho ?_
  have e : ∀ A B : Set ℂ, A ⊆ Metric.closedBall 0 1 → B ⊆ A → (K13.quantum r.2.1 n).embed '' A \ (K13.quantum r.2.1 n).embed '' B = (K13.quantum r.2.1 n).embed '' (A \ B) := by
    intro A B hA hB
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, k⟩; exact ⟨w, ⟨hw, fun k' => k ⟨w, k', rfl⟩⟩, rfl⟩
    · rintro ⟨w, ⟨hw, k⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, fun ⟨v, hv, e⟩ => k (R.emb.inj (hA (hB hv)) (hA hw) e ▸ hv)⟩
  rw [e _ _ (sdiff_subset.trans Metric.ball_subset_closedBall) k1]
  exact open_img R.emb R.opn (sdiff_subset.trans sdiff_subset) k2

/-- **A closed loop is a closed disk.** -/
theorem tame_loop {A : Set Sph} (hA : A ∈ P2040.loops r.2 n) : Tame (closure A)ᶜ := by
  obtain ⟨j, σ, u, h0, hu, hj, rfl⟩ := hA
  have hJ := isJump_iff R h0 hu hj.ne'
  obtain ⟨k, d, x, A⟩ := At.of_jump (R.board.sound j) hJ
  obtain ⟨hC, -⟩ := P228.child_spec (R.board.sound j).good A.off
  have e : closure (piece r.2 n j σ u) = (fun z => (K13.quantum r.2.1 n).embed (d.chart z)) '' Metric.closedBall 0 1 := by
    rw [piece_eq R, closure_img R.emb (pc_ball R j hJ), A.born, ← hC.img, image_image]
  rw [e]
  refine tame_ball (R.emb.cont.comp_continuousOn hC.cont) ?_
  have hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, d.chart z ∈ Metric.closedBall (0 : ℂ) 1 := fun z hz =>
    pc_ball R j hJ (by rw [A.set]; exact mem_image_of_mem _ hz)
  have h1 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have h2 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  refine ⟨_, mem_image_of_mem _ (Metric.ball_subset_closedBall h1), _, mem_image_of_mem _ (Metric.ball_subset_closedBall h2), fun k => ?_⟩
  have := hC.bij.injOn h1 h2 (R.emb.inj (hb _ h1) (hb _ h2) k)
  norm_num at this

include N T in
/-- **What is left without finitely many closed loops.** -/
theorem tame_caller {j : ℕ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j) {S : Set (Set Sph)} (hS : S.Finite) (hs : S ⊆ P2040.loops r.2 n) :
    Tame (P2040.free r.2 n j u \ ⋃ A ∈ S, closure A) := by
  have key := tame_minus (free_open R hu) (tame_free R T hu) (hS.image closure) (by rintro _ ⟨A, -, rfl⟩; exact isClosed_closure)
    (by
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
      exact N.apart (hs hA) (hs hB) fun e => hne (by rw [e]))
    (by
      rintro _ ⟨A, hA, rfl⟩
      by_cases hf : A ∈ P2040.found r.2 n j u
      · exact Or.inr (disjoint_left.2 fun z hz k => k.2 (Or.inr (mem_biUnion hf hz)))
      · refine Or.inl fun z hz => ⟨?_, ?_⟩
        · obtain ⟨i, hi, e⟩ := N.loop_ring (hs hA)
          have hz' : z ∈ closure ((K13.quantum r.2.1 n).embed '' P2206.lp (height r n) (filling r n) i) := by rw [e] at hz; exact hz
          rw [closure_img R.emb ((N.sub_ball hi).trans Metric.ball_subset_closedBall)] at hz'
          rw [region_eq']
          exact image_mono (N.loopy.loops.ins i hi) hz'
        · rintro (⟨v, hv, rfl⟩ | h)
          · exact hf ⟨hs hA, v, hv, hz⟩
          · obtain ⟨B, hB, hzB⟩ := mem_iUnion₂.1 h
            exact disjoint_left.1 (N.apart (hs hA) hB.1 fun e => hf (e ▸ hB)) hz hzB)
    (by rintro _ ⟨A, hA, rfl⟩; exact tame_loop R (hs hA))
  rwa [biUnion_image] at key
end

/-! ### All callers -/

/-- The path lies in what has been found, for every caller. -/
theorem traced_callers (H : P2005.Inputs) {Λ : Measure K13.Input} [IsProbabilityMeasure Λ] (hΛ : K13.OnSphere Λ) {q : Kernel K13.Input Data} (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, K13.Met r.2.1 n → Traced (marks r n) (height r n) (filling r n) := by
  filter_upwards [P1902.Gap3_of H.sphere H.walls Λ q inferInstance hΛ hq, transfer P472.limit4 (traced_ae H) Λ q inferInstance hΛ hq] with r h1 h2 n hn
  obtain ⟨k, hk⟩ := h1.2 n hn
  exact h2 n hn k hk

/-- **Surfaces of every kind**, on every sample space. -/
theorem tame_every (H : P2005.Inputs) (H' : P2207.Inputs) (hF : FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {q : Kernel K13.Input Data} (hq : IsExploration q (inputLaw x)) : ∀ᵐ w ∂K13.jointInput x q, ∀ V, Tour w V → P2040.TameFacts w V := by
  have := K13.surface_finite hx
  have ox := K13.surface_onSphere hx
  refine (P1992.lower hF hx hq ((reads_ae H' ox hq).and ((P2206.nice_ae H ox hq).and (traced_callers H ox hq)))).mono fun w hw V hV => ?_
  rintro _ ⟨b, rfl⟩ j u hu S hS hs
  have hn := P1991.tour_met hV.1 b
  exact tame_caller (r := (w.1.1, w.2)) (hw.1 _ hn) (hw.2.1 _ hn) (hw.2.2 _ hn) hu hS hs

/-- **`P2040.Gap3`.** -/
theorem Gap3_of (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired) (mixed : CriticalFK.S44.P5_3_mixed)
    (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) (fork : CriticalFK.S44.Q13_fork) (line : CriticalFK.S10.P5_7_line) (signed : CriticalFK.S07.P5_7a)
    (meas : CriticalFK.S44.CriticalReadout_measurable) (law : CriticalFK.S44.Q17_law) (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) : CriticalFK.P2040.Gap3 :=
  fun _ _ _ _ _ _ hx _ hq => tame_every ⟨⟨h53, h53', h57, mixed, dense, clock⟩, fork, line, signed, meas, law, hC, h6⟩ ⟨h53', mixed, dense, clock, fork, meas, law, hC, h6⟩
    (P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)) hx.1 hq

end CriticalFK.P2208
#print axioms CriticalFK.P2208.Gap3_of
