import CriticalFK.P2207Comp
import CriticalFK.P2207Mark
import CriticalFK.P2207Fan
import CriticalFK.P2040Defs
import CriticalFK.P1977Step
import CriticalFK.P2038Law

/-! P2207, part 5: **from the disk to the sphere.** The chart of a caller is a topological embedding of the closed disk; what is left on the sphere is the image of what is left in the disk
(`free_eq`), so the facts of one branch become `P2040.CutFacts`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2207
open S07 P1862
open P1552 (Full Visits Visited life track jump piece)

/-! ### Embeddings of the closed disk -/
section
variable {f : ℂ → Sph} (E : P229.Emb f)
include E

theorem closure_img {A : Set ℂ} (hA : A ⊆ Metric.closedBall 0 1) : closure (f '' A) = f '' closure A :=
  (image_closure_of_isCompact ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure (closure_minimal hA Metric.isClosed_closedBall)) E.cont.continuousOn).symm

omit E in
theorem closed_in {A : Set ℂ} (hA : A ⊆ Metric.closedBall 0 1) : closure A ⊆ Metric.closedBall 0 1 := closure_minimal hA Metric.isClosed_closedBall

theorem mem_closure_img {A : Set ℂ} (hA : A ⊆ Metric.closedBall 0 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : f z ∈ closure (f '' A) ↔ z ∈ closure A := by
  rw [closure_img E hA]; exact E.inj.mem_image_iff (closed_in hA) hz

theorem open_img (hO : IsOpen (f '' Metric.ball 0 1)) {A : Set ℂ} (hA : A ⊆ Metric.ball 0 1) (ho : IsOpen A) : IsOpen (f '' A) := by
  have h1 : IsClosed (f '' (Metric.closedBall 0 1 \ A)) := ((isCompact_closedBall (0 : ℂ) 1).diff ho).image E.cont |>.isClosed
  have : f '' A = f '' Metric.ball 0 1 ∩ (f '' (Metric.closedBall 0 1 \ A))ᶜ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨w, hA hw, rfl⟩, ?_⟩
      rintro ⟨v, hv, e⟩
      exact hv.2 (E.inj hv.1 (Metric.ball_subset_closedBall (hA hw)) e ▸ hw)
    · rintro ⟨⟨w, hw, rfl⟩, h⟩
      by_contra k
      exact h ⟨w, ⟨Metric.ball_subset_closedBall hw, fun h' => k ⟨w, h', rfl⟩⟩, rfl⟩
  rw [this]; exact hO.inter h1.isOpen_compl

theorem conn_back {A : Set ℂ} (hA : A ⊆ Metric.closedBall 0 1) (h : IsPreconnected (f '' A)) : IsPreconnected A := by
  let g : Metric.closedBall (0 : ℂ) 1 → Sph := fun z => f z
  have hc : CompactSpace (Metric.closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hg : IsClosedEmbedding g := (E.cont.comp continuous_subtype_val).isClosedEmbedding fun u v e => Subtype.ext (E.inj u.2 v.2 e)
  have e1 : A = Subtype.val '' ((↑) ⁻¹' A : Set (Metric.closedBall (0 : ℂ) 1)) := by
    rw [Subtype.image_preimage_coe]; exact (inter_eq_right.2 hA).symm
  have e2 : f '' A = g '' ((↑) ⁻¹' A) := by
    conv_lhs => rw [e1]
    rw [image_image]
  rw [e2, hg.isInducing.isPreconnected_image] at h
  rw [e1]; exact h.image _ continuous_subtype_val.continuousOn

theorem comp_img {U : Set ℂ} (hU : U ⊆ Metric.closedBall 0 1) {z : ℂ} (hz : z ∈ U) : f '' connectedComponentIn U z = connectedComponentIn (f '' U) (f z) := by
  refine Subset.antisymm ?_ ?_
  · exact (isPreconnected_connectedComponentIn.image _ E.cont.continuousOn).subset_connectedComponentIn ⟨z, mem_connectedComponentIn hz, rfl⟩
      (image_mono (connectedComponentIn_subset _ _))
  · set C := connectedComponentIn (f '' U) (f z) with hC
    have hCs : C ⊆ f '' U := connectedComponentIn_subset _ _
    have e : f '' (U ∩ f ⁻¹' C) = C := by rw [image_inter_preimage]; exact inter_eq_right.2 hCs
    have h1 : IsPreconnected (U ∩ f ⁻¹' C) := conn_back E (inter_subset_left.trans hU) (by rw [e]; exact isPreconnected_connectedComponentIn)
    rw [← e]
    exact image_mono (h1.subset_connectedComponentIn ⟨hz, mem_connectedComponentIn (mem_image_of_mem _ hz)⟩ inter_subset_left)

theorem isComp_img {A U : Set ℂ} (hU : U ⊆ Metric.closedBall 0 1) (h : P2040.IsComp A U) : P2040.IsComp (f '' A) (f '' U) := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨f z, ⟨z, hz, rfl⟩, comp_img E hU hz⟩

theorem isComp_back {U : Set ℂ} {B : Set Sph} (hU : U ⊆ Metric.closedBall 0 1) (h : P2040.IsComp B (f '' U)) : ∃ A, P2040.IsComp A U ∧ f '' A = B := by
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := h
  exact ⟨_, ⟨z, hz, rfl⟩, comp_img E hU hz⟩
end

/-! ### One caller -/
section
variable {D : K13.Data} {n : ℕ} {m : S10.MarkSample} {c : ℝ} {J : Fld dWin}

/-- The words of `P1552` for the caller n are read in the disk. -/
structure Read (D : K13.Data) (n : ℕ) (m : S10.MarkSample) (c : ℝ) (J : Fld dWin) : Prop where
  br : ∀ j, K13.branchOf D.1 n j = br m c J j
  emb : P229.Emb (K13.quantum D.1 n).embed
  opn : IsOpen (P2040.region D n)
  board : Board m c J

variable (R : Read D n m c J)
include R

theorem life_eq (j : ℕ) : life D n j = lf (sm m c J j) := by
  show (K13.branchOf D.1 n j).exploration.lifetime = _; rw [R.br]; rfl
theorem jump_eq (j : ℕ) (a : S07.Side) (u : ℝ≥0) : jump D n j a u = jp (sm m c J j) a u := by
  show sideJump (branchPath (K13.branchOf D.1 n j)) a u = _; rw [R.br]; rfl
theorem track_eq (j : ℕ) (u : ℝ≥0) : track D n j u = (K13.quantum D.1 n).embed (tr (sm m c J j) u) := by
  show (K13.quantum D.1 n).embed ((K13.branchOf D.1 n j).exploration.geometry.trunk u) = _; rw [R.br]; rfl
theorem piece_eq (j : ℕ) (a : S07.Side) (u : ℝ≥0) : piece D n j a u = (K13.quantum D.1 n).embed '' pc (sm m c J j) a u := by
  unfold piece; rw [R.br]
  show _ = _ '' P2037.pieceB (br m c J j) a u
  unfold P2037.pieceB
  cases jumpComponent (br m c J j) u a with
  | none => exact (image_empty _).symm
  | some k => rfl
omit R in
theorem region_eq' : P2040.region D n = (K13.quantum D.1 n).embed '' Metric.ball 0 1 := rfl

theorem tr_ball (j : ℕ) (u : ℝ≥0) : tr (sm m c J j) u ∈ Metric.closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (P100.trace_le (R.board.sound j).solid.fine.fair (R.board.sound j).good.marks _)

theorem isJump_iff {j : ℕ} {a : S07.Side} {u : ℝ≥0} (h0 : 0 < u) (h1 : (u : ℝ≥0∞) < life D n j) (h : jump D n j a u ≠ 0) :
    IsJump (branchPath (cutReadout 2 (sm m c J j))) (u, a) := by
  rw [life_eq R] at h1; rw [jump_eq R] at h; exact ⟨h0, h1, h⟩

theorem pc_ball (j : ℕ) {a : S07.Side} {u : ℝ≥0} (h : IsJump (branchPath (cutReadout 2 (sm m c J j))) (u, a)) : pc (sm m c J j) a u ⊆ Metric.closedBall 0 1 := by
  obtain ⟨n, d, x, A⟩ := At.of_jump (R.board.sound j) h
  exact A.sub.trans Metric.ball_subset_closedBall

theorem touch_iff {i j : ℕ} {a : S07.Side} {u v : ℝ≥0} (h : IsJump (branchPath (cutReadout 2 (sm m c J i))) (u, a)) :
    track D n j v ∈ closure (piece D n i a u) ↔ tr (sm m c J j) v ∈ closure (pc (sm m c J i) a u) := by
  rw [track_eq R, piece_eq R]; exact mem_closure_img R.emb (pc_ball R i h) (tr_ball R j v)

/-- What has been found on the sphere. -/
theorem hull_eq {j : ℕ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life D n j) : P2040.hull D n j u = (K13.quantum D.1 n).embed '' hullB (sm m c J j) u := by
  have hu' : (u : ℝ≥0∞) < lf (sm m c J j) := by rwa [life_eq R] at hu
  refine Subset.antisymm ?_ ?_
  · rintro z (⟨v, hv, rfl⟩ | h)
    · exact ⟨_, mem_trunk hv, (track_eq R j v).symm⟩
    · obtain ⟨A, ⟨⟨i, a, w, h0, h1, h2, rfl⟩, v, hv, ht⟩, hz⟩ := mem_iUnion₂.1 h
      have hj := isJump_iff R h0 h1 h2.ne'
      rw [touch_iff R hj] at ht
      obtain ⟨k0, k1, k2, k3⟩ := found_of R.board hj (by rwa [jump_eq R] at h2) ((ENNReal.coe_le_coe.2 hv).trans_lt hu') ht
      rw [piece_eq R, closure_img R.emb (pc_ball R i hj), ← k3] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨y, mem_loop k0 (k1.trans hv) k2 hy, rfl⟩
  · rintro _ ⟨y, ⟨v, hv, rfl⟩ | h, rfl⟩
    · exact Or.inl ⟨v, hv, track_eq R j v⟩
    · obtain ⟨⟨w, a⟩, ⟨h0, h1, h2⟩, h3⟩ := mem_iUnion₂.1 h
      dsimp only at h0 h1 h2 h3
      have hw : (w : ℝ≥0∞) < life D n j := (ENNReal.coe_le_coe.2 h1).trans_lt hu
      have hp : 0 < jump D n j a w := by rwa [jump_eq R]
      have hj := isJump_iff R h0 hw hp.ne'
      obtain ⟨k, d, x, A⟩ := At.of_jump (R.board.sound j) hj
      refine Or.inr (mem_biUnion (x := piece D n j a w) ⟨⟨j, a, w, h0, hw, hp, rfl⟩, w, h1, (touch_iff R hj).2 (A.touch (R.board.sound j))⟩ ?_)
      rw [piece_eq R, closure_img R.emb (pc_ball R j hj)]
      exact mem_image_of_mem _ h3

theorem hull_ball {j : ℕ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < lf (sm m c J j)) : hullB (sm m c J j) u ⊆ Metric.closedBall 0 1 := by
  rintro z (⟨v, -, rfl⟩ | h)
  · exact tr_ball R j v
  · obtain ⟨⟨w, a⟩, ⟨h0, h1, h2⟩, h3⟩ := mem_iUnion₂.1 h
    exact closed_in (pc_ball R j (jump_of (R.board.sound j) h0 ((ENNReal.coe_le_coe.2 h1).trans_lt hu) h2.ne')) h3

/-- **What is left on the sphere.** -/
theorem free_eq {j : ℕ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life D n j) : P2040.free D n j u = (K13.quantum D.1 n).embed '' left (sm m c J j) u := by
  unfold P2040.free
  rw [hull_eq R hu, region_eq']
  have hu' : (u : ℝ≥0∞) < lf (sm m c J j) := by rwa [life_eq R] at hu
  ext z
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    exact ⟨y, ⟨hy, fun k => h ⟨y, k, rfl⟩⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, fun ⟨x, hx, e⟩ => h (R.emb.inj (hull_ball R hu' hx) (Metric.ball_subset_closedBall hy) e ▸ hx)⟩

theorem inter_img {i j : ℕ} {a b : S07.Side} {u v : ℝ≥0} (h : IsJump (branchPath (cutReadout 2 (sm m c J i))) (u, a))
    (h' : IsJump (branchPath (cutReadout 2 (sm m c J j))) (v, b)) : closure (piece D n i a u) ∩ closure (piece D n j b v) =
      (K13.quantum D.1 n).embed '' (closure (pc (sm m c J i) a u) ∩ closure (pc (sm m c J j) b v)) := by
  rw [piece_eq R, piece_eq R, closure_img R.emb (pc_ball R i h), closure_img R.emb (pc_ball R j h')]
  exact (R.emb.inj.image_inter (closed_in (pc_ball R i h)) (closed_in (pc_ball R j h'))).symm

end

theorem left_ball {p : CutSample} {u : ℝ≥0} : left p u ⊆ Metric.closedBall 0 1 := sdiff_subset.trans Metric.ball_subset_closedBall

/-- **All callers.** -/
theorem cutFacts_of {w : Full} {V : Visits} (H : ∀ n, Visited V n → ∃ m c J, Read w.2 n m c J) : P2040.CutFacts w V where
  isOpen n hn j u hu := by
    obtain ⟨m, c, J, R⟩ := H n hn
    rw [free_eq R hu]
    refine open_img R.emb R.opn sdiff_subset (Metric.isOpen_ball.sdiff (hull_closed (R.board.sound j) ?_))
    rwa [life_eq R] at hu
  cut n hn j σ u h0 hu hneg := by
    obtain ⟨m, c, J, R⟩ := H n hn
    have hj := isJump_iff R h0 hu hneg.ne
    have hneg' : jp (sm m c J j) σ u < 0 := by rwa [jump_eq R] at hneg
    obtain ⟨k, d, x, A⟩ := At.of_jump (R.board.sound j) hj
    refine ⟨?_, fun v huv hv => ?_⟩
    · rw [free_eq R hu, piece_eq R]
      exact isComp_img R.emb left_ball (comp (R.board.sound j) A hneg' le_rfl hj.2.1)
    · rw [touch_iff R hj]
      rw [life_eq R] at hv
      exact A.gone (R.board.sound j) hneg' huv hv
  conv n hn j A u v h0 huv hv hA h1 h2 := by
    obtain ⟨m, c, J, R⟩ := H n hn
    have hu : (u : ℝ≥0∞) < life w.2 n j := (ENNReal.coe_lt_coe.2 huv).trans hv
    rw [free_eq R hu] at hA
    obtain ⟨B, hB, rfl⟩ := isComp_back R.emb left_ball hA
    have hBs : B ⊆ Metric.closedBall 0 1 := hB.sub.trans left_ball
    rw [track_eq R, mem_closure_img R.emb hBs (tr_ball R j _)] at h1 h2
    rw [life_eq R] at hv
    obtain ⟨a, -, k1, k2⟩ := conv (R.board.sound j) huv hv hB h1 h2
    exact ⟨a, by rwa [jump_eq R], by rw [piece_eq R, k2]⟩
  mark n hn j σ u h0 hu hneg N hN hz := by
    obtain ⟨m, c, J, R⟩ := H n hn
    have hj := isJump_iff R h0 hu hneg.ne
    have hneg' : jp (sm m c J j) σ u < 0 := by rwa [jump_eq R] at hneg
    rw [track_eq R] at hz
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hN.preimage R.emb.cont) _ hz
    obtain ⟨g, g0, g1, g2, g3, g4⟩ := mark (R.board.sound j) hj hneg' hε
    have hg : IsJump (branchPath (cutReadout 2 (sm m c J j))) (g, σ) := ⟨g0, (ENNReal.coe_lt_coe.2 g1).trans hj.2.1, g2.ne'⟩
    refine ⟨g, g0, g1, by rwa [jump_eq R], ?_, ?_⟩
    · rw [piece_eq R, closure_img R.emb (pc_ball R j hg)]
      rintro _ ⟨y, hy, rfl⟩
      exact hb (g3 hy)
    · rw [inter_img R hg hj]
      exact g4.image (R.emb.inj.mono (inter_subset_left.trans (closed_in (pc_ball R j hg))))
  side n hn j σ τ v u h0 hvu hu hneg hpos hinf := by
    obtain ⟨m, c, J, R⟩ := H n hn
    have hj := isJump_iff R (h0.trans hvu) hu hneg.ne
    have hg := isJump_iff R h0 ((ENNReal.coe_lt_coe.2 hvu).trans hu) hpos.ne'
    by_contra k
    rw [inter_img R hg hj] at hinf
    exact hinf ((side_finite (R.board.sound j) hg hj k).image _)

end CriticalFK.P2207
