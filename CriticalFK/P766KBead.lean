import CriticalFK.P766KLine
import CriticalFK.P468Addresses
import CriticalFK.P469CellEnds
import CriticalFK.P468PlanCore

/-! P766: a disk of odd level whose region contains a half ball at a real point `P ≠ 0` lies in a bead of level 1, on the side of `P`, and `P` is an outer
point of this bead and of its line. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.K
open S41 S44 P468 P469
open MoT.S13V (PieceOn)
open MoT.Anc (outerImage)

theorem hb_mem (v : ℝ) {ε : ℝ} (hε : 0 < ε) : (⟨v, ε / 2⟩ : ℂ) ∈ hb v ε := by
  refine ⟨show 0 < ε / 2 by linarith, ?_⟩
  have : (⟨v, ε / 2⟩ : ℂ) - v = ((ε / 2 : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith

/-- A piece which contains a half ball at `P` lies on the side of `P`, and `P` is an outer point. -/
theorem locate {c : Curve} (hc : Good c) (h0 : volume c.realTrace = 0) {s t : Side} {p : Piece} (hp : PieceOn c t p) {P ε : ℝ} (hP : 0 < s.sign * P)
    (hε : 0 < ε) (hU : IGBlueprint.pt '' hb P ε ⊆ p.U) : t = s ∧ P ∈ outerImage p.F s (Ioi 0) := by
  have hoff : ∀ z ∈ hb P ε, IGBlueprint.pt z ∉ c.trace := fun z hz => by
    obtain ⟨y, -, e⟩ := P290.dom_comp hp
    have h1 := hU (mem_image_of_mem _ hz)
    rw [e] at h1
    exact (connectedComponentIn_subset _ _ h1).2
  obtain ⟨q, hq, hPq, hqU⟩ := near_piece hc h0 hP hε hoff
  have hz := mem_image_of_mem IGBlueprint.pt (hb_mem P hε)
  obtain ⟨rfl, e⟩ := P290.same_dom hc hp hq (hU hz) (hqU hz)
  exact ⟨rfl, by rwa [S13P1.outer_same hc hp hq e]⟩

/-- A half ball is pulled back by the chart of a piece. -/
theorem pull {c : Curve} {t : Side} {p : Piece} (hp : PieceOn c t p) {x P ε : ℝ} (e : p.F (realPt x) = realPt P) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ hb x δ, localCoord p.F z ∈ hb P ε := by
  have hc : ContinuousWithinAt p.F (closure half) (realPt x) := (hp.2 .left).1.1.2 _ (Lib.N9_8.realPt_mem_closure_half _)
  have hO : IGBlueprint.pt '' Metric.ball (P : ℂ) ε ∈ 𝓝 (p.F (realPt x)) := by
    rw [e]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨P, Metric.mem_ball_self hε, rfl⟩
  obtain ⟨V, hV, hVs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hc hO)
  have h2 : (fun z : ℂ => IGBlueprint.pt z) ⁻¹' V ∈ 𝓝 (x : ℂ) := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hV
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have h4 : p.F (IGBlueprint.pt z) ∈ IGBlueprint.pt '' Metric.ball (P : ℂ) ε :=
    hVs ⟨h3 (by rw [Metric.mem_ball, dist_eq_norm]; exact hz.2), subset_closure ⟨z, hz.1, rfl⟩⟩
  obtain ⟨y, hy, ey⟩ := h4
  have hl : localCoord p.F z = y := by show value (p.F (IGBlueprint.pt z)) = y; rw [← ey]; rfl
  rw [hl]
  refine ⟨?_, by rw [← dist_eq_norm]; exact hy⟩
  rw [← hl]; exact (S13S1.conf_piece hp).maps hz.1

/-- One step down: inside a bead with chart `p0.F` the piece `w` contains the half ball at `P = p0.F (P')`. -/
theorem second {s t : Side} {b w : Node} {j : ℕ} (hG : GoodNode s 1 b) {c0 : Curve} {t0 : Side} {p0 : Piece} (hp0 : PieceOn c0 t0 p0) (hb0 : b.chart = p0.F)
    (hw : b.piece t s.opp (nodeLine s 1 b.duo.2) j = some w) {P P' ε : ℝ} (hP' : 0 < P') (hε : 0 < ε) (hU : hb P ε ⊆ w.region)
    (e : p0.F (realPt (s.sign * P')) = realPt P) :
    t = s ∧ ∃ u > 0, ((nodeLists s 1 b t).piece j).F (realPt (s.sign * u)) = realPt (s.sign * P') := by
  have hL := goodCut_lst hG.cut (nodeLists_spec hG one_ne_zero).1 t
  have hj : ((nodeLists s 1 b t).out j).isSome := piece_some_iff.1 (by rw [hw]; rfl)
  have hp1 : PieceOn (nodeLine s 1 b.duo.2) t ((nodeLists s 1 b t).piece j) := hL.piece j hj
  have hchart : w.chart = p0.F ∘ ((nodeLists s 1 b t).piece j).F := by
    unfold Node.piece at hw
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hw
    rw [← hb0]; rfl
  obtain ⟨δ, hδ, h1⟩ := pull hp0 e hε
  have h2 : IGBlueprint.pt '' hb (s.sign * P') δ ⊆ ((nodeLists s 1 b t).piece j).U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, ey⟩ := hU (h1 z hz)
    rw [hchart, localCoord_comp_piece hp1 p0.F hy] at ey
    rw [← (S13S1.conf_piece hp0).inj ((S13S1.conf_piece hp1).maps hy) hz.1 ey]
    exact P290.chart_mem hp1 hy
  obtain ⟨rfl, u, hu, eu⟩ := locate hL.good hL.null hp1 (s := s) (P := s.sign * P') (by rw [P291.sgn]; exact hP') hδ h2
  exact ⟨rfl, u, hu, eu⟩

/-- **The place of the disk.** -/
theorem level_one {s : Side} {x : Duo} (N : NodesGood x) {σ : List ℕ} {v : Node} (hv : cell s x σ = some v) (hodd : ¬ Even σ.length) {P0 ε : ℝ}
    (hP0 : P0 ≠ 0) (hε : 0 < ε) (hU : hb P0 ε ⊆ v.region) :
    ∃ k b j P P' u, σ = [k] ∧ bead s x [k] = some b ∧ ((initialList s x).out k).isSome ∧ b.piece s s.opp (nodeLine s 1 b.duo.2) j = some v ∧
      b.chart = ((initialList s x).piece k).F ∧ fieldAt (initialList s x).out k = b.duo.1 ∧
      0 < P ∧ 0 < P' ∧ 0 < u ∧ P0 = s.sign * P ∧ ((initialList s x).piece k).F (realPt (s.sign * P')) = realPt (s.sign * P) ∧
      ((nodeLists s 1 b s).piece j).F (realPt (s.sign * u)) = realPt (s.sign * P') := by
  obtain ⟨hσ, u0, j0, hu0, hj0⟩ := cell_entry hv
  obtain ⟨τ, k, rfl⟩ := List.eq_nil_or_concat' σ |>.resolve_left hσ
  obtain ⟨b, hb, hub⟩ := bead_append_ancestor τ [k] hu0
  have hvb : v.region ⊆ b.region := (piece_region_subset hj0).trans hub
  have hL := initialList_lst (fun t => N t [] _ rfl) s
  have hk : ((initialList s x).out k).isSome := by
    rw [bead_single] at hb
    obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.1 hb
    rw [hq]; rfl
  have hbc : b.chart = ((initialList s x).piece k).F ∧ fieldAt (initialList s x).out k = b.duo.1 := by
    rw [bead_single] at hb
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact ⟨rfl, by rw [MoT.S13V.fieldAt_eq (show (initialList s x).out k = some (q.1, q.2) from hq)]⟩
  have hp0 := hL.piece k hk
  obtain ⟨s0, hs0⟩ : ∃ s0 : Side, 0 < s0.sign * P0 := by
    rcases lt_or_gt_of_ne hP0 with h | h
    · exact ⟨.left, by simp [Side.sign, h]⟩
    · exact ⟨.right, by simp [Side.sign, h]⟩
  obtain ⟨rfl, P', hP', e⟩ := locate hL.good hL.null hp0 hs0 hε (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, ey⟩ := hvb (hU hz)
    rw [hbc.1] at ey
    rw [← ey]; exact P290.chart_mem hp0 hy)
  have hG : GoodNode s 1 b := N s [k] b hb
  have eP : s.sign * (s.sign * P0) = P0 := P291.sgn s P0
  rcases List.eq_nil_or_concat' τ with rfl | ⟨τ', k', rfl⟩
  · obtain rfl : u0 = b := Option.some.inj (hu0.symm.trans hb)
    obtain ⟨-, u, hu, eu⟩ := second hG hp0 hbc.1 hj0 hP' hε hU e
    exact ⟨k, u0, j0, s.sign * P0, P', u, rfl, hb, hk, hj0, hbc.1, hbc.2, hs0, hP', hu, eP.symm, by rw [eP]; exact e, eu⟩
  · exfalso
    obtain ⟨w, hw, huw⟩ := bead_append_ancestor τ' [k', k] (by simpa using hu0)
    have hw' : b.piece s.opp s.opp (nodeLine s 1 b.duo.2) k' = some w := by
      have : bead s x [k', k] = (bead s x [k]).bind fun v => v.piece (if [k] = [] then s else s.opp) s.opp (nodeLine s [k].length v.duo.2) k' := rfl
      rw [this, hb] at hw
      simpa using hw
    have h1 := (second hG hp0 hbc.1 hw' hP' hε (hU.trans ((piece_region_subset hj0).trans huw)) e).1
    cases s <;> simp [Side.opp] at h1

end CriticalFK.P766.K

#print axioms CriticalFK.P766.K.level_one
