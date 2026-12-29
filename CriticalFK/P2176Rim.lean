import CriticalFK.P2176Ports
import CriticalFK.P2151Places
import CriticalFK.P2153Defs
import CriticalFK.P1312Limit
import CriticalFK.P2064Mate
import CriticalFK.P965Assembly
import CriticalFK.P2112Exact
import CriticalFK.P2176Pair

/-! P2176, part 7 (one sample): **two pieces which overlap have a common point** (`common_point`). The rim of an interface lies in the part which the piece shows (`rim_sub`); a piece of positive length of what a passage or a terminal consumes has a rim which is not empty (`rim_ne`).
Jumps consume at most three slots, so they do not overlap; and only passages and slices create slots. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2176
open I01 P1548 P2153
open P1995 (pieceAt)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω}

/-- The list of requests is allowed from some size on. -/
def Admitted (y : RawSurfaceData Ω) (b : Block Ω) : Prop := ∀ᶠ j in atTop, finiteMosaicAdmissible (y.primary.finite j b.ω) (y.primary.scale j) b.h b.u

theorem ok_admitted {K : Set ℂ} {W : Window} (H : b.Ok y K W) : Admitted y b := by
  obtain ⟨bound, hb⟩ := H.1.1.2.1
  exact hb.mono fun j hj => hj.2.1

theorem piece_valid {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} (ha : finiteMosaicAdmissible x P h m) {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) :
    (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m := by
  refine ha.2.1 _ (List.mem_of_getElem? (i := i) ?_)
  rw [P874.pieces_get, hi]; rfl

/-- **The rim of an interface lies in the part.** -/
theorem rim_sub (hA : Admitted y b) (i k : ℕ) (o : Bool) (φ ψ : ℝ) : b.rim y (i,o,k) φ ψ ⊆ pieceAt y b.h (b.ω,b.u) i := by
  refine P2078.upper_mono (hA.mono fun j ha => image_mono (iUnion₂_subset fun a h => ?_))
  obtain ⟨p, hp, hl⟩ := P1312.interface_labels ha h.1
  dsimp only at hp ⊢
  rw [hp]
  exact iUnion₂_subset fun s hs => hl s hs

/-- **The rim of a piece of positive length is not empty.** -/
theorem rim_ne {q : BoundaryPort} (hs : Tendsto y.primary.scale atTop atTop) (hG : ∀ᶠ j in atTop, Gapless (y.primary.finite j b.ω) (b.face y q j)) {M φ ψ : ℝ} (hM : b.Reach y q M) (h0 : 0 ≤ φ) (h1 : φ < ψ) (h2 : ψ < M) :
    (b.rim y q φ ψ).Nonempty := by
  have key : ∀ᶠ j in atTop, ((gaugePlacement .marks y b.ω j '' ⋃ a ∈ {a | a ∈ b.face y q j ∧ φ * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ ψ * y.primary.scale j}, b.edges y j a.1) ∩ univ).Nonempty := by
    filter_upwards [hG, hM.eventually_const_lt h2, hs.eventually_ge_atTop (1 / (ψ - φ)), hs.eventually_gt_atTop 0] with j g1 g2 g3 g4
    have hd := sub_pos.2 h1
    rw [div_le_iff₀ hd] at g3
    rw [lt_div_iff₀ g4] at g2
    have c1 := Nat.le_ceil (φ * y.primary.scale j)
    have c2 := Nat.ceil_lt_add_one (mul_nonneg h0 g4.le)
    have c3 : ((⌈φ * y.primary.scale j⌉₊ : ℕ) : ℝ) ≤ ψ * y.primary.scale j := by nlinarith
    obtain ⟨v, v1, s, v2⟩ := g1 ⌈φ * y.primary.scale j⌉₊ (by exact_mod_cast c3.trans_lt g2)
    obtain ⟨z, hz⟩ := P2064.trace_nonempty s
    exact ⟨_, mem_image_of_mem _ (mem_iUnion₂.2 ⟨(v, _), ⟨v1, c1, c3⟩, mem_iUnion₂.2 ⟨s, v2, hz⟩⟩), trivial⟩
  exact (P1312.upper_meets isCompact_univ key).mono inter_subset_left

theorem reach_few {q : BoundaryPort} (hs : Tendsto y.primary.scale atTop atTop) (n : ℕ) (hn : ∀ᶠ j in atTop, (b.face y q j).length ≤ n) {M : ℝ} (hM : b.Reach y q M) : M ≤ 0 := by
  refine le_of_tendsto_of_tendsto hM (tendsto_const_nhds.div_atTop hs : Tendsto (fun j => (n : ℝ) / y.primary.scale j) atTop (𝓝 0)) ?_
  filter_upwards [hn, hs.eventually_gt_atTop 0] with j h1 h2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h1) h2.le

/-- **Two pieces which overlap have a common point**; the first is no jump, and the second is a passage or a terminal. -/
theorem common_point (hs : Tendsto y.primary.scale atTop atTop) (hA : Admitted y b) {i j : ℕ} {P Q : Part} (hP : Reads b.r.1.1 (mosaicRequests b.h) b.u i P) (hQ : Reads b.r.1.1 (mosaicRequests b.h) b.u j Q)
    {k l : ℕ} {σ : Bool} {o φ : ℝ} (hO : b.Overlap y (i,true,k) (j,false,l) σ o φ) :
    (∀ a n, P ≠ .bridge a n) ∧ Moves Q ∧ (pieceAt y b.h (b.ω,b.u) i ∩ pieceAt y b.h (b.ω,b.u) j).Nonempty := by
  obtain ⟨L, M, -, hM, α, β, h0, h1, h2, h3, h4⟩ := hO
  -- a common piece of both rims
  obtain ⟨φ₁, ψ₁, φ₂, ψ₂, c1, c2, c3, e⟩ : ∃ φ₁ ψ₁ φ₂ ψ₂ : ℝ, 0 ≤ φ₂ ∧ φ₂ < ψ₂ ∧ ψ₂ < M ∧ b.rim y (i,true,k) φ₁ ψ₁ = b.rim y (j,false,l) φ₂ ψ₂ := by
    have hαβ := h1.trans h2
    cases σ
    · simp only [Bool.false_eq_true, ite_false] at h4
      exact ⟨α, β, α + o, β + o, h4.1, by linarith, h4.2.1, h4.2.2 α β le_rfl hαβ le_rfl⟩
    · simp only [ite_true] at h4
      exact ⟨α, β, o - β, o - α, h4.1, by linarith, h4.2.1, h4.2.2 α β le_rfl hαβ le_rfl⟩
  have big : ∀ n : ℕ, ¬ ∀ᶠ t in atTop, (b.face y (j,false,l) t).length ≤ n := fun n hn => by
    have := reach_few hs n hn hM; linarith
  have hmove : Moves Q ∧ ∀ᶠ t in atTop, Gapless (y.primary.finite t b.ω) (b.face y (j,false,l) t) := by
    cases Q with
    | sweep a e f =>
      obtain ⟨A, t, t', hi, -⟩ := hQ
      exact ⟨trivial, hA.mono fun n ha => sweep_full hi (piece_valid ha hi) l⟩
    | rest a e =>
      obtain ⟨A, t, hi, -⟩ := hQ
      refine ⟨trivial, hA.mono fun n ha => stop_full hi ?_ l⟩
      refine ha.2.2.2.2.2.2.2.2.1.2.1 _ (List.mem_of_getElem? (i := j) (by rw [P874.pieces_get, hi]; rfl)) A t rfl
    | bridge a n =>
      obtain ⟨A, ε, hi, -⟩ := hQ
      exact (big 3 (hA.mono fun n ha => jump_few hi rfl (piece_valid ha hi) l)).elim
    | slice a n e f =>
      obtain ⟨A, ε, t, t', hi, -⟩ := hQ
      exact (big 3 (hA.mono fun n ha => jump_few hi rfl (piece_valid ha hi) l)).elim
    | central e f =>
      obtain ⟨t, t', hi, -⟩ := hQ
      refine (big 0 (.of_forall fun n => ?_)).elim
      rw [Block.face, central_none hi]; exact le_rfl
  obtain ⟨x, hx⟩ := rim_ne hs hmove.2 hM c1 c2 c3
  have hx' : x ∈ b.rim y (i,true,k) φ₁ ψ₁ := e ▸ hx
  refine ⟨?_, hmove.1, x, rim_sub hA _ _ _ _ _ hx', rim_sub hA _ _ _ _ _ hx⟩
  rintro a n rfl
  obtain ⟨A, ε, hi, -⟩ := hP
  have e0 : ∀ t, b.face y (i,true,k) t = [] := fun t => P965.quiet_port fun r hr => by
    cases hi.symm.trans hr; exact ⟨rfl, rfl⟩
  obtain ⟨t, _, ⟨z, hz, -⟩⟩ := (P2112.often_nonempty ⟨x, hx'⟩).exists
  obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hz
  rw [e0] at hc
  exact List.not_mem_nil hc.1

end CriticalFK.P2176
