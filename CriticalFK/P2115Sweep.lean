import CriticalFK.P2115Kids

/-! P2115: the interfaces of sweeps, of terminals of readers and of jumps which are read, for both sequences at once. The texts of `P1649Jump` and `P1989Jump`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2115.Duo
open I01 S08 P965 P873 P1514 P1649 P1995
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)

variable {D : Duo} {n : Bool × ℕ → S12.Address}

/-- The labels of an interface. -/
def lab (D : Duo) (i : ℕ) (b : Bool) (k : ℕ) (z : Bool × ℕ) : List ℕ := (chartInterface (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m (i, b, k)).map Prod.fst

/-- The piece number i of a stage. -/
abbrev pc (S : Stage) (i : ℕ) (r : MosaicRequest) : MosaicPiece S.x := readMosaicPiece S.x S.P (mosaicRequests S.h) S.m i r

theorem valid_at {b : Bool} {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A b).h)[i]? = some r) :
    ∀ᶠ j in atTop, (pc ((D.A b).stage j) i r).Valid ((D.A b).stage j).P (mosaicRequests (D.A b).h) (D.A b).m := (D.E b).late.legal.at hr

theorem lab_eq {b₀ : Bool} {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A b₀).h)[i]? = some r) (b : Bool) (k j : ℕ) :
    D.lab i b k (b₀,j) = (((if b then (pc ((D.A b₀).stage j) i r).outputs else (pc ((D.A b₀).stage j) i r).inputs)[k]?).getD []).map Prod.fst :=
  congrArg (List.map Prod.fst) (P1647.interface_eq _ _ hr b k)

/-- **Sweeps**, both sides. -/
theorem sweep {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hs : r.isSweep = true) (b : Bool) (k : ℕ) : Good D.world (D.lab i b k) := by
  have C := D.ctx
  obtain ⟨hm, hx⟩ : P866.moves r = true ∧ P866.explores r = true := by cases r <;> first | exact ⟨rfl, rfl⟩ | cases hs
  have hn : D.world.Rd _ := rd_of hr hx
  obtain ⟨ct, cu⟩ := ticks_of hr hm
  have ct : D.world.Cut _ _ := ct
  have cu : D.world.Cut _ _ := cu
  have E : ∀ b', ∃ t u, (mosaicRequests (D.A b').h)[i]? = some (.sweep (D.name i r.address.length (b',0)) t u) := fun b' => by
    obtain ⟨r', h1, h2, _, _, _, _, _, h3⟩ := req_at hr b'
    rw [hs] at h3
    cases r' with
    | sweep a t u => exact ⟨t, u, by rw [h2 0]; exact h1⟩
    | _ => cases h3
  have hlt : ∀ᶠ z in D.world.F, D.tick (.first i) z < D.tick (.last i) z := of_top fun b' => by
    obtain ⟨t, u, h1⟩ := E b'
    filter_upwards [valid_at h1] with j hv
    obtain ⟨e1, e2⟩ := P2110.sweep_steps (S := (D.A b').stage j) h1
    change ((D.A b').stage j).first i < ((D.A b').stage j).last i
    rw [e1, e2]
    exact hv.2.2.2.2.2.1
  have e : ∀ᶠ z in D.world.F, ∀ y w, mosaicState (D.Z z).x (D.name i r.address.length z) (D.tick (.first i) z) = some y → mosaicState (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) = some w →
      D.lab i b k z = (((if b then w.freshSides y.disk.boundary else y.freshSides w.disk.boundary)[k]?).getD []).map Prod.fst := of_top fun b' => by
    obtain ⟨t, u, h1⟩ := E b'
    refine .of_forall fun j y w hy hw => ?_
    obtain ⟨e1, e2⟩ := P2110.sweep_steps (S := (D.A b').stage j) h1
    replace hy : mosaicState ((D.A b').stage j).x _ (((D.A b').stage j).first i) = some y := hy
    replace hw : mosaicState ((D.A b').stage j).x _ (((D.A b').stage j).last i) = some w := hw
    rw [e1] at hy; rw [e2] at hw
    exact congrArg (List.map Prod.fst) (sweep_ports h1 b k _ _ hy hw)
  rcases fresh_two k with ⟨s, hs⟩ | hs
  · cases b
    · exact Good.lost C hn ct cu hlt s (e.mono fun j e z w hz hw => by rw [e z w hz hw]; exact hs _ _)
    · exact Good.fresh C hn ct cu hlt s (e.mono fun j e z w hz hw => by rw [e z w hz hw]; exact hs _ _)
  · refine Good.nil.congr ?_
    filter_upwards [e, C.state hn ct, C.state hn cu] with j e ⟨_, z, hz⟩ ⟨_, w, hw⟩
    rw [e z w hz hw]; cases b <;> exact hs _ _

/-- A terminal on each side. -/
theorem term_some {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hs : ∃ a t, r = .terminal a t) (b : Bool) :
    ∃ t, (mosaicRequests (D.A b).h)[i]? = some (.terminal (D.name i r.address.length (b,0)) t) ∧ P866.explores (.terminal (D.name i r.address.length (b,0)) t) = P866.explores r := by
  obtain ⟨r', h1, h2, h3, h4, h5, h6, h7, h8⟩ := req_at hr b
  obtain ⟨a', t', rfl⟩ : ∃ a' t', r' = .terminal a' t' := by
    obtain ⟨a, t, rfl⟩ := hs
    cases b with
    | false => cases hr.symm.trans h1; exact ⟨a, t, rfl⟩
    | true => have := (D.form.form i _ _ hr h1).1; cases r' <;> first | exact ⟨_, _, rfl⟩ | exact this.elim
  have h9 : D.name i r.address.length (b,0) = a' := h2 0
  exact ⟨t', by rw [h9]; exact h1, by rw [h9]; exact h6⟩

theorem term_at {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hs : ∃ a t, r = .terminal a t) (hx : P866.explores r = true) (b : Bool) :
    ∃ t, t ≠ .start ∧ (mosaicRequests (D.A b).h)[i]? = some (.terminal (D.name i r.address.length (b,0)) t) := by
  obtain ⟨t, h1, h2⟩ := term_some hr hs b
  refine ⟨t, ?_, h1⟩
  rintro rfl
  rw [hx] at h2; cases h2

/-- **Terminals behind the start.** -/
theorem stop {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hs : ∃ a t, r = .terminal a t) (hx : P866.explores r = true) (k : ℕ) :
    Good D.world (D.lab i false k) := by
  have C := D.ctx
  have hm : P866.moves r = true := by obtain ⟨a, t, rfl⟩ := hs; rfl
  have hn : D.world.Rd _ := rd_of hr hx
  have ct : D.world.Cut _ _ := (ticks_of hr hm).1
  have E := term_at hr hs hx
  have e : ∀ᶠ z in D.world.F, ∀ y, mosaicState (D.Z z).x (D.name i r.address.length z) (D.tick (.first i) z) = some y → D.lab i false k z =
      (([(y.frame.active :: y.frame.left.reverse ++ [y.frame.target]).zipIdx, sideLabels y.frame .right][k]?).getD []).map Prod.fst := of_top fun b' => by
    obtain ⟨t, h0, h1⟩ := E b'
    filter_upwards [valid_at h1] with j hv y hy
    obtain ⟨e1, -⟩ := P2110.terminal_steps (S := (D.A b').stage j) h1
    replace hy : mosaicState ((D.A b').stage j).x _ (((D.A b').stage j).first i) = some y := hy
    rw [e1] at hy
    have hp : 0 < requestStep ((D.A b').stage j).x ((D.A b').stage j).P (mosaicRequests (D.A b').h) (D.A b').m (D.name i r.address.length (b',0)) t := hv.2.2.2.2 h0
    refine (congrArg (List.map Prod.fst) (stop_ports h1 k _ _ hy)).trans ?_
    rw [ite_eq_right (fun h => hp.ne' h.1)]
  rcases k with - | - | k
  · refine Good.stop C hn ct .left true (e.mono fun j e z hz => ?_)
    rw [e z hz]; exact List.zipIdx_map_fst _ _
  · refine Good.stop C hn ct .right false (e.mono fun j e z hz => ?_)
    rw [e z hz]; exact (List.zipIdx_map_fst _ _).trans (List.append_nil _).symm
  · refine Good.nil.congr ?_
    filter_upwards [e, C.state hn ct] with j e ⟨_, z, hz⟩
    rw [e z hz]; rfl

end CriticalFK.P2115.Duo
