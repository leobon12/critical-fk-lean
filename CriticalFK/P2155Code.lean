import CriticalFK.P2155Ports
import CriticalFK.P1984Code

/-! P2155: `P1984.Match` for charts with a designated disk which is not entered: the field `jump` asks for equal perimeters of the disks cut off.
This file: the other interfaces and the code (text of P1984Code). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2155
open I01 S08 S03 P799 P873 P872 P865 P1984
open P1302 (callers childStep readsTarget entered)
open P1980 (mapF)
open P1598 (rq pc)
open P1618 (lift)
open P965 (arc innerBefore)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address} {N L : S12.Address → ℕ}

namespace Match
variable (M : Match c P m x y N L) {φ : Equiv.Perm ℕ} (hφ : Carries c x y φ)
include M

/-- A caller whose list is not used is read as a whole. -/
theorem unused {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) (h2 : ∀ t u, r ≠ .central t u) (h : ¬ Uses c x r.address) :
    r = .terminal r.address .start ∧ poolBirth x r.address = r.address := by
  have h1 : ¬ readsTarget c r.address := fun hh => h (.inl hh)
  refine ⟨?_, not_not.1 fun hh => h (.inr hh)⟩
  by_contra h3
  exact h1 ⟨r, List.mem_of_getElem? hi, rfl, h3, h2⟩

include hφ

theorem sweep_ports {i : ℕ} {t u} (hi : (rq c)[i]? = some (.sweep a t u)) :
    (pc c y P m i (.sweep a t u)).outputs = (pc c x P m i (.sweep a t u)).outputs.map (lift φ) ∧
    (pc c y P m i (.sweep a t u)).inputs = (pc c x P m i (.sweep a t u)).inputs.map (lift φ) := by
  obtain ⟨ha, h1, h2⟩ := M.here i _ hi (by simp)
  have hu : Uses c x a := .inl (M.uses hi (by simp) (by simp))
  obtain ⟨d, hd⟩ := M.kin.left.caller _ ha
  obtain ⟨d', hd'⟩ := M.kin.right.caller _ ha
  obtain ⟨z, z', k1, k2, k3⟩ := M.kin.frames hφ ha hu h1
  obtain ⟨w, w', l1, l2, l3⟩ := M.kin.frames hφ ha hu h2
  have b1 : (pc c x P m i (.sweep a t u)).before = some z := k1
  have b2 : (pc c x P m i (.sweep a t u)).after = some w := l1
  have b1' : (pc c y P m i (.sweep a t u)).before = some z' := by
    change mosaicState y a (pc c y P m i (.sweep a t u)).first = _; rw [M.first i _ hi]; exact k2
  have b2' : (pc c y P m i (.sweep a t u)).after = some w' := by
    change mosaicState y a (pc c y P m i (.sweep a t u)).last = _; rw [M.last i _ hi]; exact l2
  have hlt : (pc c x P m i (.sweep a t u)).first < (pc c x P m i (.sweep a t u)).last := by
    have h := (M.validx i _ hi).2.2.2
    rw [req_eq] at h
    exact h.2.2.1
  obtain ⟨_, _, f1, f2, -⟩ := M.kin.step _ ha _ (hlt.trans_le h2)
  have g1 := (List.getElem?_eq_some_iff.1 f1).1
  have g2 := (List.getElem?_eq_some_iff.1 f2).1
  have vz := P1683.state_valid hd k1 (.inr g1)
  have vw := P1683.state_valid hd l1 (.inl (by omega))
  have vz' := P1683.state_valid hd' k2 (.inr g2)
  have vw' := P1683.state_valid hd' l2 (.inl (by omega))
  unfold MosaicPiece.outputs MosaicPiece.inputs
  simp only [req_eq, b1, b2, b1', b2']
  exact ⟨fresh_sides l3 (mem_frame vz vz' k3), fresh_sides k3 (mem_frame vw vw' l3)⟩

theorem jump_in {i : ℕ} {r} (hi : (rq c)[i]? = some r) (hj : r.isJump = true) :
    (pc c y P m i r).inputs = (pc c x P m i r).inputs.map (lift φ) := by
  obtain ⟨z, z', e, e', h1, h2, h3, h4, -, -, -, -, -, g3, s1, s2, -, v1, v2, v3, v4, -⟩ := M.data hφ hi hj
  have hf := fresh_sides (old := e.after.disk.boundary ++ e.child.boundary) (old' := e'.after.disk.boundary ++ e'.child.boundary) g3
    (fun v => M.mem_rest hφ v3 v4 s1 s2 v)
  unfold MosaicPiece.inputs
  simp only [req_eq, h1, h2, h3, h4, List.head?_cons]
  have hr : isRing r = true → ((pc c y P m i r).holdsRoot ↔ (pc c x P m i r).holdsRoot) := M.holds hφ hi
  cases r with
  | bridge a ε =>
    dsimp only
    rw [hf, List.map_map, List.map_map]
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply, lift, List.map_map]; rfl
  | face a ε =>
    dsimp only
    simp only [hr rfl, hf]
    split_ifs <;> rfl
  | chunk a ε t u =>
    dsimp only
    simp only [hr rfl, hf]
    split_ifs <;> rfl
  | _ => cases hj

theorem end_in {i : ℕ} {t} (hi : (rq c)[i]? = some (.terminal a t)) :
    (pc c y P m i (.terminal a t)).inputs = (pc c x P m i (.terminal a t)).inputs.map (lift φ) := by
  obtain ⟨ha, -, h2⟩ := M.here i _ hi (by simp)
  obtain ⟨d, hd⟩ := M.kin.left.caller _ ha
  obtain ⟨d', hd'⟩ := M.kin.right.caller _ ha
  have I := M.kin.img hφ ha hd hd'
  have hl := M.last i _ hi
  have A : ∀ {x : PalmSample} , (pc c x P m i (.terminal a t)).after = mosaicState x a (pc c x P m i (.terminal a t)).last := rfl
  have hlx := (M.validx i _ hi).2.2.1
  have hly := (M.validy i _ hi).2.2.1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hlx
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 hly
  have hc : mosaicCaller x (MosaicRequest.terminal a t).address = some d := hd
  have hc' : mosaicCaller y (MosaicRequest.terminal a t).address = some d' := hd'
  unfold MosaicPiece.inputs
  simp only [req_eq, hw, hw', hc, hc', Option.map_some, Option.getD_some, I.fresh, hl]
  have h0 : (pc c x P m i (.terminal a t)).last = 0 → w'.disk.boundary = w.disk.boundary.map φ := by
    intro h
    rw [A, h] at hw
    have hw'2 := hw'
    rw [A, hl, h] at hw'2
    cases (P874.requestState_zero hd).symm.trans hw
    cases (P874.requestState_zero hd').symm.trans hw'2
    exact I.rim
  split_ifs with h
  · simp only [List.map_cons, List.map_nil, h0 h.1, zip_map]
  · have hu : Uses c x a := by
      by_contra hu
      obtain ⟨h3, h4⟩ := M.unused hi (by simp) hu
      refine h ⟨?_, (fresh_birth M.kin.bx hd).2 h4⟩
      cases h3; rfl
    obtain ⟨z, z', k1, k2, k3⟩ := M.kin.frames hφ ha hu h2
    have hw2 := hw
    have hw'2 := hw'
    rw [A] at hw2 hw'2
    rw [hl] at hw'2
    cases k1.symm.trans hw2
    cases k2.symm.trans hw'2
    rw [k3, labels_map]
    simp only [List.map_cons, List.map_nil, ← zip_map]
    simp only [mapF, List.map_cons, List.map_append, List.map_reverse, List.map_nil]

/-- **The interfaces correspond.** -/
theorem interface (q : BoundaryPort) : chartInterface y P c.key.requests m q = lift φ (chartInterface x P c.key.requests m q) := by
  obtain ⟨i, b, k⟩ := q
  cases hi : (rq c)[i]? with
  | none =>
    have : ∀ x, (finiteMosaicPieces x P c.key.requests m)[i]? = none := fun x => by
      rw [pieces_get]; unfold pieceAt; rw [show (mosaicRequests c.key.requests)[i]? = none from hi]; rfl
    unfold chartInterface
    simp only [this]; rfl
  | some r =>
    have key : ((pc c y P m i r).inputs = (pc c x P m i r).inputs.map (lift φ)) ∧ (((pc c y P m i r).outputs = (pc c x P m i r).outputs.map (lift φ)) ∨
        ∀ k, chartInterface y P c.key.requests m (i, true, k) = lift φ (chartInterface x P c.key.requests m (i, true, k))) := by
      cases r with
      | sweep a t u => exact ⟨(M.sweep_ports hφ hi).2, .inl (M.sweep_ports hφ hi).1⟩
      | bridge a ε => exact ⟨M.jump_in hφ hi rfl, .inl (by unfold MosaicPiece.outputs; simp only [req_eq]; rfl)⟩
      | face a ε => exact ⟨M.jump_in hφ hi rfl, .inr (M.ring_out hφ hi rfl)⟩
      | chunk a ε t u => exact ⟨M.jump_in hφ hi rfl, .inr (M.ring_out hφ hi rfl)⟩
      | terminal a t => exact ⟨M.end_in hφ hi, .inl (by unfold MosaicPiece.outputs; simp only [req_eq]; rfl)⟩
      | fresh a => exact ⟨by unfold MosaicPiece.inputs; simp only [req_eq]; rfl, .inl (by unfold MosaicPiece.outputs; simp only [req_eq]; rfl)⟩
      | central t u => exact ⟨by unfold MosaicPiece.inputs; simp only [req_eq]; rfl, .inr (M.central_out hφ hi M.nil M.red)⟩
    cases b with
    | false => rw [P1648.port_read hi, P1648.port_read hi]; exact getD_lift key.1 k
    | true =>
      rcases key.2 with h | h
      · rw [P1648.port_read hi, P1648.port_read hi]; exact getD_lift h k
      · exact h k

omit hφ in
/-- **The two charts have the same code.** -/
theorem code_eq (groups : List (List ℕ)) :
    finiteChartCode y P c.key.requests m groups = finiteChartCode x P c.key.requests m groups := by
  obtain ⟨φ, hφ⟩ := M.kin.perm
  exact P1618.code_eq groups (by unfold chartKey; rw [M.marks]) (M.interface hφ)

end Match
end CriticalFK.P2155
