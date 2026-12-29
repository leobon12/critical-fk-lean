import CriticalFK.P2116Free
import CriticalFK.P2115Whole

/-! P2116: the sweeps of the two sequences are sweeps of the family (`sweep_inst`): no cut of the caller lies inside of a sweep (`sweep_out`), and the numbers of the created labels are their places below the active slot. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2116
open I01 S08 P965 P873 P1514 P1649 P1995
open P2115 (Settles World Ctx kid Duo)
open P2069 (Stage Tick Loc Spot)

variable {D : Duo} {n : Bool × ℕ → S12.Address}

/-- **No cut lies inside of a sweep.** -/
theorem sweep_out {S : Stage} (hA : finiteMosaicAdmissible S.x S.P S.h S.m) {i : ℕ} {a : S12.Address} {t u : MosaicTime} (h : (mosaicRequests S.h)[i]? = some (.sweep a t u)) {τ : Tick} (hτ : S.IsTick a τ) :
    S.tick τ ≤ S.first i ∨ S.last i ≤ S.tick τ := by
  have A := P865.adm_of hA
  have fl : ∀ {i r}, (mosaicRequests S.h)[i]? = some r → S.first i = (readMosaicPiece S.x S.P (mosaicRequests S.h) S.m i r).first ∧ S.last i = (readMosaicPiece S.x S.P (mosaicRequests S.h) S.m i r).last := fun {i r} hr => by
    unfold Stage.first Stage.last; rw [P2110.piece_eq hr]; exact ⟨rfl, rfl⟩
  have key : ∀ i', (∃ r, S.req i' = some r ∧ r.address = a ∧ P866.moves r = true) → S.first i' ≤ S.last i' ∧ (i' = i ∨ S.last i' ≤ S.first i ∨ S.last i ≤ S.first i') := by
    rintro i' ⟨r, h1, h2, h3⟩
    have h1' : (mosaicRequests S.h)[i']? = some r := h1
    have hv := A.valid i' r h1'
    have le : S.first i' ≤ S.last i' := by
      cases r with
      | fresh => cases h3
      | central => cases h3
      | sweep b t' u' => rw [(fl h1').1, (fl h1').2]; exact hv.2.2.2.2.2.1.le
      | terminal b t' => obtain ⟨e1, e2⟩ := P2110.terminal_steps h1; rw [e1, e2]
      | bridge b ε => obtain ⟨⟨k, e⟩, he⟩ := Option.isSome_iff_exists.1 (P1311.jump_piece (f := false) rfl hv); obtain ⟨e1, e2, -⟩ := P2110.jump_steps h1 rfl he; omega
      | face b ε => obtain ⟨⟨k, e⟩, he⟩ := Option.isSome_iff_exists.1 (P1311.jump_piece (f := true) rfl hv); obtain ⟨e1, e2, -⟩ := P2110.jump_steps h1 rfl he; omega
      | chunk b ε t' u' => obtain ⟨⟨k, e⟩, he⟩ := Option.isSome_iff_exists.1 (P1311.jump_piece (f := true) rfl hv); obtain ⟨e1, e2, -⟩ := P2110.jump_steps h1 rfl he; omega
    refine ⟨le, ?_⟩
    by_cases hi : i' = i
    · exact .inl hi
    have sp := A.separate i' r i _ h1' h hi
    unfold MosaicPiece.Separate at sp
    rw [P865.request_eq, P865.request_eq] at sp
    rw [(fl h1').1, (fl h1').2, (fl h).1, (fl h).2]
    refine .inr ?_
    cases r with
    | fresh => cases h3
    | central => cases h3
    | terminal b t' => exact .inr (sp h2.symm)
    | _ => rcases sp h2 with g | g | ⟨-, g, -⟩ <;> first | exact .inl g | exact .inr g | cases g
  cases τ with
  | start => exact .inl (Nat.zero_le _)
  | first i' =>
    obtain ⟨h1, rfl | h2 | h2⟩ := key i' hτ
    · exact .inl le_rfl
    · exact .inl (h1.trans h2)
    · exact .inr h2
  | last i' =>
    obtain ⟨h1, rfl | h2 | h2⟩ := key i' hτ
    · exact .inr le_rfl
    · exact .inl h2
    · exact .inr (h2.trans h1)

/-- The interfaces of the stages. -/
def port (D : Duo) (i : ℕ) (b : Bool) (k : ℕ) (z : D.world.ι) : List (ℕ × ℕ) := chartInterface (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m (i, b, k)

/-- The labels of one side with their numbers. -/
theorem mem_side {x : PalmSample} {a : S12.Address} {l : ℕ} {w} (hw : mosaicState x a l = some w) (s : F14.Side) (v d : ℕ) :
    (v, d) ∈ sideLabels w.frame s ↔ Dep x a l s d v ∧ (d : ℤ) ≤ sideLen x a l s := by
  rw [P1647.mem_sideLabels, sideLen_eq hw s]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨g, h1, h2⟩)
    · exact ⟨.inl ⟨rfl, w, hw, rfl⟩, by positivity⟩
    · exact ⟨.inr (.inr ⟨g, by rw [sideLen_eq hw s]; omega, w, hw, h2⟩), by omega⟩
  · rintro ⟨⟨h1, w', hw', rfl⟩ | ⟨h1, -⟩ | ⟨g, h1, w', hw', h2⟩, h3⟩
    · cases hw.symm.trans hw'; exact .inl ⟨by exact_mod_cast h1, rfl⟩
    · rw [sideLen_eq hw s] at h1; omega
    · cases hw.symm.trans hw'
      rw [sideLen_eq hw s] at h1
      exact .inr ⟨g, by omega, h2⟩

/-- The side of the interface number k. -/
def sideOf (k : ℕ) : F14.Side := if k = 0 then .left else .right

/-- A sweep on each side. -/
theorem sweep_at {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hs : r.isSweep = true) (b : Bool) :
    ∃ t u, (mosaicRequests (D.A b).h)[i]? = some (.sweep (D.name i r.address.length (b,0)) t u) := by
  obtain ⟨r', h1, h2, _, _, _, _, _, h3⟩ := Duo.req_at hr b
  rw [hs] at h3
  cases r' with
  | sweep a t u => exact ⟨t, u, by rw [h2 0]; exact h1⟩
  | _ => cases h3

/-- **A sweep of both sequences is a sweep of the family.** -/
theorem sweep_inst {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hs : r.isSweep = true) {k : ℕ} (hk : k < 2) :
    Sweep D.world (Nm (port D i true k)) (D.name i r.address.length) (D.tick (.first i)) (D.tick (.last i)) (sideOf k) := by
  have C := D.ctx
  obtain ⟨hm, hx⟩ : P866.moves r = true ∧ P866.explores r = true := by cases r <;> first | exact ⟨rfl, rfl⟩ | cases hs
  have hn : D.world.Rd _ := Duo.rd_of hr hx
  obtain ⟨ct, cu⟩ := Duo.ticks_of hr hm
  have ct : D.world.Cut _ _ := ct
  have cu : D.world.Cut _ _ := cu
  have E := sweep_at hr hs
  have hlt : ∀ᶠ z in D.world.F, D.tick (.first i) z < D.tick (.last i) z := Duo.of_top fun b' => by
    obtain ⟨t, u, h1⟩ := E b'
    filter_upwards [Duo.valid_at h1] with j hv
    obtain ⟨e1, e2⟩ := P2110.sweep_steps (S := (D.A b').stage j) h1
    change ((D.A b').stage j).first i < ((D.A b').stage j).last i
    rw [e1, e2]
    exact hv.2.2.2.2.2.1
  refine ⟨hn, ct, cu, hlt, ?_, ?_⟩
  · rintro t' ⟨τ, rfl, hτ⟩
    rcases Duo.tick_le hn.1 hτ (Duo.ticks_of hr hm).1.choose_spec.2 with h | h
    · refine .inl (h.mono fun z h => ?_)
      rw [congrFun (Duo.ticks_of hr hm).1.choose_spec.1 z]; exact h
    · refine .inr ?_
      have O : ∀ᶠ z in D.F, D.tick τ z ≤ D.tick (.first i) z ∨ D.tick (.last i) z ≤ D.tick τ z := D.ev.2 fun b => by
        obtain ⟨t, u, h1⟩ := E b
        filter_upwards [D.up (D.E b).adm, D.ev.1 hτ b] with j hA h2
        exact sweep_out (S := (D.A b).stage j) hA h1 h2
      filter_upwards [O, h] with z h1 h2
      refine h1.resolve_left fun h3 => h2 ?_
      rw [← congrFun (Duo.ticks_of hr hm).1.choose_spec.1 z]; exact h3
  · have e : ∀ᶠ z in D.world.F, ∀ y w, mosaicState (D.Z z).x (D.name i r.address.length z) (D.tick (.first i) z) = some y → mosaicState (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) = some w →
        port D i true k z = (sideLabels w.frame (sideOf k)).filter fun a => a.1 ∉ y.disk.boundary := Duo.of_top fun b' => by
      obtain ⟨t, u, h1⟩ := E b'
      refine .of_forall fun j y w hy hw => ?_
      obtain ⟨e1, e2⟩ := P2110.sweep_steps (S := (D.A b').stage j) h1
      replace hy : mosaicState ((D.A b').stage j).x _ (((D.A b').stage j).first i) = some y := hy
      replace hw : mosaicState ((D.A b').stage j).x _ (((D.A b').stage j).last i) = some w := hw
      rw [e1] at hy; rw [e2] at hw
      refine (sweep_ports h1 true k _ _ hy hw).trans ?_
      interval_cases k <;> rfl
    filter_upwards [e, C.state hn ct, C.state hn cu] with z e ⟨_, y, hy⟩ ⟨_, w, hw⟩ v d
    have h1 := e y w hy hw
    have h2 : Bd (D.world.x z) (D.name i r.address.length z) (D.tick (.first i) z) v ↔ v ∈ y.disk.boundary := ⟨fun ⟨y', h, h'⟩ => by cases hy.symm.trans h; exact h', fun h => ⟨y, hy, h⟩⟩
    rw [h2]
    have h3 : ∀ d' : ℕ, (v, d') ∈ port D i true k z ↔ (Dep (D.world.x z) (D.name i r.address.length z) (D.tick (.last i) z) (sideOf k) d' v ∧ (d' : ℤ) ≤ sideLen (D.world.x z) (D.name i r.address.length z) (D.tick (.last i) z) (sideOf k)) ∧ v ∉ y.disk.boundary := fun d' => by
      rw [h1, List.mem_filter, mem_side hw, decide_eq_true_iff]; rfl
    constructor
    · rintro ⟨d', rfl, h4⟩; exact (h3 d').1 h4
    · intro h4
      have h5 : 0 ≤ d := by
        rcases h4.1.1 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨g, h, w', hw', h6⟩
        · omega
        · omega
        · cases hw.symm.trans hw'
          have := (List.getElem?_eq_some_iff.1 h6).1
          have e3 := sideLen_eq hw (sideOf k)
          have h : (g : ℤ) = (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) (sideOf k) : ℤ) - d := h
          omega
      obtain ⟨d', rfl⟩ := Int.eq_ofNat_of_zero_le h5
      exact ⟨d', rfl, (h3 d').2 h4⟩

end CriticalFK.P2116
