import CriticalFK.P2117Rings
import CriticalFK.P2116Ports

/-! P2117: the consumers of a slice, both sequences at once: sweeps and terminals of readers (the text of `P2116Ports`, for labels which are `Seen`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2117
open I01 S08 P965 P873 P1514 P1649 P1995 P2116
open P2115 (Settles World Ctx Fixed Duo ite_const)
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)

theorem sgn_or (k : ℕ) : P866.sgn k = 1 ∨ P866.sgn k = -1 := by unfold P866.sgn; split_ifs <;> simp

theorem sgn_nat {k k' : ℕ} : decide (-(P866.sgn k * sg (sideOf k')) = -1) = P1684.nat k k' := by
  unfold P1684.nat sideOf P866.sgn
  by_cases h : k = 0 <;> by_cases h' : k' = 0 <;> simp [h, h', sg]

variable {D : Duo} (G : ∀ b, P1338.Good (D.A b).p (D.A b).ω (D.A b).h (D.A b).m) (K : ∀ b, ∃ l, ∀ᶠ j in atTop, chartMarkKeys ((D.A b).p.finite j (D.A b).ω) (D.A b).h = l)
include G K

/-- The labels created at the interface k of the piece i are seen as arcs. -/
abbrev From (D : Duo) (i k : ℕ) : Prop := Seen D.world (Nm (port D i true k)) (P866.sgn k)

variable {i k i' k' : ℕ} {r r' : MosaicRequest}

/-- **Sweeps as consumers.** -/
theorem to_sweep (P : From D i k) (hr' : (mosaicRequests (D.A false).h)[i']? = some r') (hs : r'.isSweep = true) (hk : k' < 2) : Fixed D.world.F fun z => carry2 (port D i true k z) (port D i' false k' z) := by
  have C := D.ctx
  obtain ⟨hm, hx⟩ : P866.moves r' = true ∧ P866.explores r' = true := by cases r' <;> first | exact ⟨rfl, rfl⟩ | cases hs
  have hn : D.world.Rd _ := Duo.rd_of hr' hx
  obtain ⟨ct, cu⟩ := Duo.ticks_of hr' hm
  have ct : D.world.Cut _ _ := ct
  have cu : D.world.Cut _ _ := cu
  have E := sweep_at hr' hs
  have hlt := (sweep_inst hr' hs hk).lt
  obtain ⟨T, hT1, hT⟩ := ite_const (C.tops _ hn _ _ ct cu hlt (sideOf k'))
  have hl := (C.hp_low (s := sideOf k') hn ct cu (hlt.mono fun _ h => h.le)).1
  have key : ∀ᶠ z in D.world.F, P965.low (D.world.x z) (D.name i' r'.address.length z) (D.tick (.first i') z) (D.tick (.last i') z) (sideOf k') + T ≤ sideLen (D.world.x z) (D.name i' r'.address.length z) (D.tick (.first i') z) (sideOf k') := by
    filter_upwards [hT, hlt, C.state hn ct] with j h1 h2 ⟨h3, _⟩
    have h4 := low_le (x := D.world.x j) (n := D.name i' r'.address.length j) le_rfl h2.le (sideOf k')
    split at h1
    · next h5 => have := h5.low h3 h2; have := h5.lt; omega
    · omega
  refine use_side C (free G) P (sgn_or k) hn ct (sideOf k') (C.hp_add hl T) (key.mono fun z h => ⟨by omega, by simp only [len]; omega⟩) ?_ (P2116.straight G K i k i' k' sgn_nat)
  have e : ∀ᶠ z in D.world.F, ∀ y w, mosaicState (D.Z z).x (D.name i' r'.address.length z) (D.tick (.first i') z) = some y → mosaicState (D.Z z).x (D.name i' r'.address.length z) (D.tick (.last i') z) = some w →
      port D i' false k' z = (sideLabels y.frame (sideOf k')).filter fun a => a.1 ∉ w.disk.boundary := Duo.of_top fun b' => by
    obtain ⟨t, u, h1⟩ := E b'
    refine .of_forall fun j y w hy hw => ?_
    obtain ⟨e1, e2⟩ := P2110.sweep_steps (S := (D.A b').stage j) h1
    replace hy : mosaicState ((D.A b').stage j).x _ (((D.A b').stage j).first i') = some y := hy
    replace hw : mosaicState ((D.A b').stage j).x _ (((D.A b').stage j).last i') = some w := hw
    rw [e1] at hy; rw [e2] at hw
    refine (sweep_ports h1 false k' _ _ hy hw).trans ?_
    interval_cases k' <;> rfl
  filter_upwards [e, C.state hn ct, C.state hn cu, hlt, hT] with z e ⟨H, y, hy⟩ ⟨_, w, hw⟩ h1 h2 v b
  rw [e y w hy hw]
  exact mem_lost H h1 (sideOf k') hy hw h2 v b

/-- **Terminals behind the start as consumers.** -/
theorem to_stop (P : From D i k) (hr' : (mosaicRequests (D.A false).h)[i']? = some r') (hs : ∃ a t, r' = .terminal a t) (hx : P866.explores r' = true) (hk : k' < 2) :
    Fixed D.world.F fun z => carry2 (port D i true k z) (port D i' false k' z) := by
  have C := D.ctx
  have hm : P866.moves r' = true := by obtain ⟨a, t, rfl⟩ := hs; rfl
  have hn : D.world.Rd _ := Duo.rd_of hr' hx
  have ct : D.world.Cut _ _ := (Duo.ticks_of hr' hm).1
  have E := Duo.term_at hr' hs hx
  have e : ∀ᶠ z in D.world.F, ∀ y, mosaicState (D.Z z).x (D.name i' r'.address.length z) (D.tick (.first i') z) = some y → port D i' false k' z =
      (([(y.frame.active :: y.frame.left.reverse ++ [y.frame.target]).zipIdx, sideLabels y.frame .right][k']?).getD []) := Duo.of_top fun b' => by
    obtain ⟨t, h0, h1⟩ := E b'
    filter_upwards [Duo.valid_at h1] with j hv y hy
    obtain ⟨e1, -⟩ := P2110.terminal_steps (S := (D.A b').stage j) h1
    replace hy : mosaicState ((D.A b').stage j).x _ (((D.A b').stage j).first i') = some y := hy
    rw [e1] at hy
    have hp : 0 < requestStep ((D.A b').stage j).x ((D.A b').stage j).P (mosaicRequests (D.A b').h) (D.A b').m (D.name i' r'.address.length (b',0)) t := hv.2.2.2.2 h0
    refine (stop_ports h1 k' _ _ hy).trans ?_
    rw [ite_eq_right (fun h => hp.ne' h.1)]
  have hD := P2116.straight G K i k i' k' sgn_nat
  interval_cases k'
  · refine use_side C (free G) P (sgn_or k) hn ct .left (C.hp_const hn ct (-1)) (.of_forall fun z => ⟨le_rfl, by simp only [len]; omega⟩) ?_ hD
    filter_upwards [e, C.state hn ct] with z e ⟨H, y, hy⟩ v b
    rw [e y hy]
    change (v, b) ∈ (y.frame.active :: y.frame.left.reverse ++ [y.frame.target]).zipIdx ↔ _
    obtain ⟨h1, h2⟩ := dep_reads .left hy
    rw [List.mem_zipIdx_iff_getElem?]
    simp only [len, sub_neg_eq_add]
    change (y.frame.active :: y.frame.left.reverse ++ [y.frame.target])[b]? = some v ↔ _
    have h2' : ∀ (k : ℕ) w, (y.frame.active :: y.frame.left.reverse ++ [y.frame.target])[k]? = some w → ∀ w', Dep (D.Z z).x (D.name i' r'.address.length z) (D.tick (.first i') z) .left (0 + k) w' ↔ w = w' := h2
    have h1' : (y.frame.active :: y.frame.left.reverse ++ [y.frame.target]).length = (((sideLen (D.Z z).x (D.name i' r'.address.length z) (D.tick (.first i') z) .left + 2 : ℕ) : ℤ) - 0).toNat := h1
    constructor
    · intro h
      have h3 := (h2' b v h v).2 rfl
      rw [zero_add] at h3
      have h4 := (List.getElem?_eq_some_iff.1 h).1
      rw [h1'] at h4
      refine ⟨h3, ?_⟩
      change (b : ℤ) ≤ (sideLen (D.Z z).x (D.name i' r'.address.length z) (D.tick (.first i') z) .left : ℤ) + 1
      omega
    · rintro ⟨h3, h4⟩
      have h4 : (b : ℤ) ≤ (sideLen (D.Z z).x (D.name i' r'.address.length z) (D.tick (.first i') z) .left : ℤ) + 1 := h4
      have h5 : b < (y.frame.active :: y.frame.left.reverse ++ [y.frame.target]).length := by rw [h1']; omega
      rw [List.getElem?_eq_getElem h5]
      have := (h2' b _ (List.getElem?_eq_getElem h5) v).1 (by rw [zero_add]; exact h3)
      rw [this]
  · refine use_side C (free G) P (sgn_or k) hn ct .right (C.hp_const hn ct 0) (.of_forall fun z => ⟨by omega, by simp only [len]; omega⟩) ?_ hD
    filter_upwards [e, C.state hn ct] with z e ⟨H, y, hy⟩ v b
    rw [e y hy, sub_zero]
    exact mem_side hy .right v b


end CriticalFK.P2117
#print axioms CriticalFK.P2117.to_sweep
#print axioms CriticalFK.P2117.to_stop
