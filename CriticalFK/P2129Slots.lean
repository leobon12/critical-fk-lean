import CriticalFK.P2129Meet
import CriticalFK.P2127
import CriticalFK.P1793
import CriticalFK.P1648Read

/-! P2129: the slots and the output ports of a sweep and of a terminal. A label is used up exactly if its base is used up and its triangle lies outside (`slot_iff`); a
triangle of a sweep whose base is not used up has its base on an output port (`sweep_open`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2129
open I01 S03 P1856 P2051 P872 P873 P2045 P2138 P1649
open P865 (Adm request_eq isRing)

section states
variable {x : PalmSample} {n : S12.Address}

/-- The steps between two states use up what is lost. -/
theorem between_iff {c : FanCaller (mp x)} (hc : mosaicCaller x n = some c) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ (mosaicTrace x n).length) {d} :
    d ∈ Between x n a b ↔ d ∈ St x n a ∧ d ∉ St x n b := by
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    obtain ⟨z, e, hz, he, h4, h5⟩ := h3
    refine ⟨?_, fun h => disjoint_left.1 (at_st hc h2) ⟨z, e, hz, he, h4, h5⟩ h⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨_, P874.requestState_zero hc, (state_anti hc (Nat.zero_le l) (P874.requestState_zero hc) hz).2 h4⟩
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨-, -, -, -, -, hw⟩ := step_data hc (List.getElem?_eq_getElem (show a < (mosaicTrace x n).length by omega))
      exact ⟨_, hw, (state_anti hc h1 hw hz).2 h4⟩
  · rintro ⟨h1, h2⟩
    induction b, hab using Nat.le_induction with
    | base => exact absurd h1 h2
    | succ b hab ih =>
      by_cases h3 : d ∈ St x n b
      · obtain ⟨z, hz, h3⟩ := h3
        obtain ⟨-, -, -, -, -, hw⟩ := step_data hc (List.getElem?_eq_getElem (show b < (mosaicTrace x n).length by omega))
        exact ⟨b, hab, Nat.lt_succ_self _, z, _, hz, List.getElem?_eq_getElem (by omega), h3, fun h => h2 ⟨_, hw, h⟩⟩
      · obtain ⟨l, g1, g2, g3⟩ := ih (by omega) h3
        exact ⟨l, g1, by omega, g3⟩
end states

section scene
variable {S : Scene}

theorem Num.ports {k i r} (H : Num S k i r) (b : Bool) (y : ℕ) : port S k b y = ((if b then (pc S i r).outputs else (pc S i r).inputs)[y]?).getD [] := by
  have : port S k b y = chartInterface S.real.sample S.real.scale S.code.key.requests S.real.marks (i,b,y) := by
    unfold P2051.port; rw [H.1]; rfl
  rw [this, P1648.port_read H.2]

theorem fresh_iff {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M) (E : List ℕ) (y v b : ℕ) :
    (v,b) ∈ ((z.freshSides E)[y]?).getD [] ↔ (y = 0 ∨ y = 1) ∧ (v,b) ∈ sideLabels z.frame (P1793.sd y) ∧ v ∉ E := by
  match y with
  | 0 => simp [PeelState.freshSides, P1793.sd]
  | 1 => simp [PeelState.freshSides, P1793.sd]
  | y + 2 => simp [PeelState.freshSides]

/-- What a sweep reads. -/
structure Swept (S : Scene) (k i : ℕ) (n : S12.Address) (r : MosaicRequest) (z w : PeelState (mp S.real.sample)) : Prop where
  alive : Alive S.real.sample n
  lt : (pc S i r).first < (pc S i r).last
  len : (pc S i r).last ≤ (mosaicTrace S.real.sample n).length
  before : mosaicState S.real.sample n (pc S i r).first = some z
  after : mosaicState S.real.sample n (pc S i r).last = some w
  inp : ∀ y v b, (v,b) ∈ port S k false y ↔ (y = 0 ∨ y = 1) ∧ (v,b) ∈ sideLabels z.frame (P1793.sd y) ∧ v ∉ w.disk.boundary
  out : ∀ y v b, (v,b) ∈ port S k true y ↔ (y = 0 ∨ y = 1) ∧ (v,b) ∈ sideLabels w.frame (P1793.sd y) ∧ v ∉ z.disk.boundary

theorem Num.swept (hF : S.Fit) {k i n t u} (H : Num S k i (.sweep n t u)) : ∃ z w, Swept S k i n (.sweep n t u) z w := by
  have hV := (adm hF).valid i _ H.2
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hV.2.1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hV.2.2.1
  have s1 : mosaicState S.real.sample n (pc S i (.sweep n t u)).first = some z := hz
  have s2 : mosaicState S.real.sample n (pc S i (.sweep n t u)).last = some w := hw
  have hlt : (pc S i (.sweep n t u)).first < (pc S i (.sweep n t u)).last := by
    have := hV.2.2.2; rw [request_eq] at this; exact this.2.2.1
  have hlen := P1374.state_length (by rw [s2]; rfl : (mosaicState S.real.sample n (pc S i (.sweep n t u)).last).isSome)
  refine ⟨z, w, P1793.alive_step (List.getElem?_eq_getElem (hlt.trans_le hlen)), hlt, hlen, s1, s2, fun y v b => ?_, fun y v b => ?_⟩
  · have : (pc S i (.sweep n t u)).inputs = z.freshSides w.disk.boundary := by simp only [MosaicPiece.inputs, request_eq, hz, hw]
    rw [H.ports, ← fresh_iff]; simp only [Bool.false_eq_true, ite_false, this]
  · have : (pc S i (.sweep n t u)).outputs = w.freshSides z.disk.boundary := by simp only [MosaicPiece.outputs, request_eq, hz, hw]
    rw [H.ports, ← fresh_iff]; simp only [ite_true, this]

theorem on_label {x : PalmSample} {n : S12.Address} {l : ℕ} {z} (hz : mosaicState x n l = some z) {v} (A : Alive x n) (h : v ∈ z.disk.boundary) (hT : ¬ IsT x n l v) :
    ∃ y b, (y = 0 ∨ y = 1) ∧ (v,b) ∈ sideLabels z.frame (P1793.sd y) := by
  rcases (P1649.bd_iff A).1 ⟨z, hz, h⟩ with ⟨z', h1, h2⟩ | h | ⟨s, g, z', h1, h2⟩
  · cases hz.symm.trans h1
    exact ⟨0, 0, .inl rfl, P1649.mem_sideLabels.2 (.inl ⟨rfl, h2.symm⟩)⟩
  · exact absurd h hT
  · cases hz.symm.trans h1
    have h3 := (List.getElem?_eq_some_iff.1 h2).1
    cases s with
    | left => exact ⟨0, _, .inl rfl, P1649.mem_sideLabels.2 (.inr ⟨g, Nat.add_sub_cancel' h3.le, h2⟩)⟩
    | right => exact ⟨1, _, .inr rfl, P1649.mem_sideLabels.2 (.inr ⟨g, Nat.add_sub_cancel' h3.le, h2⟩)⟩

theorem label_on {x : PalmSample} {n : S12.Address} {l : ℕ} {z} (hz : mosaicState x n l = some z) {v b s} (A : Alive x n) (h : (v,b) ∈ sideLabels z.frame s) : v ∈ z.disk.boundary := by
  rcases P1649.mem_sideLabels.1 h with ⟨-, rfl⟩ | ⟨g, -, h2⟩
  · exact P874.active_boundary (A.valid hz)
  · exact (P1649.mem_boundary (A.valid hz)).2 (.inr (.inr ⟨s, g, h2⟩))

/-- The sweep uses up the labels which it finds and does not leave. -/
theorem Swept.slot {k i n r z w} (W : Swept S k i n r z w) {v} : (∃ y b, (v,b) ∈ port S k false y) ↔ v ∈ z.disk.boundary ∧ v ∉ w.disk.boundary := by
  constructor
  · rintro ⟨y, b, h⟩
    obtain ⟨-, h1, h2⟩ := (W.inp y v b).1 h
    exact ⟨label_on W.before W.alive h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨y, b, h3, h4⟩ := on_label W.before W.alive h1 fun hT => h2 (by
      obtain ⟨w', hw, h⟩ := ((isT_iff W.alive ⟨z, W.before⟩ ⟨w, W.after⟩).1 hT).bd W.alive
      cases W.after.symm.trans hw; exact h)
    exact ⟨y, b, (W.inp y v b).2 ⟨h3, h4, h2⟩⟩

theorem Swept.made {k i n r z w} (W : Swept S k i n r z w) {v} (h1 : v ∈ w.disk.boundary) (h2 : v ∉ z.disk.boundary) : ∃ y b, (v,b) ∈ port S k true y := by
  obtain ⟨y, b, h3, h4⟩ := on_label W.after W.alive h1 fun hT => h2 (by
    obtain ⟨w', hw, h⟩ := ((isT_iff W.alive ⟨z, W.before⟩ ⟨w, W.after⟩).2 hT).bd W.alive
    cases W.before.symm.trans hw; exact h)
  exact ⟨y, b, (W.out y v b).2 ⟨h3, h4, h2⟩⟩
end scene
end CriticalFK.P2129
