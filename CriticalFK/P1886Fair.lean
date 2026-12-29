import CriticalFK.P1886Between
import CriticalFK.P1886Same
import CriticalFK.P1886Ends

/-! P1886: at a sample whose perimeters are independent (`Free`), equal values have equal weights; so `Honest` holds there (`honest_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1886
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue AtBirth sourceAt rightAt)
open P1801 (Comm Ports adr mem_comm comm_eq Plain SameType Near Shadow Honest)
open P965 (rimLen sideLen)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a a0 : S12.Address} {l : List S12.Address} {Z A : Prop}

/-- The perimeters on the way to the consumer satisfy no small relation. -/
structure Free (c : FiniteChartCode) (t : BoundaryPort) (L : List S12.Address) (A : Prop) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop where
  line : ∀ g : S12.Address → ℤ, (∀ a, -4 ≤ g a ∧ g a ≤ 4) → rsum x L g = 0 → ∀ a ∈ L, g a = 0
  cut : ¬ A → ∀ g : S12.Address → ℤ, (∀ a, -4 ≤ g a ∧ g a ≤ 4) → rest c t x P m + rsum x L g = 0 →
    sideLen x (adr c t) (firstAt x P m (reqs c) t.1) .left = sideLen x (adr c t) 0 .left ∧ sideLen x (adr c t) (firstAt x P m (reqs c) t.1) .right = sideLen x (adr c t) 0 .right

theorem way_next {L} (h : Way a0 L) : ∀ n l, L = n :: l → ∀ a ∈ L, a ≠ n → ∃ s, child a s ∈ L := by
  induction h with
  | one => rintro n l e a ha hne; cases e; exact (hne (List.mem_singleton.1 ha)).elim
  | @cons b l' s' h ih =>
    rintro n l e a ha hne
    cases e
    rcases List.mem_cons.1 ha with h1 | h1
    · exact (hne h1).elim
    · by_cases h2 : a = b
      · subst h2; exact ⟨s', List.mem_cons_self⟩
      · obtain ⟨s, hs⟩ := ih _ _ rfl a h1 h2
        exact ⟨s, List.mem_cons_of_mem _ hs⟩

namespace Ctx
variable (X : Ctx c s t a0 l Z A)
include X

/-- Above the consumer all common slots are on one side. -/
theorem side_above (hx : c.Realized x P m) (ha : a ∈ adr c t :: l) (hne : a ≠ adr c t) {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m) :
    y.1.1 ∈ rightAt x a ↔ w.1.1 ∈ rightAt x a := by
  obtain ⟨s', hs'⟩ := way_next X.way _ _ rfl a ha hne
  have key : ∀ y ∈ Comm c s t x P m, ∃ e σ k, (mosaicTrace x a)[birthStep x a s']? = some e ∧ e.step = .bridge σ k ∧ (y.1.1 ∈ rightAt x a ↔ σ = .right) := by
    intro y hy
    have h1 := (X.rims hx hy ha).2
    have h2 := (X.rims hx hy hs').2
    obtain ⟨d, hd, -⟩ := P1804.caller_of_rim h2
    obtain ⟨e0, c0, hc0, he0, -⟩ := birth_data hd
    have H := P1804.alive_of he0
    obtain ⟨e, σ, k, g, h3, h4, h5, -⟩ := P1804.bridge_slot H (P1805.rim_bd h1) h2 (Nat.zero_le _)
    refine ⟨e, σ, k, h3, h4, ?_⟩
    rw [P1793.right_iff]
    exact ⟨fun ⟨g', h6⟩ => (h5.uniq H h6).1, fun h => ⟨g, h ▸ h5⟩⟩
  obtain ⟨e, σ, k, h1, h2, h3⟩ := key y hy
  obtain ⟨e', σ', k', h1', h2', h3'⟩ := key w hw
  cases h1.symm.trans h1'
  rw [h2] at h2'
  cases h2'
  rw [h3, h3']

/-- **Equal values have equal weights.** -/
theorem weights (hx : c.Realized x P m) (hF : Free c t (adr c t :: l) A x P m) {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m)
    (hv : pairValue (P1684.nat s.2.2 t.2.2) y = pairValue (P1684.nat s.2.2 t.2.2) w) :
    y.1.1 = w.1.1 ∨ ¬ Cross c t A x y ∧ ¬ Cross c t A x w ∧ ∀ a ∈ adr c t :: l, wt c t a0 Z A x y a = wt c t a0 Z A x w a := by
  obtain ⟨M, hM⟩ := X.value hx
  have h1 := hM y hy
  have h2 := hM w hw
  rw [hv] at h1
  have E := X.eat x P m hx
  have bd : ∀ v v' : (ℕ × ℕ) × (ℕ × ℕ), ∀ a, -4 ≤ wt c t a0 Z A x v a - wt c t a0 Z A x v' a ∧ wt c t a0 Z A x v a - wt c t a0 Z A x v' a ≤ 4 := fun v v' a => by
    have := wt_bound (c := c) (t := t) (a0 := a0) (Z := Z) (A := A) (x := x) v a
    have := wt_bound (c := c) (t := t) (a0 := a0) (Z := Z) (A := A) (x := x) v' a
    omega
  have one : ∀ v v', rest c t x P m + (rsum x (adr c t :: l) (wt c t a0 Z A x v) - rsum x (adr c t :: l) (wt c t a0 Z A x v')) = 0 → ¬ A →
      sideLen x (adr c t) (firstAt x P m (reqs c) t.1) .left = sideLen x (adr c t) 0 .left ∧ sideLen x (adr c t) (firstAt x P m (reqs c) t.1) .right = sideLen x (adr c t) 0 .right :=
    fun v v' h hA => hF.cut hA _ (bd v v') (by rw [rsum_sub]; exact h)
  by_cases cy : Cross c t A x y <;> by_cases cw : Cross c t A x w
  · exact .inl (E.one y hy w hw cy cw)
  · exfalso
    refine E.short y hy cy ?_
    rw [ite_eq_left cy] at h1
    rw [ite_eq_right cw] at h2
    rcases sgn_cases t.2.2 with h3 | h3 <;> rw [h3] at h1 h2
    · exact one w y (by linarith) cy.1
    · exact one y w (by linarith) cy.1
  · exfalso
    refine E.short w hw cw ?_
    rw [ite_eq_right cy] at h1
    rw [ite_eq_left cw] at h2
    rcases sgn_cases t.2.2 with h3 | h3 <;> rw [h3] at h1 h2
    · exact one y w (by linarith) cw.1
    · exact one w y (by linarith) cw.1
  · refine .inr ⟨cy, cw, fun a ha => ?_⟩
    rw [ite_eq_right cy] at h1
    rw [ite_eq_right cw] at h2
    have := hF.line _ (bd y w) (by rw [rsum_sub]; linarith) a ha
    linarith

/-- Equal weights and positions which are not 0 give equal types. -/
theorem type_eq (hx : c.Realized x P m) {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m) (cy : ¬ Cross c t A x y) (cw : ¬ Cross c t A x w)
    (he : ∀ a ∈ adr c t :: l, wt c t a0 Z A x y a = wt c t a0 Z A x w a) (h1 : y.2.2 ≠ 0) (h2 : w.2.2 ≠ 0) (h3 : y.1.2 ≠ 0) (h4 : w.1.2 ≠ 0) : SameType c t x y.1.1 x w.1.1 := by
  intro a ha
  have r1 := way_rims X.first X.ports hx X.way hy ha
  have r2 := way_rims X.first X.ports hx X.way hw ha
  refine ⟨r1.trans r2.symm, fun hm hb => ?_⟩
  have hL := r1.1 hm
  constructor
  · have := he a hL
    unfold wt base at this
    simp only [h1, h2, h3, h4, hb, and_false, ite_false, sub_zero, add_zero, not_false_eq_true, and_true] at this
    split_ifs at this <;> omega
  · by_cases hne : a = adr c t
    · subst hne
      by_cases hA : A
      · rw [(X.eat x P m hx).typ hA y hy h1 hb, (X.eat x P m hx).typ hA w hw h2 hb]
      · have cy : ¬ (_ ↔ _) := fun h => cy ⟨hA, h⟩
        have cw : ¬ (_ ↔ _) := fun h => cw ⟨hA, h⟩
        tauto
    · exact X.side_above hx hL hne hy hw

/-- **Slots which pass over rims.** -/
theorem fair (hS : Steady c) (hSh : Shadow c) (hP : Plain c) (hx : c.Realized x P m) (hF : Free c t (adr c t :: l) A x P m) : Fair c s t x P m (P1684.nat s.2.2 t.2.2) := by
  have eqv : ∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, y.1.1 = w.1.1 → y = w := fun y hy w hw h => by
    obtain ⟨p1, p2, p3, -⟩ := hP s t X.ports _ _ _ hx
    exact comm_eq p1 p3 hy hw (congrArg Prod.snd (P1801.once p2 (mem_comm.1 hy).1 (mem_comm.1 hw).1 h))
  have pass : ∀ {x' P' m'}, c.Realized x' P' m' → ∀ y ∈ Comm c s t x P m, ∀ y' ∈ Comm c s t x' P' m', Near c s x P m y.1.2 x' P' m' y'.1.2 →
      (∀ a ∈ adr c t :: l, wt c t a0 Z A x y a = wt c t a0 Z A x' y' a) ∧ (Cross c t A x y ↔ Cross c t A x' y') := fun hx' y hy y' hy' hN =>
    let ⟨k1, k2, k3⟩ := hSh s t X.ports _ _ _ _ _ _ hx hx' y hy y' hy' hN
    X.pass hS hx hx' hy k1 k2 k3
  refine ⟨fun y hy w hw hN => ?_, fun y hy w hw hv => ?_⟩
  · obtain ⟨k1, k2⟩ := pass hx y hy w hw hN
    exact X.value_eq hx hy hw k1 k2
  have W : (∀ a ∈ adr c t :: l, wt c t a0 Z A x y a = wt c t a0 Z A x w a) ∧ (Cross c t A x y ↔ Cross c t A x w) := by
    rcases X.weights hx hF hy hw hv with h | ⟨h1, h2, h3⟩
    · rw [eqv y hy w hw h]; exact ⟨fun _ _ => rfl, .rfl⟩
    · exact ⟨h3, iff_of_false h1 h2⟩
  refine ⟨fun x' P' m' hx' y' hy' w' hw' h1 h2 => ?_, fun u hu h1 h2 => ?_, fun h1 h2 h3 h4 => ?_⟩
  · obtain ⟨k1, k2⟩ := pass hx' y hy y' hy' h1
    obtain ⟨k3, k4⟩ := pass hx' w hw w' hw' h2
    exact X.value_eq hx' hy' hw' (fun a ha => by rw [← k1 a ha, ← k3 a ha, W.1 a ha]) (k2.symm.trans (W.2.trans k4))
  · rcases X.weights hx hF hy hw hv with h | ⟨k1, k2, k3⟩
    · obtain rfl := eqv y hy w hw h
      obtain ⟨p1, -, p3, -⟩ := hP s t X.ports _ _ _ hx
      rw [comm_eq p1 p3 hu hy (le_antisymm h2 h1)]
    · exact X.between hx hy hw hu h1 h2 k3 k1 k2
  · rcases X.weights hx hF hy hw hv with h | ⟨k1, k2, k3⟩
    · rw [eqv y hy w hw h]; exact fun a _ => ⟨.rfl, fun _ _ => ⟨.rfl, .rfl⟩⟩
    · exact X.type_eq hx hy hw k1 k2 k3 h1 h2 h3 h4

end Ctx

/-- Slots off the rims. -/
theorem fair_off (hO : Off c s t) (hP : Plain c) (hp : Ports s t) (hx : c.Realized x P m) (hb : ∀ a ε, (reqs c)[t.1]? ≠ some (.bridge a ε)) :
    Fair c s t x P m (P1684.nat s.2.2 t.2.2) := by
  refine ⟨fun y hy w hw _ => off_const hO hp hx hP hb y hy w hw, fun y hy w hw _ => ⟨fun x' P' m' hx' y' hy' w' hw' _ _ => off_const hO hp hx' hP hb y' hy' w' hw',
    fun u hu _ _ => off_const hO hp hx hP hb u hu y hy, fun _ _ _ _ a ha => ⟨iff_of_false (hO x P m hx y hy a ha) (hO x P m hx w hw a ha), fun h => (hO x P m hx y hy a ha h).elim⟩⟩⟩

end CriticalFK.P1886
