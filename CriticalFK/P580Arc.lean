import CriticalFK.P587Place
import CriticalFK.P587Apart

/-! P580: literal persistence of an untouched arc through the earlier runs in one offspring disk
(p. 184). If no slot within distance `M` of `y` has been consumed, then the arc around `y` lies in one
polygon, in order. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P580
open I01 F14 S19 P587

/-- Two neighbours which both survive one step stay neighbours. -/
theorem step_adj {q s : ℕ} {a : Step} (ha : a.Valid q) (hs : 0 < s) (hq : s + 1 < q) :
    (∀ i, (stepSlot q s a).1 = some i → (stepSlot q (s+1) a).1 = some (i+1) ∨
      ((stepSlot q (s+1) a).1 = none ∧ (stepSlot q (s+1) a).2 = 0)) ∧
    ((stepSlot q s a).1 = none → (stepSlot q s a).2 ≠ 0 →
      (stepSlot q (s+1) a).1 = none ∧
        ((stepSlot q (s+1) a).2 = (stepSlot q s a).2 + 1 ∨ (stepSlot q (s+1) a).2 = 0)) := by
  have hmod : ∀ {x m : ℕ}, x ≤ m → x % m = 0 ∨ x % m = x := fun {x m} h1 => by
    rcases h1.eq_or_lt with rfl | h1
    · exact Or.inl (Nat.mod_self x)
    · exact Or.inr (Nat.mod_eq_of_lt h1)
  rcases a with ⟨side,j⟩ | ⟨side,runs⟩ <;> cases side
  · obtain ⟨h1,-,-⟩ := ha
    simp only [stepSlot]
    split_ifs <;> simp <;> omega
  · obtain ⟨h1,-,-⟩ := ha
    simp only [stepSlot]
    have h3 := @hmod s (q-(j+2))
    have h4 := @hmod (s+1) (q-(j+2))
    split_ifs <;> simp <;> omega
  · obtain ⟨h1,h2⟩ := ha
    simp only [stepSlot]
    simp; omega
  · obtain ⟨h1,h2⟩ := ha
    simp only [stepSlot]
    have h3 := @hmod s (q+runs.length-2) (by omega)
    have h4 := @hmod (s+1) (q+runs.length-2) (by omega)
    simp; omega

theorem dest_adj (w : Word) : ∀ (q : ℕ), ValidWord q w → ∀ s z z', s + 1 < q →
    slotDestination q s w = some z → slotDestination q (s+1) w = some z' →
      z'.1 = z.1 ∧ z'.2 = z.2 + 1 := by
  induction w with
  | nil =>
    intro q _ s z z' _ h h'
    rcases s with _ | s
    · simp [dest_zero] at h
    simp only [slotDestination, Option.some.injEq] at h h'
    subst h; subst h'; exact ⟨rfl,rfl⟩
  | cons a w ih =>
    intro q hq s z z' hs h h'
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp [dest_zero] at h
    obtain ⟨f1,f2⟩ := step_adj hq.1 hs0 hs
    have hf := step_facts (a := a) hq.1 hs0 hs0 (by omega) (by omega)
    have hf' := step_facts (a := a) hq.1 (Nat.succ_pos s) (Nat.succ_pos s) hs hs
    rw [dest_cons hs0] at h
    rw [dest_cons (Nat.succ_pos s)] at h'
    cases h1 : (stepSlot q s a).1 with
    | some i =>
      rw [h1] at h
      obtain rfl := Option.some.inj h
      rcases f1 i h1 with h2 | ⟨h2,h3⟩
      · rw [h2] at h'
        obtain rfl := Option.some.inj h'
        exact ⟨rfl,rfl⟩
      · rw [h2, h3] at h'
        simp [dest_zero] at h'
    | none =>
      rw [h1] at h
      by_cases h0 : (stepSlot q s a).2 = 0
      · rw [h0] at h; simp [dest_zero] at h
      obtain ⟨g1,g2⟩ := f2 h1 h0
      rw [g1] at h'
      rcases g2 with g2 | g2
      swap
      · rw [g2] at h'; simp [dest_zero] at h'
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨x',hx',rfl⟩ := Option.map_eq_some_iff.1 h'
      rw [g2] at hx'
      have h5 : (stepSlot q s a).2 + 1 < a.next q := by
        rw [← g2]; exact hf'.2.1 g1 (by rw [g2]; omega)
      obtain ⟨e1,e2⟩ := ih _ hq.2 _ _ _ h5 hx hx'
      exact ⟨by simp [e1], e2⟩

/-- Neighbours in the polygon in which they lie. -/
def Adj (P : PolygonState) (y y' : ℕ) : Prop := ∃ (key : List ℕ) (a : ℕ) (F : S08.Filling),
  P.polygon key = some F ∧ P.place y = some (key,a) ∧ P.place y' = some (key,(a+1) % F.1)

theorem adj_after {k : ℕ} {P : PolygonState} (h : Good k P) {seed : Option ℕ} {c : List Bool}
    {r : HelperRun} (hr : P.run seed c = some r) {y y' : ℕ} (hA : Adj P y y')
    (hy : ((P.after k r).place y).isSome) (hy' : ((P.after k r).place y').isSome) :
    Adj (P.after k r) y y' := by
  obtain ⟨key,a,F,hF,h1,h2⟩ := hA
  have hG := good_after h hr
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.1 hy
  obtain ⟨z',hz'⟩ := Option.isSome_iff_exists.1 hy'
  obtain ⟨F₁,g1,g2⟩ := hG.bound _ _ hz
  obtain ⟨F₂,g3,g4⟩ := hG.bound _ _ hz'
  have ha : a < F.1 := by
    obtain ⟨F',f1,f2⟩ := h.bound _ _ h1
    dsimp only at f1 f2
    rw [hF] at f1; rw [Option.some.inj f1]; exact f2
  obtain ⟨hrF,hT⟩ := P574.run_some hr
  have hval := segment_valid hT
  have hz0 := hz
  have hz0' := hz'
  simp only [PolygonState.after, h1, h2, Option.bind_some] at hz hz'
  by_cases hk : key = r.key
  · subst hk
    rw [hrF] at hF
    obtain rfl := Option.some.inj hF
    have hslot : r.slot < r.filling.1 := by
      obtain ⟨y₀,-,hy₀⟩ := run_from hr
      obtain ⟨F',f1,f2⟩ := h.bound _ _ hy₀
      dsimp only at f1 f2
      rw [hrF] at f1; rw [Option.some.inj f1]; exact f2
    simp only [ite_true] at hz hz'
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨v',hv',rfl⟩ := Option.map_eq_some_iff.1 hz'
    set ρ := (a+r.filling.1-r.slot) % r.filling.1 with hρ
    have hρF : ρ < r.filling.1 := Nat.mod_lt _ (by omega)
    have hρ' : ((a+1)%r.filling.1+r.filling.1-r.slot) % r.filling.1 = (ρ+1) % r.filling.1 := by
      have e1 := rot_lt ha hslot
      have e2 := rot_lt (Nat.mod_lt (a+1) (by omega : 0 < r.filling.1)) hslot
      rw [mod_if (show a+1 < 2*r.filling.1 by omega)] at e2 ⊢
      rw [e2, mod_if (show ρ+1 < 2*r.filling.1 by omega)]
      rw [hρ, e1]
      split_ifs <;> omega
    rw [hρ'] at hv'
    have hlt : ρ + 1 < r.filling.1 := by
      by_contra hn
      rw [show ρ + 1 = r.filling.1 by omega, Nat.mod_self, dest_zero] at hv'
      exact absurd hv' (by simp)
    rw [Nat.mod_eq_of_lt hlt] at hv'
    obtain ⟨e1,e2⟩ := dest_adj _ _ hval _ _ _ hlt hv hv'
    dsimp only at g1 g2 g3 g4
    rw [e1, g1] at g3
    obtain rfl := Option.some.inj g3
    refine ⟨_,_,F₁,g1,hz0,?_⟩
    rw [hz0', e1, e2, Nat.mod_eq_of_lt (by rw [← e2]; exact g4)]
  · simp only [hk, ite_false] at hz hz'
    obtain rfl := Option.some.inj hz
    refine ⟨key,a,F,?_,hz0,?_⟩
    · have hex : ¬ ∃ u ≤ r.trace.steps.length, key = r.key ++ [k,u] := by
        rintro ⟨u,-,hu⟩
        exact lt_irrefl _ (h.name _ _ h1 _ _ _ hu)
      simp only [PolygonState.after, hk, ite_false, hex, dite_false]
      exact hF
    · rw [hz0']; exact hz'.symm

variable (J : S08.Filling) (seed : ℕ → Option ℕ) (c : ℕ → List Bool)

theorem alive_of_succ {k y : ℕ} (h : ((polygonsBefore J seed c (k+1)).place y).isSome) :
    ((polygonsBefore J seed c k).place y).isSome := by
  simp only [polygonsBefore] at h
  cases hr : (polygonsBefore J seed c k).run (seed k) (c k) with
  | none => rw [hr] at h; exact h
  | some r =>
    rw [hr] at h
    simp only [PolygonState.after] at h
    cases hp : (polygonsBefore J seed c k).place y with
    | none => rw [hp] at h; simp at h
    | some x => rfl

theorem adj_before (k : ℕ) {y : ℕ} (hyJ : y < J.1)
    (hy : ((polygonsBefore J seed c k).place y).isSome)
    (hy' : ((polygonsBefore J seed c k).place ((y+1) % J.1)).isSome) :
    Adj (polygonsBefore J seed c k) y ((y+1) % J.1) := by
  induction k with
  | zero =>
    refine ⟨[],y,J,by simp [polygonsBefore, initialPolygons],
      by simp [polygonsBefore, initialPolygons, hyJ], ?_⟩
    simp [polygonsBefore, initialPolygons, Nat.mod_lt _ (by omega : 0 < J.1)]
  | succ k ih =>
    have h := ih (alive_of_succ J seed c hy) (alive_of_succ J seed c hy')
    have hG := good_before J seed c k
    simp only [polygonsBefore] at hy hy' ⊢
    cases hr : (polygonsBefore J seed c k).run (seed k) (c k) with
    | none => rw [hr] at hy hy'; exact h
    | some r => rw [hr] at hy hy'; exact adj_after hG hr h hy hy'

def Untouched (P : PolygonState) (y M : ℕ) : Prop :=
  ∀ s ≤ M, (P.place ((y+s) % J.1)).isSome ∧ (P.place ((y+s*(J.1-1)) % J.1)).isSome

theorem back_mod {n x s : ℕ} (hn : 0 < n) :
    ((x + (s+1)*(n-1)) % n + 1) % n = (x + s*(n-1)) % n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.mod_add_mod, Nat.succ_sub_one, show x + (s+1)*m + 1 = x + s*m + (m+1) by ring,
    Nat.add_mod_right]

theorem add_one_inj {n a b : ℕ} (ha : a < n) (hb : b < n) (h : (a+1)%n = (b+1)%n) : a = b := by
  rw [mod_if (show a+1 < 2*n by omega), mod_if (show b+1 < 2*n by omega)] at h
  split_ifs at h <;> omega

/-- The arc lies in one polygon, in order, in both directions. -/
theorem arc {k y a M : ℕ} {key : List ℕ} {F : S08.Filling} (hyJ : y < J.1)
    (hF : (polygonsBefore J seed c k).polygon key = some F)
    (hy : (polygonsBefore J seed c k).place y = some (key,a))
    (hU : Untouched J (polygonsBefore J seed c k) y M) :
    ∀ s ≤ M, (polygonsBefore J seed c k).place ((y+s) % J.1) = some (key,(a+s) % F.1) ∧
      (polygonsBefore J seed c k).place ((y+s*(J.1-1)) % J.1) = some (key,(a+s*(F.1-1)) % F.1) := by
  have hG := good_before J seed c k
  have hJ0 : 0 < J.1 := by omega
  have ha : a < F.1 := by
    obtain ⟨F',f1,f2⟩ := hG.bound _ _ hy
    dsimp only at f1 f2
    rw [hF] at f1; rw [Option.some.inj f1]; exact f2
  have hF0 : 0 < F.1 := by omega
  intro s
  induction s with
  | zero => intro _; simp [Nat.mod_eq_of_lt hyJ, Nat.mod_eq_of_lt ha, hy]
  | succ s ih =>
    intro hs
    obtain ⟨h1,h2⟩ := ih (by omega)
    constructor
    · have e : ((y+s) % J.1 + 1) % J.1 = (y+(s+1)) % J.1 := by rw [Nat.mod_add_mod, add_assoc]
      obtain ⟨key',a',F',g1,g2,g3⟩ := adj_before J seed c k (Nat.mod_lt (y+s) hJ0)
        (hU s (by omega)).1 (by rw [e]; exact (hU (s+1) hs).1)
      rw [h1] at g2
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj g2)
      rw [hF] at g1
      obtain rfl := Option.some.inj g1
      rw [e] at g3
      rw [g3, Nat.mod_add_mod, add_assoc]
    · obtain ⟨key',a',F',g1,g2,g3⟩ := adj_before J seed c k
        (Nat.mod_lt (y+(s+1)*(J.1-1)) hJ0) (hU (s+1) hs).2
        (by rw [back_mod hJ0]; exact (hU s (by omega)).2)
      rw [back_mod hJ0, h2] at g3
      obtain ⟨rfl,g5⟩ := Prod.mk.inj (Option.some.inj g3)
      rw [hF] at g1
      obtain rfl := Option.some.inj g1
      have ha' : a' < F.1 := by
        obtain ⟨F',f1,f2⟩ := hG.bound _ _ g2
        dsimp only at f1 f2
        rw [hF] at f1; rw [Option.some.inj f1]; exact f2
      rw [g2]
      refine congrArg _ (Prod.ext rfl ?_)
      exact add_one_inj ha' (Nat.mod_lt _ hF0) (by rw [back_mod hF0]; exact g5.symm)

/-- The margins of the starting polygon are at least `M`. -/
theorem margin_ge {k y a M : ℕ} {key : List ℕ} {F : S08.Filling} (hyJ : y < J.1)
    (hF : (polygonsBefore J seed c k).polygon key = some F)
    (hy : (polygonsBefore J seed c k).place y = some (key,a))
    (hU : Untouched J (polygonsBefore J seed c k) y M) (hM : M < F.1) (ccw : Bool) :
    M ≤ (polygonsBefore J seed c k).margin J y ccw := by
  have h := arc J seed c hyJ hF hy hU
  have hJM : M ≤ J.1 := by
    by_contra hn
    have h1 := (h J.1 (by omega)).1
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hyJ, hy] at h1
    have h2 : a = (a + J.1) % F.1 := (Prod.mk.inj (Option.some.inj h1)).2
    have ha : a < F.1 := by rw [h2]; exact Nat.mod_lt _ (by omega)
    rw [mod_if (show a + J.1 < 2*F.1 by omega)] at h2
    split_ifs at h2 <;> omega
  simp only [PolygonState.margin, hy, hF]
  refine Nat.le_findGreatest (le_min hJM hM.le) fun s hs => ?_
  cases ccw
  · simpa using (h s hs).2
  · simpa using (h s hs).1

end CriticalFK.P580
