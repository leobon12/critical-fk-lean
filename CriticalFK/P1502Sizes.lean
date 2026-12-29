import CriticalFK.P1502Path
import CriticalFK.P578Cases

/-! Sizes of a quiet word: all cuts, all distances to the value at the centre. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1502
open CriticalFK.I01 CriticalFK.P578

/-- The parameters in units of `P`, with their linear relations. -/
theorem scales {e : PassageCase} {d : ℕ} (he : e.Valid d) {P : ℝ} (hP : 1 ≤ P) :
    0 < (slack e : ℝ) * P ∧ (e.regime.inset : ℝ) * P = 4 * ((slack e : ℝ) * P) ∧
    10 * ((e.regime.inset : ℝ) * P) < (e.regime.v : ℝ) * P ∧
    20 * ((e.regime.v : ℝ) * P) < (e.regime.D : ℝ) * P ∧
    10 * ((e.regime.D : ℝ) * P) < (e.regime.exterior : ℝ) * P ∧
    2 * ((e.regime.D : ℝ) * P) < (e.regime.separation : ℝ) * P ∧
    0 < (e.bound : ℝ) * P ∧
    (jump e : ℝ) * P = 20 * ((e.bound : ℝ) * P + (e.regime.exterior : ℝ) * P +
      (e.regime.separation : ℝ) * P + (e.regime.D : ℝ) * P + (e.regime.inset : ℝ) * P + P) := by
  have hP0 : 0 < P := by linarith
  have hs := slack_pos he
  obtain ⟨⟨-,-,-,-,hv,hD,hE,hS,hi,hiv⟩,hb,-⟩ := he
  have hD' : 20 * (e.regime.v : ℝ) < e.regime.D := by exact_mod_cast hD
  have hE' : 10 * (e.regime.D : ℝ) < e.regime.exterior := by exact_mod_cast hE
  have hS' : 2 * (e.regime.D : ℝ) < e.regime.separation := by exact_mod_cast hS
  have hiv' : 10 * (e.regime.inset : ℝ) < e.regime.v := by exact_mod_cast hiv
  have hb' : (0 : ℝ) < e.bound := by exact_mod_cast hb
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, by positivity, ?_⟩
  · simp [slack]; ring
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · simp [jump]; ring

/-- Positions of the cuts. -/
theorem places {e : PassageCase} {d : ℕ} (he : e.Valid d) {r : ℝ} (hr : 1 ≤ r) :
    innerCut e r ≤ outerCut e r false ∧ innerCut e r ≤ outerCut e r true ∧
    outerCut e r false ≤ centre e r ∧
    (e.regime.outerBefore : ℝ) * r < centre e r ∧
    (e.regime.outerAfter : ℝ) * r < outerCut e r true + tailLength r := by
  have h1 : e.regime.eta < e.regime.outerBefore := he.1.2.1.trans_le (min_le_left _ _)
  have h2 : e.regime.eta < e.regime.outerAfter := he.1.2.1.trans_le (min_le_right _ _)
  have h1' : (e.regime.eta : ℝ) < e.regime.outerBefore := by exact_mod_cast h1
  have h2' : (e.regime.eta : ℝ) < e.regime.outerAfter := by exact_mod_cast h2
  have e1 : ((design e).time : ℝ) = e.regime.outerBefore + 1 := by simp [design]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold innerCut outerCut; apply Nat.floor_le_floor
    simp only [Bool.false_eq_true, ite_false]; nlinarith
  · unfold innerCut outerCut; apply Nat.floor_le_floor
    simp only [ite_true]; nlinarith
  · unfold outerCut centre; apply Nat.floor_le_floor; rw [e1]
    simp only [Bool.false_eq_true, ite_false]; nlinarith
  · have := Nat.lt_floor_add_one (((design e).time : ℝ) * r)
    unfold centre; rw [e1] at this ⊢; nlinarith
  · have a := Nat.lt_floor_add_one ((e.regime.outerAfter : ℝ) * r)
    have b := Nat.le_ceil r
    have c : (outerCut e r true : ℝ) = ⌊(e.regime.outerAfter : ℝ) * r⌋₊ := by simp [outerCut]
    rw [c]; unfold tailLength; linarith

section Bounds
variable {e : PassageCase} {d : ℕ} {r P : ℝ} {R : PassageRecord} {n c i c' z : ℕ}
  {X : ℕ → Fin 2 → ℤ}

theorem centre_small (hR : RegularRecord e r P R) (hc : c = cutLength e r false)
    (C : Cuts e P R n c i c' z X) (a : Fin 2) :
    |(X (n + c + i) a : ℝ)| ≤ (slack e : ℝ) * P + (e.bound : ℝ) * P := by
  have h1 := abs_le.1 (C.lead n le_rfl a)
  have h2 := C.before c le_rfl a
  have h3 := abs_lt.1 (hR.2.2.2.2.2.2.2.1 ⟨a,false⟩ c hc.le)
  rw [Nat.sub_self, add_zero] at h2
  have h2' : (X n a : ℝ) - X (n + c + i) a = cutValue R ⟨a,false⟩ c := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

theorem central_small (hR : RegularRecord e r P R) (C : Cuts e P R n c i c' z X)
    {k : ℕ} (h1 : n + c ≤ k) (h2 : k ≤ n + c + i + i) (a : Fin 2) :
    |(X k a - X (n + c + i) a : ℝ)| ≤ (e.regime.v : ℝ) * P / 20 + (e.regime.v : ℝ) * P / 1000 := by
  have ho := abs_lt.1 (hR.2.2.2.2.2.2.1 0 a)
  rcases le_total k (n + c + i) with h | h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h1
    have := abs_le.1 (C.gapm j (by omega) a)
    rw [abs_le]; constructor <;> linarith [ho.1, ho.2, this.1, this.2]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    have := abs_le.1 (C.gapp j (by omega) a)
    rw [abs_le]; constructor <;> linarith [ho.1, ho.2, this.1, this.2]

/-- Every value is close to the value at the centre. -/
theorem all_close (he : e.Valid d) (hP : 1 ≤ P) (hR : RegularRecord e r P R)
    (hc : c = cutLength e r false) (hc' : c' = cutLength e r true)
    (C : Cuts e P R n c i c' z X) {s : ℕ} (hs : s ≤ n + c + i + i + c' + z) (a : Fin 2) :
    |(X s a - X (n + c + i) a : ℝ)| ≤
      (e.bound : ℝ) * P + 2 * ((slack e : ℝ) * P) + (e.regime.v : ℝ) * P := by
  obtain ⟨s1,s2,s3,-,-,-,s7,-⟩ := scales he hP
  have hbox := hR.2.2.2.2.2.2.2.1
  rcases le_total s n with h | h
  · have h1 := abs_le.1 (C.lead s h a)
    have h1' := abs_le.1 (C.lead n le_rfl a)
    have h2 := C.before c le_rfl a
    have h3 := abs_lt.1 (hbox ⟨a,false⟩ c hc.le)
    rw [Nat.sub_self, add_zero] at h2
    have h2' : (X n a : ℝ) - X (n + c + i) a = cutValue R ⟨a,false⟩ c := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h1'.1, h1'.2, h3.1, h3.2]
  rcases le_total s (n + c) with h' | h'
  · have h2 := C.before (n + c - s) (by omega) a
    rw [show n + (c - (n + c - s)) = s by omega] at h2
    have h3 := abs_lt.1 (hbox ⟨a,false⟩ (n + c - s) (show n + c - s ≤ cutLength e r false by omega))
    have h2' : (X s a : ℝ) - X (n + c + i) a = cutValue R ⟨a,false⟩ (n + c - s) := by
      exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
  rcases le_total s (n + c + i + i) with h'' | h''
  · have := abs_le.1 (central_small hR C h' h'' a)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have key : ∀ k ≤ c', |(X (n + c + i + i + k) a - X (n + c + i) a : ℝ)| < (e.bound : ℝ) * P := by
    intro k hk
    have h2 := C.after k hk a
    have h3 := hbox ⟨a,true⟩ k (hk.trans hc'.le)
    have h2' : (X (n + c + i + i + k) a : ℝ) - X (n + c + i) a = cutValue R ⟨a,true⟩ k := by
      exact_mod_cast h2
    rw [h2']; exact h3
  rcases le_total s (n + c + i + i + c') with h3 | h3
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h''
    have := abs_lt.1 (key j (by omega))
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h3
    have h1 := abs_lt.1 (key c' le_rfl)
    have h2 := abs_le.1 (C.tail j (by omega) a)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- All values are small against the perimeter. -/
theorem all_small (he : e.Valid d) (hP : 1 ≤ P) (hR : RegularRecord e r P R)
    (hc : c = cutLength e r false) (hc' : c' = cutLength e r true)
    (C : Cuts e P R n c i c' z X) {s : ℕ} (hs : s ≤ n + c + i + i + c' + z) (a : Fin 2) :
    |(X s a : ℝ)| ≤ (jump e : ℝ) * P / 8 := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
  have h1 := abs_le.1 (centre_small hR hc C a)
  have h2 := abs_le.1 (all_close he hP hR hc hc' C hs a)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Before the past outer cut the protected coordinate is high above the label. -/
theorem lead_high (he : e.Valid d) (hP : 1 ≤ P) (hR : RegularRecord e r P R)
    (hc : c = cutLength e r false) (hk : e.kind ≠ .none) (hf : e.half.forward = false)
    (C : Cuts e P R n c i c' z X) {s : ℕ} (hs : s ≤ n) :
    (e.regime.exterior : ℝ) * P + 3 / 2 * ((e.regime.inset : ℝ) * P) <
      X s e.half.coordinate - X (n + c + i) e.half.coordinate := by
  obtain ⟨s1,s2,-⟩ := scales he hP
  have h0 := hR.2.2.2.2.2.2.2.2.2.1 hk
  have hh : e.half = ⟨e.half.coordinate,false⟩ := by rw [← hf]
  have h2 := C.before c le_rfl e.half.coordinate
  rw [Nat.sub_self, add_zero, ← hh] at h2
  rw [hf, ← hc] at h0
  have h2' : (X n e.half.coordinate : ℝ) - X (n + c + i) e.half.coordinate =
    cutValue R e.half c := by exact_mod_cast h2
  have h1 := abs_le.1 (C.lead s hs e.half.coordinate)
  have h1' := abs_le.1 (C.lead n le_rfl e.half.coordinate)
  linarith [h1.1, h1.2, h1'.1, h1'.2]

end Bounds
end CriticalFK.P1502
