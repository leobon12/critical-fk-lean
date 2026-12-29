import CriticalFK.P957Slots
import CriticalFK.P958Main

/-! P1662: a deterministic target list with a prescribed eligible sublist, which still visits every slot. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1662
open I01 S48 P842 P957

/-- A list which visits every slot of every modulus infinitely often. -/
def DenseList (r : ℕ → ℝ) : Prop := ∀ p (i : Fin p), {j | cyclicSlot p (r j) = some i}.Infinite

/-- Every rational number of [0,1), infinitely often. -/
def rats (n : ℕ) : ℝ := ((Int.fract (Denumerable.ofNat ℚ n.unpair.1) : ℚ) : ℝ)

theorem rats_mem (n : ℕ) : 0 ≤ rats n ∧ rats n < 1 := by
  unfold rats
  exact ⟨by exact_mod_cast Int.fract_nonneg _, by exact_mod_cast Int.fract_lt_one _⟩

theorem rats_often {q : ℚ} (h0 : 0 ≤ q) (h1 : q < 1) : {n | rats n = q}.Infinite := by
  have hi : Function.Injective fun m => Nat.pair ((@Encodable.encode ℚ Denumerable.toEncodable q)) m := fun a b h =>
    (Nat.pair_eq_pair.1 h).2
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨m,rfl⟩
  change ((Int.fract (Denumerable.ofNat ℚ (Nat.unpair (Nat.pair ((@Encodable.encode ℚ Denumerable.toEncodable q)) m)).1) : ℚ) : ℝ) = q
  rw [Nat.unpair_pair]
  dsimp only
  rw [Denumerable.ofNat_encode, Int.fract_eq_self.2 ⟨h0,h1⟩]

theorem slot_mid {p s : ℕ} (hs : s < p) {f : ℝ} (h0 : 0 ≤ f) (h1 : f < 1) :
    slot p (((s : ℝ) + f) / p) = s := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h := slot_label hs (f / p)
  rwa [div_mul_cancel₀ _ hp, Int.fract_eq_self.2 ⟨h0,h1⟩] at h

theorem exists_list {p : ℕ} {E : Set ℕ} (hE : ∀ i ∈ E, i < p) {e : ℕ → ℕ} (he : ∀ m, e m ∈ E)
    (hinf : ∀ i ∈ E, {m | e m = i}.Infinite) :
    ∃ r : ℕ → ℝ, DenseList r ∧ {j | slot p (r j) ∈ E}.Infinite ∧
      ∀ m, slot p (r (Nat.nth (fun j => slot p (r j) ∈ E) m)) = e m := by
  have hp : 0 < p := (Nat.zero_le _).trans_lt (hE _ (he 0))
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  let P : ℕ → Prop := fun j => slot p (rats j) ∈ E
  let v : ℕ → ℕ := Nat.count P
  let cnt : ℕ → ℕ := fun m => Nat.count (fun n => e n = e m) m
  let r : ℕ → ℝ := fun j => if P j then ((e (v j) : ℝ) + rats (cnt (v j))) / p else rats j
  have hin (j : ℕ) (h : P j) : slot p (r j) = e (v j) := by
    simp only [r, ite_eq_left h]
    exact slot_mid (hE _ (he _)) (rats_mem _).1 (rats_mem _).2
  have hiff : (fun j => slot p (r j) ∈ E) = P := by
    funext j
    apply propext
    by_cases h : P j
    · rw [hin j h]; exact iff_of_true (he _) h
    · simp only [r, ite_eq_right h]; exact Iff.rfl
  have hPinf : (Set.ofPred P).Infinite := by
    have hq := hE _ (he 0)
    have h1 : ((e 0 : ℚ) / p) < 1 := by
      rw [div_lt_one (by exact_mod_cast hp)]; exact_mod_cast hq
    refine (rats_often (q := (e 0 : ℚ) / p) (by positivity) h1).mono ?_
    intro n hn
    have hn : rats n = (((e 0 : ℚ) / p : ℚ) : ℝ) := hn
    change slot p (rats n) ∈ E
    have h2 : rats n = ((e 0 : ℝ) + 0) / p := by rw [hn]; push_cast; ring
    rw [h2, slot_mid hq le_rfl one_pos]
    exact he 0
  refine ⟨r, ?_, ?_, ?_⟩
  · intro p' i'
    have hp1 : (0 : ℚ) < p' := by exact_mod_cast i'.pos
    let q : ℚ := (i' : ℕ) / p'
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by
      rw [div_lt_one hp1]; exact_mod_cast i'.isLt
    have hcell : cyclicSlot p' ((q : ℚ) : ℝ) = some i' := by
      apply P958.slot_of_cell
      have hp2 : (0 : ℝ) < p' := by exact_mod_cast hp1
      refine ⟨le_of_eq (by simp [q]), ?_⟩
      have : ((q : ℚ) : ℝ) = ((i' : ℕ) : ℝ) / p' := by simp [q]
      rw [this]
      exact div_lt_div_of_pos_right (by linarith) hp2
    suffices {j | r j = q}.Infinite from this.mono fun j (hj : r j = q) => by
      change cyclicSlot p' (r j) = some i'
      rw [hj]; exact hcell
    by_cases hqE : slot p (q : ℝ) ∈ E
    · set i := slot p (q : ℝ) with hi
      have hp3 : (0 : ℚ) < p := by exact_mod_cast hp
      let f : ℚ := Int.fract (q * p)
      have hif : ((i : ℝ) + ((f : ℚ) : ℝ)) / p = q := by
        have h1 : ⌊(q : ℝ) * p⌋₊ < p := by
          rw [Nat.floor_lt (by positivity)]
          have : ((q : ℚ) : ℝ) < 1 := by exact_mod_cast hq1
          nlinarith
        have h2 : i = ⌊(q : ℝ) * p⌋₊ := by rw [hi, slot_eq hp, Nat.mod_eq_of_lt h1]
        have h3 : ((f : ℚ) : ℝ) = Int.fract ((q : ℝ) * p) := by
          simp only [f]; push_cast; rfl
        have h4 : ((⌊(q : ℝ) * p⌋₊ : ℕ) : ℝ) = (⌊(q : ℝ) * p⌋ : ℝ) := by
          have : (⌊(q : ℝ) * p⌋₊ : ℤ) = ⌊(q : ℝ) * p⌋ := Int.natCast_floor_eq_floor (by positivity)
          exact_mod_cast this
        rw [h2, h3, h4, Int.floor_add_fract, mul_div_assoc, div_self hp'.ne', mul_one]
      have hf := rats_often (q := f) (Int.fract_nonneg _) (Int.fract_lt_one _)
      let J : ℕ → ℕ := fun c => Nat.nth P (Nat.nth (fun n => e n = i) c)
      have hei : (Set.ofPred fun n => e n = i).Infinite := hinf i hqE
      have hJ : Function.Injective J :=
        (Nat.nth_injective hPinf).comp (Nat.nth_injective hei)
      refine (hf.image hJ.injOn).mono ?_
      rintro _ ⟨c,hc,rfl⟩
      have hc : rats c = f := hc
      have h1 : v (J c) = Nat.nth (fun n => e n = i) c := Nat.count_nth_of_infinite hPinf _
      have h2 : e (v (J c)) = i := by rw [h1]; exact Nat.nth_mem_of_infinite hei c
      have h3 : cnt (v (J c)) = c := by
        simp only [cnt, h2]
        rw [h1]; exact Nat.count_nth_of_infinite hei c
      change r (J c) = q
      have h4 : P (J c) := Nat.nth_mem_of_infinite hPinf _
      simp only [r, ite_eq_left h4, h2, h3, hc]
      exact hif
    · refine (rats_often hq0 hq1).mono fun j (hj : rats j = q) => ?_
      have : ¬ P j := by simp only [P, hj]; exact hqE
      change r j = q
      simp only [r, ite_eq_right this, hj]
  · rw [hiff]; exact hPinf
  · intro m
    rw [hiff, hin _ (Nat.nth_mem_of_infinite hPinf m)]
    exact congrArg e (Nat.count_nth_of_infinite hPinf m)

end CriticalFK.P1662
