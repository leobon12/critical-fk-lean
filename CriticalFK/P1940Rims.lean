import CriticalFK.P1940Draw

/-! P1940, part 7, on one sample: a target which is still on the rim was not used at an address before, so its mark may be changed and the gift at the address
stays the same (`gift_put`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1940
open P1854 P650
open S48 (Rim)

abbrev G (ζ : P1854.Seed) (a : List ℕ) : Gift := gift ζ.1 ζ.2 a

/-- The address b is good: path, target, and a target is left. -/
structure Good (ζ : P1854.Seed) (b : List ℕ) : Prop where
  fine : Fine (path (sam b ζ))
  start : S07.sidePath (path (sam b ζ)) .left 0 = (G ζ b).place ζ.2.1 ((G ζ b).first ζ.2.1)
  left : ∃ j, (G ζ b).Left ζ.2.1 j

/-- All strict ancestors are good. -/
def Walk (ζ : P1854.Seed) (a : List ℕ) : Prop := ∀ b i r, a = b ++ i :: r → Good ζ b

theorem walk_snoc {ζ : P1854.Seed} {a : List ℕ} {i : ℕ} (h : Walk ζ (a ++ [i])) : Walk ζ a ∧ Good ζ a :=
  ⟨fun b j r e => h b j (r ++ [i]) (by rw [e]; simp), h a i [] rfl⟩

theorem g_snoc (ζ : P1854.Seed) (a : List ℕ) (i : ℕ) : G ζ (a ++ [i]) = (G ζ a).child (sam a ζ) i (a ++ [i]) := gift_snoc _ _ _ _

theorem first_left {ζ : P1854.Seed} {b : List ℕ} (h : ∃ j, (G ζ b).Left ζ.2.1 j) : (G ζ b).Left ζ.2.1 ((G ζ b).first ζ.2.1) := by
  obtain ⟨j, hj, h1, -⟩ := P652.first_spec (R := (G ζ b).rim) (m := fun j => ζ.2.1 (G ζ b).rim.birth (j+1)) h
  exact h1

theorem first_le {ζ : P1854.Seed} {b : List ℕ} {l : ℕ} (h : (G ζ b).Left ζ.2.1 l) : (G ζ b).first ζ.2.1 ≤ l := by
  have h' : ∃ j, (fun j => ζ.2.1 (G ζ b).rim.birth (j+1)) j ∈ Ioo (G ζ b).rim.lo (G ζ b).rim.hi := ⟨l, h⟩
  unfold Gift.first P652.firstIndex
  rw [dite_eq_left h']
  exact Nat.find_min' h' h

/-- The rim of a child. -/
theorem rim_step {ζ : P1854.Seed} {a : List ℕ} (i : ℕ) (hr : 0 < (G ζ a).rim.rate) (h : Good ζ a) : (G ζ (a ++ [i])).rim = Rim.whole (a ++ [i]) ∨
    ((G ζ (a ++ [i])).rim.birth = (G ζ a).rim.birth ∧ 0 < (G ζ (a ++ [i])).rim.rate ∧
      Ioo (G ζ (a ++ [i])).rim.lo (G ζ (a ++ [i])).rim.hi ⊆ Ioo (G ζ a).rim.lo (G ζ a).rim.hi ∧
      ζ.2.1 (G ζ a).rim.birth ((G ζ a).first ζ.2.1 + 1) ∉ Ioo (G ζ (a ++ [i])).rim.lo (G ζ (a ++ [i])).rim.hi ∧
      ∀ u ∈ Ioo (G ζ (a ++ [i])).rim.lo (G ζ (a ++ [i])).rim.hi, (G ζ (a ++ [i])).rim.own u ∈ Ioo (0 : ℝ) 1) := by
  have e : (G ζ (a ++ [i])).rim = (G ζ a).rim.child (path (sam a ζ)) i (a ++ [i]) := congrArg Gift.rim (g_snoc ζ a i)
  rw [e]
  rcases P660.child_step hr h.fine.good (h.fine.ranks i) (b := a ++ [i]) h.start with k | ⟨j, -, k1, -, -, k2, k3, k4, k5⟩
  · exact .inl k
  · exact .inr ⟨k1, k2, k3, k4, k5⟩

theorem rate_pos {ζ : P1854.Seed} (a : List ℕ) (h : Walk ζ a) : 0 < (G ζ a).rim.rate ∧
    ∀ u ∈ Ioo (G ζ a).rim.lo (G ζ a).rim.hi, (G ζ a).rim.own u ∈ Ioo (0 : ℝ) 1 := by
  have w : ∀ b : List ℕ, 0 < (Rim.whole b).rate ∧ ∀ u ∈ Ioo (Rim.whole b).lo (Rim.whole b).hi, (Rim.whole b).own u ∈ Ioo (0 : ℝ) 1 := fun b =>
    ⟨one_pos, fun u hu => by rw [P660.whole_own]; exact hu⟩
  induction a using List.reverseRecOn with
  | nil => exact w []
  | append_singleton a i ih =>
    obtain ⟨h1, h2⟩ := walk_snoc h
    rcases rim_step i (ih h1).1 h2 with k | ⟨-, k2, -, -, k5⟩
    · rw [k]; exact w _
    · exact ⟨k2, k5⟩

theorem window (ζ : P1854.Seed) (a : List ℕ) : P652.Window (G ζ a).rim := by
  induction a using List.reverseRecOn with
  | nil => exact P652.window_whole []
  | append_singleton a i ih =>
    rw [show (G ζ (a ++ [i])).rim = (G ζ a).rim.child (path (sam a ζ)) i (a ++ [i]) from congrArg Gift.rim (g_snoc ζ a i)]
    exact P652.window_child ih _ _ _

/-- The target l comes after all targets which were used before on this rim. -/
def Later (ζ : P1854.Seed) (a : List ℕ) (l : ℕ) : Prop := ∀ b i r, a = b ++ i :: r → (G ζ b).rim.birth = (G ζ a).rim.birth →
  (∃ j, (G ζ b).Left ζ.2.1 j) ∧ (G ζ b).first ζ.2.1 < l

theorem later_of {ζ : P1854.Seed} (a : List ℕ) (h : Walk ζ a) {l : ℕ} (hl : (G ζ a).Left ζ.2.1 l) : Later ζ a l := by
  induction a using List.reverseRecOn with
  | nil => intro b i r e; simp at e
  | append_singleton a i ih =>
    obtain ⟨h1, h2⟩ := walk_snoc h
    intro b j r e hb
    refine ⟨(h b j r e).left, ?_⟩
    rcases rim_step i (rate_pos a h1).1 h2 with k | ⟨k1, -, k3, k4, -⟩
    · exfalso
      have e1 : (G ζ b).rim.birth.length ≤ b.length := birth_len ζ.1 ζ.2 b
      rw [hb, k] at e1
      have e2 := congrArg List.length e
      change (a ++ [i]).length ≤ b.length at e1
      rw [e2, List.length_append, List.length_cons] at e1
      omega
    · have hl' : ζ.2.1 (G ζ a).rim.birth (l+1) ∈ Ioo (G ζ (a ++ [i])).rim.lo (G ζ (a ++ [i])).rim.hi := by rw [← k1]; exact hl
      have hla : (G ζ a).Left ζ.2.1 l := k3 hl'
      rcases List.eq_nil_or_concat r with rfl | ⟨r', x, rfl⟩
      · obtain ⟨e1, -⟩ := List.append_inj' e rfl
        subst e1
        refine lt_of_le_of_ne (first_le hla) fun e2 => k4 ?_
        rw [e2]; exact hl'
      · have e' : a ++ [i] = (b ++ j :: r') ++ [x] := by rw [e]; simp
        obtain ⟨e1, -⟩ := List.append_inj' e' rfl
        exact (ih h1 hla b j r' e1 (hb.trans k1)).2

/-- Another mark at one entry. -/
def putS (ζ : P1854.Seed) (e : List ℕ × ℕ) (x : ℝ) : P1854.Seed := (ζ.1,(P660.put ζ.2.1 e x,ζ.2.2))

theorem putS_back (ζ : P1854.Seed) (e : List ℕ × ℕ) (x : ℝ) : putS (putS ζ e x) e (ζ.2.1 e.1 e.2) = ζ := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show P660.put (P660.put ζ.2.1 e x) e (ζ.2.1 e.1 e.2) = ζ.2.1
  funext c k
  by_cases h : (c,k) = e
  · subst h; exact P660.put_same _ _ _
  · rw [P660.put_ne _ _ h, P660.put_ne _ _ h]

theorem firstIndex_congr {R : Rim} {f f' : ℕ → ℝ} {l : ℕ} (h : ∃ j, f j ∈ Ioo R.lo R.hi) (hl : P652.firstIndex R f < l) (e : ∀ j ≠ l, f' j = f j) :
    P652.firstIndex R f' = P652.firstIndex R f := by
  obtain ⟨k, -, -, -⟩ := P652.first_spec h
  have e1 : P652.firstIndex R f = Nat.find h := by unfold P652.firstIndex; rw [dite_eq_left h]
  rw [e1] at hl ⊢
  have h' : ∃ j, f' j ∈ Ioo R.lo R.hi := ⟨Nat.find h, by rw [e _ hl.ne]; exact Nat.find_spec h⟩
  have e2 : P652.firstIndex R f' = Nat.find h' := by unfold P652.firstIndex; rw [dite_eq_left h']
  rw [e2, Nat.find_eq_iff]
  refine ⟨by rw [e _ hl.ne]; exact Nat.find_spec h, fun j hj => ?_⟩
  rw [e _ (hj.trans hl).ne]; exact Nat.find_min h hj

/-- **The mark of a target which comes later does not change the gift.** -/
theorem gift_put (ζ : P1854.Seed) {l : ℕ} (x : ℝ) (a : List ℕ) (h : Later ζ a l) : G (putS ζ ((G ζ a).rim.birth,l+1) x) a = G ζ a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a i ih =>
    have e0 : (G ζ (a ++ [i])).rim = (G ζ a).rim.child (path (sam a ζ)) i (a ++ [i]) := congrArg Gift.rim (g_snoc ζ a i)
    by_cases hb : (G ζ (a ++ [i])).rim.birth = (G ζ a).rim.birth
    · have h1 : Later ζ a l := fun b j r e hbb => h b j (r ++ [i]) (by rw [e]; simp) (hbb.trans hb.symm)
      obtain ⟨h2, h3⟩ := h a i [] rfl hb.symm
      have k := ih h1
      rw [hb]
      set ζ' := putS ζ ((G ζ a).rim.birth,l+1) x with hζ
      have m1 : ζ'.2.1 a 0 = ζ.2.1 a 0 := P660.put_ne _ _ (by simp)
      have m2 : ∀ j ≠ l, ζ'.2.1 (G ζ a).rim.birth (j+1) = ζ.2.1 (G ζ a).rim.birth (j+1) := fun j hj => P660.put_ne _ _ (by simpa using hj)
      have f : (G ζ a).first ζ'.2.1 = (G ζ a).first ζ.2.1 := firstIndex_congr (f := fun j => ζ.2.1 (G ζ a).rim.birth (j+1)) h2 h3 m2
      have es : sam a ζ' = sam a ζ := by
        show (G ζ' a).sample ζ'.2 a = (G ζ a).sample ζ.2 a
        rw [k]
        unfold Gift.sample Gift.start Gift.place
        rw [m1, f, m2 _ h3.ne]
        rfl
      rw [g_snoc, g_snoc, k, es]
    · have hb' : (G ζ (a ++ [i])).rim.birth = a ++ [i] := by
        rw [e0] at hb ⊢
        exact (child_birth _ _ _ _).resolve_left hb
      rw [hb']
      refine gift_past ζ.1 (τ := (putS ζ (a ++ [i],l+1) x).2) (τ' := ζ.2) rfl _ fun b hb2 => ?_
      funext k
      exact P660.put_ne _ _ fun e => by rw [show b = a ++ [i] from congrArg Prod.fst e] at hb2; exact lt_irrefl _ hb2

end CriticalFK.P1940
