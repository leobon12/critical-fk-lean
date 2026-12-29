import CriticalFK.P580Slots
import CriticalFK.P580Arc

/-! P580: the target of a helper which starts next to it, in the polygon of the helper (pp. 183--186). -/
noncomputable section
open scoped Classical BigOperators
namespace CriticalFK.P580
open I01 F14 S19 P587 S20

theorem int_slot {F n : ℕ} {v : ℤ} (hn : n < F) (h0 : 0 ≤ v) (hv : v < F)
    (h : (n : ZMod F) = (v : ZMod F)) : (n:ℤ) = v := by
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [Int.cast_natCast] at h
  have := slot_eq hn h
  rw [Nat.mod_eq_of_lt (by simpa using hv)] at this
  simpa using this

theorem rot_cast {F a b : ℕ} (hb : b < F) : (((a+F-b)%F : ℕ) : ZMod F) = a - b := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

theorem sep_le {J y s x : ℕ} (hy : y < J) (hx : x = (y+s)%J ∨ x = (y+s*(J-1))%J) :
    cyclicSeparation J y x ≤ s := by
  have hxJ : x < J := by rcases hx with h | h <;> rw [h] <;> exact Nat.mod_lt _ (by omega)
  unfold cyclicSeparation
  have hy' : (y:ℝ) + 1 ≤ J := by exact_mod_cast hy
  have hx' : (x:ℝ) + 1 ≤ J := by exact_mod_cast hxJ
  have h0 : (0:ℝ) ≤ y := Nat.cast_nonneg _
  have h1 : (0:ℝ) ≤ x := Nat.cast_nonneg _
  by_cases hs : J ≤ s
  · have : (J:ℝ) ≤ s := by exact_mod_cast hs
    exact (min_le_left _ _).trans ((abs_le.2 ⟨by linarith,by linarith⟩).trans this)
  have key : x = y+s ∨ x + J = y + s ∨ x + s = y ∨ x + s = y + J := by
    rcases hx with h | h
    · rw [mod_if (by omega)] at h
      split_ifs at h <;> omega
    · by_cases hsy : s ≤ y
      · have : x = (y-s)%J := slot_eq hxJ (by rw [h, ZMod.natCast_mod, cast_pred (by omega), Nat.cast_sub hsy])
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      · have : x = (y+J-s)%J := slot_eq hxJ (by
          rw [h, ZMod.natCast_mod, cast_pred (by omega), Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
            add_zero])
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  rcases key with h | h | h | h
  · refine (min_le_left _ _).trans (le_of_eq ?_)
    rw [h]; push_cast; rw [show (y:ℝ)-(y+s) = -s by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  · refine (min_le_right _ _).trans ?_
    have h' : (x:ℝ) + J = y + s := by exact_mod_cast h
    linarith [le_abs_self ((y:ℝ)-x)]
  · refine (min_le_left _ _).trans (le_of_eq ?_)
    have h' : (x:ℝ) + s = y := by exact_mod_cast h
    rw [← h', add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
  · refine (min_le_right _ _).trans ?_
    have h' : (x:ℝ) + s = y + J := by exact_mod_cast h
    linarith [neg_abs_le ((y:ℝ)-x)]

theorem sep_exact {J y x : ℕ} (hy : y < J) (hx : x < J) : ∃ s : ℕ, (s:ℝ) = cyclicSeparation J y x ∧
    ∃ σ : ℤ, |σ| = s ∧ (x = (y+s)%J ∧ σ = s ∨ x = (y+s*(J-1))%J ∧ σ = -(s:ℤ)) := by
  have hy' : (y:ℝ) ≤ J := by exact_mod_cast hy.le
  have hx' : (x:ℝ) ≤ J := by exact_mod_cast hx.le
  have key : ∀ s : ℕ, (s:ℝ) = cyclicSeparation J y x → ((x : ZMod J) = y + s ∨ (x : ZMod J) = y - s) →
      ∃ s : ℕ, (s:ℝ) = cyclicSeparation J y x ∧
    ∃ σ : ℤ, |σ| = s ∧ (x = (y+s)%J ∧ σ = s ∨ x = (y+s*(J-1))%J ∧ σ = -(s:ℤ)) := by
    intro s h1 h2
    refine ⟨s,h1,?_⟩
    rcases h2 with h2 | h2
    · exact ⟨s, abs_of_nonneg (Int.natCast_nonneg _), Or.inl ⟨slot_eq hx (by rw [h2]; push_cast; rfl), rfl⟩⟩
    · exact ⟨-s, by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)],
        Or.inr ⟨slot_eq hx (by rw [h2, cast_pred (by omega)]), rfl⟩⟩
  unfold cyclicSeparation at key ⊢
  rcases le_total y x with h | h
  · have h' : (y:ℝ) ≤ x := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)] at key ⊢
    rcases le_total (-((y:ℝ)-x)) (J - -((y:ℝ)-x)) with h1 | h1
    · refine key (x-y) (by rw [min_eq_left h1, Nat.cast_sub h]; ring) (Or.inl (by rw [Nat.cast_sub h]; ring))
    · refine key (J-(x-y)) (by rw [min_eq_right h1, Nat.cast_sub (by omega), Nat.cast_sub h]; ring)
        (Or.inr (by rw [Nat.cast_sub (by omega), Nat.cast_sub h, ZMod.natCast_self]; ring))
  · have h' : (x:ℝ) ≤ y := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)] at key ⊢
    rcases le_total ((y:ℝ)-x) (J - ((y:ℝ)-x)) with h1 | h1
    · refine key (y-x) (by rw [min_eq_left h1, Nat.cast_sub h]) (Or.inr (by rw [Nat.cast_sub h]; ring))
    · refine key (J-(y-x)) (by rw [min_eq_right h1, Nat.cast_sub (by omega), Nat.cast_sub h])
        (Or.inl (by rw [Nat.cast_sub (by omega), Nat.cast_sub h, ZMod.natCast_self]; ring))

variable (J : S08.Filling) (seed : ℕ → Option ℕ) (c : ℕ → List Bool)

theorem alive_zero (k : ℕ) {y : ℕ} (h : ((polygonsBefore J seed c k).place y).isSome) : y < J.1 := by
  induction k with
  | zero =>
    by_contra h0
    simp [polygonsBefore, initialPolygons, h0] at h
  | succ k ih => exact ih (alive_of_succ J seed c h)

/-- Nothing near `y` is consumed before run `κ`. -/
theorem untouched_of {κ y M : ℕ} (hy : y < J.1) (h : ∀ k < κ, ∀ x < J.1,
    ((polygonsBefore J seed c k).place x).isSome → (polygonsBefore J seed c (k+1)).place x = none →
      (M:ℝ) < cyclicSeparation J.1 y x) : Untouched J (polygonsBefore J seed c κ) y M := by
  have key : ∀ x < J.1, cyclicSeparation J.1 y x ≤ M → ∀ k ≤ κ,
      ((polygonsBefore J seed c k).place x).isSome := by
    intro x hx hs k
    induction k with
    | zero => intro _; simp [polygonsBefore, initialPolygons, hx]
    | succ k ih =>
      intro hk
      by_contra h0
      rw [Option.not_isSome_iff_eq_none] at h0
      exact absurd (h k hk x hx (ih (by omega)) h0) (not_lt.2 hs)
  intro s hs
  have hs' : (s:ℝ) ≤ M := by exact_mod_cast hs
  exact ⟨key _ (Nat.mod_lt _ (by omega)) ((sep_le hy (Or.inl rfl)).trans hs') _ le_rfl,
    key _ (Nat.mod_lt _ (by omega)) ((sep_le hy (Or.inr rfl)).trans hs') _ le_rfl⟩

/-- The slots around the target, measured from the first slot of a run which starts near it. -/
theorem near_target {κ y a M x₀ slot : ℕ} {key : List ℕ} {F : S08.Filling} (hy : y < J.1)
    (hF : (polygonsBefore J seed c κ).polygon key = some F)
    (hpl : (polygonsBefore J seed c κ).place y = some (key,a))
    (hU : Untouched J (polygonsBefore J seed c κ) y M) (hMF : 2*M < F.1)
    (hx₀ : (polygonsBefore J seed c κ).place x₀ = some (key,slot)) {ε : ℝ}
    (hs : cyclicSeparation J.1 y x₀ ≤ ε) (hε : ε ≤ M) : ∃ σ : ℤ, |(σ:ℝ)| ≤ ε ∧
      (∀ s ≤ M, |σ| ≤ s → (∃ b, (polygonsBefore J seed c κ).place ((y+s)%J.1) = some (key,b) ∧
          (((b+F.1-slot)%F.1 : ℕ) : ℤ) = s - σ) ∧
        ∃ b, (polygonsBefore J seed c κ).place ((y+s*(J.1-1))%J.1) = some (key,b) ∧
          (((slot+F.1-b)%F.1 : ℕ) : ℤ) = s + σ) ∧
      |(((if (a+F.1-slot)%F.1 ≤ (slot+F.1-a)%F.1 then ((a+F.1-slot)%F.1 : ℕ) else
        -(((slot+F.1-a)%F.1 : ℕ) : ℤ) : ℤ)) : ℝ)| ≤ ε := by
  have hG := good_before J seed c κ
  have hb : ∀ {y b}, (polygonsBefore J seed c κ).place y = some (key,b) → b < F.1 := by
    intro y b h
    obtain ⟨F',h1,h2⟩ := hG.bound _ _ h
    dsimp only at h1 h2
    rw [hF] at h1
    rw [Option.some.inj h1]; exact h2
  have ha := hb hpl
  have hslot := hb hx₀
  have hF0 : 0 < F.1 := by omega
  obtain ⟨s₀,h1,σ,h2,h3⟩ := sep_exact hy (alive_zero J seed c κ (y := x₀) (by rw [hx₀]; rfl))
  have hA := arc J seed c hy hF hpl hU
  have hs₀ : s₀ ≤ M := by exact_mod_cast (h1.le.trans (hs.trans hε))
  have h2' : |(σ:ℝ)| = s₀ := by rw [← Int.cast_abs, h2]; rfl
  have hslot' : (slot : ZMod F.1) = a + (σ : ZMod F.1) := by
    rcases h3 with ⟨h3,h4⟩ | ⟨h3,h4⟩
    · have := (hA s₀ hs₀).1
      rw [← h3, hx₀] at this
      have h5 : slot = (a+s₀)%F.1 := by simpa using this
      rw [h5, ZMod.natCast_mod, h4]; push_cast; rfl
    · have := (hA s₀ hs₀).2
      rw [← h3, hx₀] at this
      have h5 : slot = (a+s₀*(F.1-1))%F.1 := by simpa using this
      rw [h5, ZMod.natCast_mod, cast_pred hF0, h4]; push_cast; ring
  obtain ⟨g1,g2⟩ := abs_le.1 (h2.le.trans (Int.ofNat_le.2 hs₀))
  refine ⟨σ, by rw [h2', h1]; exact hs, fun s hsM hσ => ?_, ?_⟩
  · obtain ⟨g3,g4⟩ := abs_le.1 hσ
    obtain ⟨h4,h5⟩ := hA s hsM
    refine ⟨⟨_,h4,int_slot (Nat.mod_lt _ hF0) (by omega) (by omega) ?_⟩,
      ⟨_,h5,int_slot (Nat.mod_lt _ hF0) (by omega) (by omega) ?_⟩⟩
    · rw [rot_cast hslot, ZMod.natCast_mod, hslot']; push_cast; ring
    · rw [rot_cast (Nat.mod_lt _ hF0), ZMod.natCast_mod, cast_pred hF0, hslot']; push_cast; ring
  · refine le_trans ?_ ((h2'.trans h1).le.trans hs)
    have hl : (((a+F.1-slot)%F.1 : ℕ) : ZMod F.1) = ((-σ : ℤ) : ZMod F.1) := by
      rw [rot_cast hslot, hslot']; push_cast; ring
    have hr : (((slot+F.1-a)%F.1 : ℕ) : ZMod F.1) = ((σ : ℤ) : ZMod F.1) := by
      rw [rot_cast ha, hslot']; ring
    obtain ⟨l,hld⟩ : ∃ l, l = (a+F.1-slot)%F.1 := ⟨_,rfl⟩
    obtain ⟨r,hrd⟩ : ∃ r, r = (slot+F.1-a)%F.1 := ⟨_,rfl⟩
    have hl0 : l < F.1 := hld ▸ Nat.mod_lt _ hF0
    have hr0 : r < F.1 := hrd ▸ Nat.mod_lt _ hF0
    rw [← hld] at hl ⊢
    rw [← hrd] at hr ⊢
    have key : |(if l ≤ r then (l:ℤ) else -(r:ℤ))| ≤ |σ| := by
      rcases le_total 0 σ with h | h
      · have := int_slot hr0 h (by omega) hr
        rw [abs_of_nonneg h]
        split_ifs <;> [rw [abs_of_nonneg (by omega)]; rw [abs_neg, abs_of_nonneg (by omega)]] <;> omega
      · have := int_slot hl0 (by omega) (by omega) hl
        rw [abs_of_nonpos h]
        split_ifs <;> [rw [abs_of_nonneg (by omega)]; rw [abs_neg, abs_of_nonneg (by omega)]] <;> omega
    exact_mod_cast key

end CriticalFK.P580
