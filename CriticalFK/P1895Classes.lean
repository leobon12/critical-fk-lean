import CriticalFK.P1895Merge

/-! P1895: finitely many signed fields on a smaller window, for a sequence of copies with the same field and the same directions in a connected window. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open S10 P1166
open IGBlueprint.Lib.N2_3 (oSet kSet oWin isOpen_oSet oSet_subset_kSet isCompact_kSet)
open IGBlueprint.Lib.N21_2Fin (CodeIx)

variable {ε : Finset ℕ → Option CodeIx → ℕ → ℝ} {U : Window}

theorem classes_finite {A B : Type} [Finite B] {R : A → A → Prop} {ω : ℕ → A} (c : ℕ → B) (h : ∀ s t, c s = c t → R (ω s) (ω t)) : P1759.Classes R ω := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  exact ⟨n, e ∘ c, fun s t hst => h s t (e.injective hst)⟩

/-- Fields whose difference is a constant in 2πℤ on a window agree on smaller windows. -/
theorem field_of_shift {J K : AuxiliaryField} {E O : Window} (hO : O ≤ E) {j : ℤ}
    (h : ∀ φ : Test E, restrictField E J.rep φ - restrictField E K.rep φ = (4 * j : ℤ) * (Real.pi / 2) * mass φ) : localField O J = localField O K := by
  refine Lib.N21_2.reduce_eq_iff_window.2 ⟨-j, DFunLike.ext _ _ fun φ => ?_⟩
  have e : (asTest ⊤ (asTest E φ) : PlaneTest) = asTest ⊤ φ := DFunLike.coe_injective (by
    rw [Lib.N2_3.coe_asTest (asTest E φ) (subset_univ _), Lib.N2_3.coe_asTest φ (U := ⊤) (subset_univ _), Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hO)])
  have h1 := h (asTest E φ)
  rw [Lib.N4_7.restrictField_apply le_top, Lib.N4_7.restrictField_apply le_top, e] at h1
  have h2 : mass (asTest E φ) = mass φ := by rw [mass, mass, Lib.N2_3.coe_asTest _ (φ.tsupport_subset.trans hO)]
  rw [h2] at h1
  have h6 : K.rep (asTest ⊤ φ) = J.rep (asTest ⊤ φ) + ((-j : ℤ) : ℝ) * (4 * (Real.pi / 2)) * mass φ := by
    push_cast at h1 ⊢; linear_combination -h1
  rw [Lib.N21_2.shift_apply_window, Lib.N4_7.restrictField_apply le_top, Lib.N4_7.restrictField_apply le_top]
  exact h6

/-- **Finitely many classes.** -/
theorem classes (hε : Scales ε) (hU : IsPreconnected (U : Set ℂ)) (J J' : ℕ → AuxiliaryField)
    (h : ∀ s t, Alike ε U (J s) (J' s) (J t) (J' t)) {O : Window} (hO : P598.Inside O U) :
    P1759.Classes (fun a b : AuxiliaryField => localField O a = localField O b) J' := by
  rcases (points O).eq_empty_or_nonempty with h0 | hOne
  · refine classes_finite (B := Unit) (fun _ => ()) fun s t _ => ?_
    refine field_of_shift (E := O) le_rfl (j := 0) fun φ => ?_
    have : φ = 0 := DFunLike.ext _ _ fun z => image_eq_zero_of_notMem_tsupport fun hz => by
      have := φ.tsupport_subset hz; change z ∈ points O at this; rw [h0] at this; exact this
    simp [this, mass]
  obtain ⟨σ, hs, hOs, hsU⟩ := exists_code hU hO.1 hO.2
  have hne : (oSet σ).Nonempty := hOne.mono (subset_closure.trans hOs)
  obtain ⟨D, hD, hsD, hDU⟩ := exists_compact_between (isCompact_kSet σ) U.isOpen hsU
  have hDU : D ⊆ points U := hDU
  have hsD' := hsD.trans interior_subset
  obtain ⟨P, hPf, hP, hcov⟩ := pieces (h 0 0).fineJ.valid (U := U) (isCompact_kSet σ) hsD hDU
  have hP' : ∀ s, ∀ Q ∈ P, ∀ x ∈ Q, ∃ L ∈ crossing (walls false (J s)) U D, x ∈ L.trace := fun s Q hQ x hx => by
    obtain ⟨-, h2, L, hL, h3⟩ := hP Q hQ
    exact same_points hε (h 0 s) hDU (h2 hx) ⟨L, hL, h3 hx⟩
  have hcov' : ∀ s, ∀ L ∈ crossing (walls false (J s)) U (kSet σ), L.trace ∩ pt '' kSet σ ⊆ ⋃₀ P := fun s L hL x hx => by
    obtain ⟨M, hM, hxM⟩ := same_points hε (h s 0) hsU hx.2 ⟨L, hL, hx.1⟩
    exact hcov M hM ⟨hxM, hx.2⟩
  have : Finite P := hPf.to_subtype
  let ℓ : ℕ → P → Bool := fun s Q => decide (bit U D (J s) (J' s) Q)
  have key : ∀ s t, ℓ s = ℓ t → ∃ j : ℤ, ∀ φ : Test (oWin σ),
      restrictField (oWin σ) (J' s).rep φ - restrictField (oWin σ) (J' t).rep φ = j * (Real.pi / 2) * mass φ := fun s t hst =>
    merge hε (h s t) hs hne hsD' hD hDU (P := P) (fun Q hQ => ⟨(hP Q hQ).1, (hP Q hQ).2.1, hP' s Q hQ, hP' t Q hQ⟩) (hcov' s) fun Q hQ => by
      have h1 := congrFun hst ⟨Q, hQ⟩
      simpa only [ℓ, decide_eq_decide] using h1
  -- a representative of each class of bits
  let ρ : (P → Bool) → ℕ := fun a => if h : ∃ s, ℓ s = a then h.choose else 0
  have hρ : ∀ s, ℓ s = ℓ (ρ (ℓ s)) := fun s => by
    have h1 : ∃ t, ℓ t = ℓ s := ⟨s, rfl⟩
    simp only [ρ, dite_eq_left h1]
    exact h1.choose_spec.symm
  choose j hj using fun s => key s _ (hρ s)
  refine classes_finite (B := (P → Bool) × ZMod 4) (fun s => (ℓ s, (j s : ZMod 4))) fun s t hst => ?_
  have h1 : ℓ s = ℓ t := congrArg Prod.fst hst
  have h2 : (j t : ZMod 4) = (j s : ZMod 4) := (congrArg Prod.snd hst).symm
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).1 h2
  refine field_of_shift (E := oWin σ) (subset_closure.trans hOs) (j := m) fun φ => ?_
  have h3 := hj s φ
  have h4 := hj t φ
  rw [← h1] at h4
  have h5 : ((4 * m : ℤ) : ℝ) = j s - j t := by
    have : (4 * m : ℤ) = j s - j t := by rw [hm]; norm_num
    rw [this]; push_cast; rfl
  rw [h5]
  linear_combination h3 - h4

end CriticalFK.P1895
