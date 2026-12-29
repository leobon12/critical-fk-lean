import CriticalFK.S21StatementsScales

/-! P413: the last-large-move representative and the logarithmic bins, p.199.
No hypotheses: everything is deterministic. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P413
open CriticalFK.S21

/-- The representative lies in `[a, q]` and no large move starts between it and `q`. -/
theorem representative_spec (X : ℤ → Fin 2 → ℤ) {a q : ℤ} (P : ℝ) (haq : a ≤ q) :
    a ≤ representative X a q P ∧ representative X a q P ≤ q ∧
    ∀ k, representative X a q P ≤ k → k < q → moveSize X k ≤ P := by
  unfold representative
  dsimp only
  split_ifs with h
  · have hm := Finset.max'_mem _ h
    obtain ⟨k, hk, hk'⟩ := Finset.mem_image.1 hm
    have hk2 := Finset.mem_Ico.1 (Finset.mem_filter.1 hk).1
    refine ⟨by omega, by omega, fun l hl hlq => ?_⟩
    by_contra hc
    have hmem : l + 1 ∈ ((Finset.Ico a q).filter fun k => P < moveSize X k).image
        (fun k => k + 1) :=
      Finset.mem_image.2 ⟨l, Finset.mem_filter.2
        ⟨Finset.mem_Ico.2 ⟨by omega, hlq⟩, not_le.1 hc⟩, rfl⟩
    have := Finset.le_max' _ _ hmem
    omega
  · refine ⟨le_rfl, haq, fun l hl hlq => ?_⟩
    by_contra hc
    exact h ⟨l + 1, Finset.mem_image.2 ⟨l, Finset.mem_filter.2
      ⟨Finset.mem_Ico.2 ⟨hl, hlq⟩, not_le.1 hc⟩, rfl⟩⟩

theorem erasedPosition_succ (X : ℤ → Fin 2 → ℤ) {a t : ℤ} (P : ℝ) (c : Fin 2) (h : a ≤ t) :
    erasedPosition X a (t + 1) P c = erasedPosition X a t P c +
      if moveSize X t ≤ P then X (t + 1) c - X t c else 0 := by
  unfold erasedPosition
  have : Finset.Ico a (t + 1) = insert t (Finset.Ico a t) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [this, Finset.sum_insert (by simp), add_comm]

/-- Without large moves the erased word moves exactly as the word. -/
theorem erasedPosition_sub (X : ℤ → Fin 2 → ℤ) {a r q : ℤ} (P : ℝ) (c : Fin 2)
    (har : a ≤ r) (hrq : r ≤ q) (hs : ∀ k, r ≤ k → k < q → moveSize X k ≤ P) :
    erasedPosition X a q P c - erasedPosition X a r P c = X q c - X r c := by
  induction q, hrq using Int.leInduction with
  | base => simp
  | succ t ht ih =>
    have h1 := ih fun k h h' => hs k h (by omega)
    rw [erasedPosition_succ X P c (by omega), ite_eq_left (hs t ht (by omega))]
    omega

theorem le_erasedRange (X : ℤ → Fin 2 → ℤ) {a b u v : ℤ} (P : ℝ) (c : Fin 2)
    (hu : a ≤ u ∧ u ≤ b) (hv : a ≤ v ∧ v ≤ b) :
    |((erasedPosition X a u P c - erasedPosition X a v P c : ℤ) : ℝ)| ≤
      erasedRange X a b P := by
  unfold erasedRange
  rw [← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le]
  have h1 := Finset.le_sup (f := fun uv : ℤ × ℤ => (Finset.univ : Finset (Fin 2)).sup fun c =>
      (erasedPosition X a uv.1 P c - erasedPosition X a uv.2 P c).natAbs)
    (Finset.mem_product.2 ⟨Finset.mem_Icc.2 hu, Finset.mem_Icc.2 hv⟩ :
      (u, v) ∈ (Finset.Icc a b) ×ˢ (Finset.Icc a b))
  exact (Finset.le_sup (f := fun c : Fin 2 =>
    (erasedPosition X a u P c - erasedPosition X a v P c).natAbs) (Finset.mem_univ c)).trans h1

/-- The basic displacement bound; `P` is arbitrary. -/
theorem displacement (X : ℤ → Fin 2 → ℤ) {a q b : ℤ} (P : ℝ) (haq : a ≤ q) (hqb : q ≤ b)
    (c : Fin 2) :
    |(X q c : ℝ) - X (representative X a q P) c| ≤ erasedRange X a b P := by
  obtain ⟨h1, h2, h3⟩ := representative_spec X P haq
  have h := le_erasedRange X (b := b) P c ⟨haq, hqb⟩ ⟨h1, h2.trans hqb⟩
  rw [erasedPosition_sub X P c h1 h2 h3] at h
  exact_mod_cast h

theorem RepresentativeDisplacement_of : CriticalFK.S21.RepresentativeDisplacement := by
  intro X a q b P haq hqb _
  obtain ⟨h1, h2, _⟩ := representative_spec X P haq
  refine ⟨h1, h2, displacement X P haq hqb, fun t c c' w hw => ?_⟩
  exact (abs_sub_le _ (X q c' : ℝ) _).trans (add_le_add hw (displacement X P haq hqb c'))

theorem RepresentativeWallTransfer_of : CriticalFK.S21.RepresentativeWallTransfer := by
  intro X a q b t c P w haq hqb _ hw
  have := (abs_le.1 (displacement X P haq hqb c)).1
  linarith

theorem U11_2_Representatives_of : CriticalFK.S21.U11_2_Representatives :=
  ⟨RepresentativeDisplacement_of, RepresentativeWallTransfer_of⟩

theorem E11_5_of : CriticalFK.S21.E11_5 := by
  intro G C P L hG hC hP
  have h1 : Real.log (1 + G) ≤ erasureBin G := Nat.le_ceil _
  have h3 : G ≤ Real.exp (erasureBin G) := by
    have := (Real.log_le_iff_le_exp (by linarith)).1 h1
    linarith
  refine ⟨h1, Nat.ceil_lt_add_one (Real.log_nonneg (by linarith)), h3, ?_⟩
  unfold rowTolerance
  gcongr

/-! ### Supplements for the use in L11.5 -/

/-- Heights of endpoints (upper: `h`, lower: minus the stored coordinate). -/
theorem endpointHeight_displacement (X : ℤ → Fin 2 → ℤ) {a q b : ℤ} (P : ℝ)
    (haq : a ≤ q) (hqb : q ≤ b) (c : Fin 2) :
    |(endpointHeight X q c : ℝ) - endpointHeight X (representative X a q P) c| ≤
      erasedRange X a b P := by
  have h := displacement X P haq hqb c
  unfold endpointHeight
  split_ifs
  · exact h
  · rw [abs_sub_comm] at h
    push_cast
    rwa [neg_sub_neg]

/-- The near-link comparison of heights at the representative, for all types of ends. -/
theorem endpointHeight_comparison (X : ℤ → Fin 2 → ℤ) {a q b : ℤ} (P : ℝ)
    (haq : a ≤ q) (hqb : q ≤ b) (t : ℤ) (c c' : Fin 2) (w : ℝ)
    (hw : |(endpointHeight X t c : ℝ) - endpointHeight X q c'| ≤ w) :
    |(endpointHeight X t c : ℝ) - endpointHeight X (representative X a q P) c'| ≤
      w + erasedRange X a b P :=
  (abs_sub_le _ (endpointHeight X q c' : ℝ) _).trans
    (add_le_add hw (endpointHeight_displacement X P haq hqb c'))

/-- Between the representative and the witness the word moves by at most the erased range.
So walls known up to `q` extend to the added stretch `[representative, q]`. -/
theorem segment_displacement (X : ℤ → Fin 2 → ℤ) {a q b u v : ℤ} (P : ℝ)
    (haq : a ≤ q) (hqb : q ≤ b) (c : Fin 2)
    (hu : representative X a q P ≤ u ∧ u ≤ q) (hv : representative X a q P ≤ v ∧ v ≤ q) :
    |(X u c : ℝ) - X v c| ≤ erasedRange X a b P := by
  obtain ⟨h1, _, h3⟩ := representative_spec X P haq
  have h := le_erasedRange X (a := a) (b := b) P c (u := u) (v := v) (by omega) (by omega)
  have eu := erasedPosition_sub X P c h1 hu.1 fun k hk hk' => h3 k hk (lt_of_lt_of_le hk' hu.2)
  have ev := erasedPosition_sub X P c h1 hv.1 fun k hk hk' => h3 k hk (lt_of_lt_of_le hk' hv.2)
  have e : erasedPosition X a u P c - erasedPosition X a v P c = X u c - X v c := by omega
  rw [e] at h
  exact_mod_cast h

/-- An allowance `C P e^√L` plus the erased range is at most the tolerance (11.5), if `1 ≤ C`. -/
theorem allowance_le_rowTolerance (X : ℤ → Fin 2 → ℤ) (a b : ℤ) {C P : ℝ} (L : ℝ)
    (hC : 1 ≤ C) (hP : 0 < P) :
    C * P * Real.exp (Real.sqrt L) + erasedRange X a b P ≤
      rowTolerance C P L (erasureBin (erasureSize X a b P)) := by
  have hR : 0 ≤ erasedRange X a b P := Nat.cast_nonneg _
  have hG : 0 ≤ erasureSize X a b P := div_nonneg hR hP.le
  have h := (E11_5_of _ C P L hG (by linarith) hP).2.2.2
  have h2 : erasedRange X a b P = P * erasureSize X a b P := by
    unfold erasureSize; field_simp
  have h3 : P * erasureSize X a b P ≤ C * (P * erasureSize X a b P) :=
    le_mul_of_one_le_left (mul_nonneg hP.le hG) hC
  rw [h2]
  linarith

end CriticalFK.P413
