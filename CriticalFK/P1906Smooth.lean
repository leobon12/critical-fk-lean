import CriticalFK.P1906Flat

/-! P1906: nearby exact sizes give nearly the same law of the tree, if good holes are likely. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open I01 S03 P594 S48

/-- The child i of the blue root was cut off and has a macroscopic perimeter. (`[i+1]` is the i-th largest child of the blue root, `P661.sideOf`.) -/
def goodChild (n : ℕ) (c : ℝ) (i : ℕ) : Set PalmSample :=
  {x | P1158.Cut x [i+1] ∧ c * unitScale n ≤ diskPerimeter [i+1] x ∧ (diskPerimeter [i+1] x : ℝ) ≤ c⁻¹ * unitScale n}

/-- Good holes are likely, uniformly for the sizes near n. -/
def HolesLikely : Prop :=
  ∀ (M : ℕ) (ε : ℝ), 0 < ε → ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → (m : ℝ) ≤ (1 + δ) * n →
    exactPalmLaw m (unitScale n) {x | x ∉ goodChild n c M ∧ x ∉ goodChild n c (M + 1)} ≤ ENNReal.ofReal ε

/-- The erased tree is read outside of the hole. -/
theorem erase_out (n : ℕ) (x : PalmSample) {i : ℕ} {a : S12.Address} (ha : ¬ [i+1] <+: a) :
    eraseRoot (treeAt n x) a = eraseRoot (outTree (unitScale n) [i+1] x) a := by
  unfold eraseRoot outTree treeAt
  rw [ite_eq_right ha]
  by_cases h : a = []
  · subst h
    simp only [ite_true]
    split_ifs
    · rw [setArea_setArea]
    · rfl
  · have h1 : ¬ Above a [i+1] := by
      rintro (⟨h', -⟩ | ⟨-, h2, h3⟩)
      · exact h h'
      · rcases a with _ | ⟨b, a⟩
        · exact h rfl
        · obtain ⟨rfl, h4⟩ := List.cons_prefix_cons.1 h2
          rw [List.prefix_nil.1 h4] at h3
          exact h3 rfl
    simp only [h, ite_false, h1]

theorem far_children (E : Finset S12.Address) : ∃ M : ℕ, ∀ i, M ≤ i → ∀ a ∈ E, ¬ [i+1] <+: a := by
  refine ⟨E.sup fun a => a.headD 0, fun i hi a ha h => ?_⟩
  have h1 := Finset.le_sup (f := fun a : S12.Address => a.headD 0) ha
  obtain ⟨b, rfl⟩ := h
  simp only [List.singleton_append, List.headD_cons] at h1
  omega

/-- The perimeter is in the window. -/
def Win (n : ℕ) (c : ℝ) (p : ℕ) : Prop := c * unitScale n ≤ p ∧ (p : ℝ) ≤ c⁻¹ * unitScale n

def firstRead (n : ℕ) (c : ℝ) (G : S12.PrimaryInput → ℝ≥0∞) (o : Rest) : ℝ≥0∞ := if Win n c o.2.2.1 then G (eraseRoot o.1) else 0

def secondRead (n : ℕ) (c : ℝ) (M : ℕ) (G : S12.PrimaryInput → ℝ≥0∞) (o : Rest) : ℝ≥0∞ :=
  if Win n c o.2.2.1 ∧ ¬ ((o.2.1 [M+1]).1 = true ∧ Win n c (o.2.1 [M+1]).2) then G (eraseRoot o.1) else 0

theorem win_measurable (n : ℕ) (c : ℝ) : MeasurableSet {p : ℕ | Win n c p} := .of_discrete

theorem firstRead_measurable (n c) {G : S12.PrimaryInput → ℝ≥0∞} (hG : Measurable G) : Measurable (firstRead n c G) :=
  Measurable.ite (measurable_snd.snd.fst (win_measurable n c)) (hG.comp (eraseRoot_continuous.measurable.comp measurable_fst)) measurable_const

theorem secondRead_measurable (n c M) {G : S12.PrimaryInput → ℝ≥0∞} (hG : Measurable G) : Measurable (secondRead n c M G) := by
  have h1 : Measurable fun o : Rest => o.2.1 [M+1] := (measurable_pi_apply [M+1]).comp measurable_snd.fst
  refine Measurable.ite ((measurable_snd.snd.fst (win_measurable n c)).inter
    ((h1.fst (measurableSet_singleton true)).inter (h1.snd (win_measurable n c))).compl) (hG.comp (eraseRoot_continuous.measurable.comp measurable_fst)) measurable_const

/-- One hole: the masses of two sizes are close. -/
theorem hole_close {c : ℝ} (hc : 0 < c) (hc1 : c ≤ c⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → (m : ℝ) ≤ (1 + δ) * n → ∀ (l : S12.Address) (H : Rest → ℝ≥0∞), Measurable H → (∀ o, H o ≤ 1) →
      (∀ o, ¬ Win n c o.2.2.1 → H o = 0) → ∀ F : ℕ → ℝ≥0∞,
        (∀ k, F k = ∫⁻ x in sizeSet k, {x | P1158.Cut x l}.indicator (fun x => H (restRead (unitScale n) l x)) x ∂pairLaw (unitScale n)) →
          F m ≤ F n + ENNReal.ofReal (ε / (n + 1 : ℕ)) ∧ F n ≤ F m + ENNReal.ofReal (ε / (n + 1 : ℕ)) := by
  obtain ⟨δ, hδ, h1⟩ := mass_flat hc hc1 hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1, P534.unitScale_tendsto.eventually_gt_atTop 1] with n h1 hP m hm hm' l H mH hH1 hH0 F hF
  have hP0 : 0 < unitScale n := unitScale_pos n
  have pr := pairLaw_prob hP0
  have hz : ∀ o : Rest, o.2.2.1 = 0 → H o = 0 := fun o ho => hH0 o fun h => by
    have := h.1; rw [ho, Nat.cast_zero] at this; exact absurd this (not_le.2 (mul_pos hc hP0))
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have step : ∀ k k' : ℕ, (∀ p V : ℕ, Win n c p → volumeMass p (((2 * (k + 1) : ℕ) : ℤ) - V) ≤ volumeMass p (((2 * (k' + 1) : ℕ) : ℤ) - V) + ε / (n + 1 : ℕ)) →
      F k ≤ F k' + ENNReal.ofReal (ε / (n + 1 : ℕ)) := by
    intro k k' h
    rw [hF, hF, size_hole hP l k mH hz, size_hole hP l k' mH hz]
    have e : ENNReal.ofReal (ε / (n + 1 : ℕ)) = ∫⁻ _, ENNReal.ofReal (ε / (n + 1 : ℕ)) ∂pairLaw (unitScale n) := by simp
    rw [e, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ {x | P1158.Cut x l}
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      by_cases hw : Win n c (diskPerimeter l x)
      · calc _ ≤ H (restRead (unitScale n) l x) * (ENNReal.ofReal (volumeMass (diskPerimeter l x) (((2 * (k' + 1) : ℕ) : ℤ) - (sphereSize x - diskSize l x : ℕ))) + ENNReal.ofReal (ε / (n + 1 : ℕ))) := by
              gcongr
              exact (ENNReal.ofReal_le_ofReal (h _ _ hw)).trans ENNReal.ofReal_add_le
          _ ≤ _ := by rw [mul_add]; gcongr; exact mul_le_of_le_one_left zero_le (hH1 _)
      · rw [hH0 (restRead (unitScale n) l x) hw]; simp
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; exact zero_le
  have flat : ∀ p V : ℕ, Win n c p → |volumeMass p (((2 * (m + 1) : ℕ) : ℤ) - V) - volumeMass p (((2 * (n + 1) : ℕ) : ℤ) - V)| ≤ ε / (n + 1 : ℕ) := fun p V hp => by
    rw [le_div_iff₀ hN, mul_comm]; exact h1 m hm hm' p V hp.1 hp.2
  exact ⟨step m n fun p V hp => by linarith [(abs_le.1 (flat p V hp)).2], step n m fun p V hp => by linarith [(abs_le.1 (flat p V hp)).1]⟩

/-- The part of a test on the good holes. -/
theorem good_split {n : ℕ} {c : ℝ} {M : ℕ} {E : Finset S12.Address} (hE : ∀ i, M ≤ i → ∀ a ∈ E, ¬ [i+1] <+: a) {G : S12.PrimaryInput → ℝ≥0∞}
    (hG : ∀ t t', (∀ a ∈ E, t a = t' a) → G t = G t') (x : PalmSample) :
    {x | P1158.Cut x [M+1]}.indicator (fun x => firstRead n c G (restRead (unitScale n) [M+1] x)) x +
      {x | P1158.Cut x [M+2]}.indicator (fun x => secondRead n c M G (restRead (unitScale n) [M+2] x)) x =
      if x ∈ goodChild n c M ∨ x ∈ goodChild n c (M+1) then G (eraseRoot (treeAt n x)) else 0 := by
  have g1 : G (eraseRoot (outTree (unitScale n) [M+1] x)) = G (eraseRoot (treeAt n x)) :=
    hG _ _ fun a ha => (erase_out n x (hE M le_rfl a ha)).symm
  have g2 : G (eraseRoot (outTree (unitScale n) [M+2] x)) = G (eraseRoot (treeAt n x)) :=
    hG _ _ fun a ha => (erase_out n x (hE (M+1) (Nat.le_succ M) a ha)).symm
  have hl : ¬ [M+2] <+: [M+1] := by simp
  have r : (restRead (unitScale n) [M+2] x).2.1 [M+1] = (decide (P1158.Cut x [M+1]), diskPerimeter [M+1] x) := ite_eq_right hl
  have m1 : x ∈ goodChild n c M ↔ P1158.Cut x [M+1] ∧ Win n c (diskPerimeter [M+1] x) := Iff.rfl
  have m2 : x ∈ goodChild n c (M+1) ↔ P1158.Cut x [M+2] ∧ Win n c (diskPerimeter [M+2] x) := Iff.rfl
  have f1 : firstRead n c G (restRead (unitScale n) [M+1] x) = if Win n c (diskPerimeter [M+1] x) then G (eraseRoot (treeAt n x)) else 0 := by
    rw [← g1]; rfl
  have f2 : secondRead n c M G (restRead (unitScale n) [M+2] x) =
      if Win n c (diskPerimeter [M+2] x) ∧ ¬ (P1158.Cut x [M+1] ∧ Win n c (diskPerimeter [M+1] x)) then G (eraseRoot (treeAt n x)) else 0 := by
    unfold secondRead
    rw [r, ← g2]
    simp only [decide_eq_true_eq]
    rfl
  simp only [indicator_apply, mem_ofPred_eq, f1, f2, m1, m2]
  by_cases a1 : P1158.Cut x [M+1] <;> by_cases a2 : P1158.Cut x [M+2] <;> by_cases a3 : Win n c (diskPerimeter [M+1] x) <;>
    by_cases a4 : Win n c (diskPerimeter [M+2] x) <;> simp [a1, a2, a3, a4]

/-- The calculation. -/
theorem close_ratio {a b e f D D' U U' η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) (hb : 0 < b) (he : 0 ≤ e) (he1 : e ≤ 1)
    (h1 : D ≤ a * e) (h2 : a * e ≤ D + η * a) (h3 : D' ≤ b * f) (h4 : b * f ≤ D' + η * b) (h5 : D ≤ D' + η * b) (h6 : D' ≤ D + η * b)
    (u1 : U ≤ a) (u2 : a ≤ U + η * a) (u3 : U' ≤ b) (u4 : b ≤ U' + η * b) (u5 : U ≤ U' + η * b) (u6 : U' ≤ U + η * b) :
    e ≤ f + 5 * η ∧ f ≤ e + 5 * η := by
  have k1 : b - a ≤ 2 * η * b := by linarith
  have k2 : a - b ≤ η * a + η * b := by linarith
  have k0 : 0 < a := by nlinarith
  have k3 : a ≤ 9 / 7 * b := by nlinarith
  have k4 : a - b ≤ 16 / 7 * (η * b) := by nlinarith
  have hηb : 0 < η * b := mul_pos hη hb
  have k5 : (b - a) * e ≤ 2 * η * b := by
    by_cases h : 0 ≤ b - a
    · nlinarith
    · nlinarith
  have k6 : (a - b) * e ≤ 16 / 7 * (η * b) := by
    by_cases h : 0 ≤ a - b
    · nlinarith
    · nlinarith
  have k7 : η * a ≤ 9 / 7 * (η * b) := by nlinarith
  constructor
  · have : b * e ≤ b * (f + 5 * η) := by nlinarith
    exact le_of_mul_le_mul_left this hb
  · have : b * f ≤ b * (e + 5 * η) := by nlinarith
    exact le_of_mul_le_mul_left this hb

end CriticalFK.P1906
