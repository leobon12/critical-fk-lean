import CriticalFK.P578Assemble

/-! The quiet recipe, and what the two jump recipes have in common. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

theorem slack_pos {e : PassageCase} {d : ℕ} (he : e.Valid d) : (0 : ℝ) < slack e := by
  have h : 0 < e.regime.inset := he.1.2.2.2.2.2.2.2.2.1
  have : 0 < slack e := by unfold slack; linarith
  exact_mod_cast this

theorem lengths {e : PassageCase} {d : ℕ} (he : e.Valid d) {r : ℝ} (hr : 2 ≤ r) :
    r / 2 ≤ leadLength e r ∧ (leadLength e r : ℝ) ≤ 2 * r ∧
    r / 2 ≤ tailLength r ∧ (tailLength r : ℝ) ≤ 2 * r := by
  have ho : (0 : ℝ) < e.regime.outerBefore := by
    exact_mod_cast he.1.1.trans (he.1.2.1.trans_le (min_le_left _ _))
  have e1 : ((design e).time : ℝ) = e.regime.outerBefore + 1 := by simp [design]
  have a1 := Nat.floor_le (show 0 ≤ ((design e).time : ℝ) * r by rw [e1]; positivity)
  have a2 := Nat.lt_floor_add_one (((design e).time : ℝ) * r)
  have b1 := Nat.floor_le (show 0 ≤ (e.regime.outerBefore : ℝ) * r by positivity)
  have b2 := Nat.lt_floor_add_one ((e.regime.outerBefore : ℝ) * r)
  rw [e1] at a1 a2
  have hle : outerCut e r false ≤ centre e r := by
    unfold outerCut centre
    apply Nat.floor_le_floor
    rw [e1]
    simp only [Bool.false_eq_true, ite_false]
    nlinarith
  have hc : ((leadLength e r : ℕ) : ℝ) = (centre e r : ℝ) - outerCut e r false := by
    unfold leadLength; rw [Nat.cast_sub hle]
  have c1 : (centre e r : ℝ) = ⌊((e.regime.outerBefore : ℝ) + 1) * r⌋₊ := by
    unfold centre; rw [e1]
  have c2 : (outerCut e r false : ℝ) = ⌊(e.regime.outerBefore : ℝ) * r⌋₊ := by
    simp [outerCut]
  have d1 := Nat.le_ceil r
  have d2 := Nat.ceil_lt_add_one (show 0 ≤ r by linarith)
  rw [hc, c1, c2]
  unfold tailLength
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- One constant for the small windows of all lengths which occur. -/
theorem small_mass (hS : SmallMass) {e : PassageCase} {d : ℕ} (he : e.Valid d) :
    ∃ (s : ℝ≥0∞) (r₀ : ℝ), 0 < s ∧ 2 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ k : ℕ,
      (k ≤ leadLength e r ∨ k ≤ tailLength r) →
        s ≤ massOf fun w => w.length = k ∧ Stays w ((slack e : ℝ) * unitPerimeter r) := by
  obtain ⟨c,r₀,hc,h⟩ := hS (slack e) 2 (slack_pos he) (by norm_num)
  refine ⟨ENNReal.ofReal c, max r₀ 2, ENNReal.ofReal_pos.2 hc, le_max_right _ _, ?_⟩
  intro r hr k hk
  obtain ⟨-,l2,-,l4⟩ := lengths he ((le_max_right _ _).trans hr)
  refine (h r ((le_max_left _ _).trans hr) k ?_).trans (le_of_eq (tsum_congr fun w => by congr))
  rcases hk with hk | hk
  · exact (Nat.cast_le.2 hk).trans l2
  · exact (Nat.cast_le.2 hk).trans l4

theorem tsum_pair (f g : List Move → ℝ≥0∞) (Ψ₁ Ψ₂ : List Move → ℝ≥0∞) :
    ∑' A : List Move, ∑' Z : List Move, f A * g Z * (Ψ₁ A * Ψ₂ Z) =
      (∑' A, f A * Ψ₁ A) * ∑' Z, g Z * Ψ₂ Z := by
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun Z => by ring

theorem massOf_eq (n : ℕ) (ρ : ℝ) : ∑' A : List Move, (if A.length = n then wordMass A else 0) *
    (if Stays A ρ then 1 else 0) = massOf fun w => w.length = n ∧ Stays w ρ := by
  refine tsum_congr fun A => ?_
  by_cases h1 : A.length = n <;> by_cases h2 : Stays A ρ <;> simp [h1, h2]

/-- Best success over the places of the large step. -/
def jumpSup (ρ : ℝ) (T : List Move → List Move → Move → Prop)
    (I : List Move → List Move → Move → ℝ≥0∞) (A : List Move) : ℝ≥0∞ :=
  ⨆ (u : List Move) (v : List Move) (m : Move)
    (_ : A = u ++ m :: v ∧ Stays u ρ ∧ Stays v ρ ∧ T u v m), I u v m

theorem jumpSup_le {ρ : ℝ} {T : List Move → List Move → Move → Prop}
    {I : List Move → List Move → Move → ℝ≥0∞} {A : List Move} {b : ℝ≥0∞}
    (h : ∀ u v m, A = u ++ m :: v → Stays u ρ → Stays v ρ → T u v m → I u v m ≤ b) :
    jumpSup ρ T I A ≤ b :=
  iSup_le fun u => iSup_le fun v => iSup_le fun m => iSup_le fun hh =>
    h u v m hh.1 hh.2.1 hh.2.2.1 hh.2.2.2

theorem jumpSup_ne {ρ : ℝ} {T : List Move → List Move → Move → Prop}
    {I : List Move → List Move → Move → ℝ≥0∞} {A : List Move} (h : jumpSup ρ T I A ≠ 0) :
    ∃ u v m, A = u ++ m :: v ∧ Stays u ρ ∧ Stays v ρ ∧ T u v m := by
  by_contra hc
  exact h (le_antisymm (jumpSup_le fun u v m h1 h2 h3 h4 => (hc ⟨u,v,m,h1,h2,h3,h4⟩).elim) zero_le)

/-- The window which contains the large step, of a length of the order of the clock. -/
theorem jump_window {ρ r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) {N : ℕ} (hN : r / 2 ≤ N)
    (T : List Move → List Move → Move → Prop) (I : List Move → List Move → Move → ℝ≥0∞)
    (hT : ∀ u v m, T u v m → 2 * ρ < |((S08.forgetStep m.1).2 : ℝ)|) {s h : ℝ≥0∞}
    (hs : ∀ k ≤ N, s ≤ massOf fun w => w.length = k ∧ Stays w ρ)
    (hh : ∀ u v, Stays u ρ → Stays v ρ →
      ENNReal.ofReal (a / r) * h ≤ ∑' m : Move, if T u v m then moveMass m * I u v m else 0) :
    ENNReal.ofReal (a / 2) * (s * s) * h ≤
      ∑' A : List Move, (if A.length = N then wordMass A else 0) * jumpSup ρ T I A := by
  refine le_trans ?_ (jump_lower N T I (jumpSup ρ T I)
    (fun m => 2 * ρ < |((S08.forgetStep m.1).2 : ℝ)|) hT
    (fun u hu x hx => not_lt.2 (step_small hu x hx))
    (fun u v m _ h1 h2 h3 => le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le m
      (le_iSup_of_le ⟨rfl,h1,h2,h3⟩ le_rfl)))) hs (fun u v h1 h2 _ => hh u v h1 h2))
  have h1 : ENNReal.ofReal (a/2) ≤ N * ENNReal.ofReal (a/r) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc a/2 = r/2 * (a/r) := by field_simp
      _ ≤ _ := by gcongr
  calc _ ≤ (N * ENNReal.ofReal (a/r)) * (s*s) * h := by gcongr
    _ = _ := by ring

theorem forget_ring (side : F14.Side) (runs : List ℕ) :
    (S08.forgetStep (ringStep side runs)).2 = (runs.length : ℤ) - 2 := by
  unfold ringStep S08.forgetStep F14.Step.increment
  split_ifs <;> simp

theorem quiet_case (hL : PrefixLaw) (hO : OffsetMass) (hS : SmallMass) (hQ : QuietReading)
    {e : PassageCase} {d : ℕ} (he : e.Valid d) (hk : e.kind = .none ∨ e.kind = .initialWall) :
    ∃ δ : TargetedDesign, δ.Valid ∧ ∃ (κ : ℝ≥0∞) (r₀ : ℝ), 0 < κ ∧ κ < ∞ ∧ ∀ r ≥ r₀,
      IsProbabilityMeasure (targetedLaw e δ r (unitPerimeter r)) ∧
      κ • (referenceRecord e r (unitPerimeter r)).restrict
          {R | RegularRecord e r (unitPerimeter r) R} ≤
        targetedRecords e δ r (unitPerimeter r) := by
  refine recipe hL hO he ?_
  obtain ⟨s,r₁,hs,-,hsm⟩ := small_mass hS he
  obtain ⟨r₂,hQ⟩ := hQ e d he hk
  have hh : e.hasHelper = false := by rcases hk with h | h <;> simp [PassageCase.hasHelper, h]
  have hp : e.kind ≠ .positive := by rcases hk with h | h <;> simp [h]
  refine ⟨s*s, max r₁ r₂, ENNReal.mul_pos hs.ne' hs.ne', ?_⟩
  intro r hr P R hR hpl
  have hr1 : r₁ ≤ r := (le_max_left _ _).trans hr
  have hr2 : r₂ ≤ r := (le_max_right _ _).trans hr
  refine ⟨fun A Z => (if Stays A ((slack e : ℝ) * P) then 1 else 0) *
    (if Stays Z ((slack e : ℝ) * P) then 1 else 0), ?_, ?_⟩
  · intro A Gm Gp Z hw h0
    have hA : Stays A ((slack e : ℝ) * P) := by by_contra h; simp [h] at h0
    have hZ : Stays Z ((slack e : ℝ) * P) := by by_contra h; simp [h] at h0
    obtain ⟨h1,h2⟩ := hQ r hr2 R hR hpl A Gm Gp Z hw hA hZ
    refine ⟨h1, fun y hy => ?_⟩
    dsimp only
    rw [ite_eq_left hA, ite_eq_left hZ, mul_one]
    refine (inner_all fun y' a b c d' => ?_).ge
    refine h2 y' ⟨a ▸ hy.1, a ▸ hy.2.1, d' ▸ hy.2.2.1, ?_⟩
    have : y'.trace = y.trace := by unfold TargetedSample.trace; rw [a, b, c]
    rw [this]; exact hy.2.2.2
  · obtain ⟨-,-,-,-,-,-,-,-,-,-,hseam,hhelp⟩ := hR
    rw [ite_eq_right hp] at hseam
    rw [ite_eq_right (by simp [hh])] at hhelp
    have e1 : helperPart R = 1 := by rw [helperPart, hhelp.1]
    have e2 : seamPart R = 1 := by rw [seamPart, hseam]
    rw [e1, e2, ite_eq_right (by simp [hh])]
    simp only [pow_zero, mul_one]
    rw [tsum_pair, massOf_eq, massOf_eq]
    exact mul_le_mul' (hsm r hr1 _ (Or.inl le_rfl)) (hsm r hr1 _ (Or.inr le_rfl))

end CriticalFK.P578
