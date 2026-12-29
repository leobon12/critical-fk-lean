import CriticalFK.P578Laws

/-! The averaged main law dominates the reference mass of every wide word. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

theorem jump_pos {e : PassageCase} {d : ℕ} (he : e.Valid d) : (20 : ℝ) ≤ jump e := by
  obtain ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩,hb,-⟩ := he
  have : (20 : ℚ) ≤ jump e := by unfold jump; linarith
  exact_mod_cast this

theorem tape_lower {p : ℕ} (D : S03.Disk p) (τ : List Bool → List Move) (n : ℕ) (ρ : ℝ)
    (Φ : List Move → ℝ≥0∞) (B : List Bool → ℝ≥0∞)
    (h : ∀ c w, w.length = n → Stays w ρ → w <+: τ c → Φ w ≤ B c) :
    ∑' w : List Move, (if w.length = n ∧ Stays w ρ then Φ w else 0) *
      coinTape D {c | w <+: τ c} ≤ ∫⁻ c, B c ∂coinTape D := by
  have h1 : ∀ w : List Move, (if w.length = n ∧ Stays w ρ then Φ w else 0) *
      coinTape D {c | w <+: τ c} = ∫⁻ c, (if w.length = n ∧ Stays w ρ then Φ w else 0) *
        ({c | w <+: τ c} : Set (List Bool)).indicator 1 c ∂coinTape D := fun w => by
    rw [lintegral_const_mul _ (measurable_of_countable _),
      lintegral_indicator_one MeasurableSet.of_discrete]
  simp_rw [h1]
  rw [← lintegral_tsum fun _ => (measurable_of_countable _).aemeasurable]
  refine lintegral_mono fun c => ?_
  refine le_trans (ENNReal.tsum_le_tsum fun w => ?_)
    (prefix_sum_le n (τ c) (fun w => if Stays w ρ then Φ w else 0) (B c) ?_)
  · by_cases h2 : w <+: τ c <;> by_cases h3 : w.length = n <;> by_cases h4 : Stays w ρ <;>
      simp [h2, h3, h4]
  · intro w h2 h3
    split_ifs with h4
    · exact h c w h2 h4 h3
    · exact zero_le

theorem main_lower (hL : PrefixLaw) : ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
    ∀ (e : PassageCase) (d : ℕ), e.Valid d → ∀ (r P : ℝ), 1 ≤ P →
    ∀ (n : ℕ) (F : TargetedSample → ℝ≥0∞) (Φ : List Move → ℝ≥0∞),
      (∀ W y, W.length = n → Wide e P W → MainSeen e r P y W → Φ W ≤ F y) →
      c * ∑' W : List Move, (if W.length = n ∧ Wide e P W then wordMass W * Φ W else 0) ≤
        ∫⁻ y, F y ∂targetedMain (design e) r P := by
  obtain ⟨c,hc,hc',h⟩ := prefix_lower hL
  refine ⟨c/8, ENNReal.div_pos hc.ne' (by norm_num), ENNReal.div_lt_top hc'.ne (by norm_num), ?_⟩
  intro e d he r P hP n F Φ hF
  have hj := jump_pos he
  have hjP : (20 : ℝ) ≤ jump e * P := by nlinarith
  have hlow : (((design e).lower : ℚ) : ℝ) = 100 * jump e := by simp [design]
  have hup : (((design e).upper : ℚ) : ℝ) = 101 * jump e := by simp [design]
  set I := Finset.Icc ⌈((design e).lower : ℝ)*P⌉₊ ⌊((design e).upper : ℝ)*P⌋₊ with hI
  have hne : I.Nonempty := by
    rw [hI, Finset.nonempty_Icc, hlow, hup, Nat.ceil_le]
    have := Nat.lt_floor_add_one (101 * (jump e : ℝ) * P)
    linarith
  rw [targetedMain, Measure.lintegral_bind (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable, lintegral_uniform]
  set S := c / 8 * ∑' W : List Move, (if W.length = n ∧ Wide e P W then wordMass W * Φ W else 0)
  have hone : ∀ p ∈ I, S ≤ ∫⁻ y, F y ∂((S03.criticalDisk p).bind fun D =>
      ((Measure.pi fun _ : Fin (S03.diskLoops D) => coinLaw).prod (uniformBelow (p-1))).map
        fun w => (⟨⟨p,D⟩, List.ofFn w.1, w.2+1, ⌊((design e).time : ℝ)*r⌋₊, 0, 0, [], []⟩ :
          TargetedSample)) := by
    intro p hp
    rw [hI, Finset.mem_Icc, hlow, hup] at hp
    have hp1 : 100 * (jump e : ℝ) * P ≤ p := Nat.ceil_le.1 hp.1
    have hp2 : (p : ℝ) ≤ 101 * jump e * P := (Nat.le_floor_iff (by nlinarith)).1 hp.2
    have hp8 : 8 ≤ p := by
      have : (8 : ℝ) ≤ p := by linarith
      exact_mod_cast this
    rw [Measure.lintegral_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable]
    refine le_trans (targets_lower (n := n) hp8 (ρ := 10 * (jump e : ℝ) * P) (by nlinarith)
      (by linarith) (fun x w hw h1 h2 => h p x w _ hw (by nlinarith) (by linarith) h1 h2) Φ) ?_
    refine lintegral_mono fun D => ?_
    rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    have : SFinite (uniformBelow (p-1)) := by
      rw [uniformBelow]; split_ifs
      · infer_instance
      · unfold S20.uniformOn; infer_instance
    rw [lintegral_prod_symm _ (measurable_of_countable _).aemeasurable]
    refine lintegral_mono fun x => ?_
    refine le_trans (tape_lower D (fun c => (targetedTrace ⟨p,D⟩ (x+1) c).steps) n _ Φ
      (fun c => F ⟨⟨p,D⟩, c, x+1, ⌊((design e).time : ℝ)*r⌋₊, 0, 0, [], []⟩) ?_) ?_
    · intro c w h1 h2 h3
      exact hF w _ h1 h2 ⟨hp1,hp2,rfl,h3⟩
    · rw [coinTape, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  have h0 : (I.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hne).ne'
  calc S = (I.card : ℝ≥0∞)⁻¹ * ∑ p ∈ I, S := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ _ := by gcongr with p hp; exact hone p hp

end CriticalFK.P578
