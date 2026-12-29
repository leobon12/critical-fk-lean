import CriticalFK.P1906Smooth

/-! P1906: `HolesLikely → Smooth`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open I01 S03 P594 S48

theorem good_mono {n : ℕ} {c c' : ℝ} (h0 : 0 < c') (h : c' ≤ c) (i : ℕ) : goodChild n c i ⊆ goodChild n c' i := fun _ hx =>
  have hP := (unitScale_pos n).le
  ⟨hx.1, (mul_le_mul_of_nonneg_right h hP).trans hx.2.1, hx.2.2.trans (mul_le_mul_of_nonneg_right (inv_anti₀ h0 h) hP)⟩

theorem goodChild_measurable (n c i) : MeasurableSet (goodChild n c i) :=
  (measurableSet_setOfPred.2 (P1158.cut_measurable [i+1])).inter ((P1157.diskPerimeter_measurable [i+1]) (win_measurable n c))

/-- One size: its integral lies between the part on the good holes and this part plus the mass of the bad event. -/
theorem size_bounds {n k : ℕ} {c η : ℝ} {M : ℕ} (hbad : exactPalmLaw k (unitScale n) {x | x ∉ goodChild n c M ∧ x ∉ goodChild n c (M + 1)} ≤ ENNReal.ofReal η)
    {G : S12.PrimaryInput → ℝ≥0∞} (hG : Measurable G) (h1 : ∀ t, G t ≤ 1) {D : ℝ≥0∞}
    (hD : D = ∫⁻ x in sizeSet k, (if x ∈ goodChild n c M ∨ x ∈ goodChild n c (M+1) then G (eraseRoot (treeAt n x)) else 0) ∂pairLaw (unitScale n)) :
    D ≤ pairLaw (unitScale n) (sizeSet k) * ∫⁻ x, G (eraseRoot (treeAt n x)) ∂exactPalmLaw k (unitScale n) ∧
    pairLaw (unitScale n) (sizeSet k) * ∫⁻ x, G (eraseRoot (treeAt n x)) ∂exactPalmLaw k (unitScale n) ≤ D + ENNReal.ofReal η * pairLaw (unitScale n) (sizeSet k) := by
  have pr := pairLaw_prob (unitScale_pos n)
  have mb : MeasurableSet {x | x ∉ goodChild n c M ∧ x ∉ goodChild n c (M + 1)} := (goodChild_measurable n c M).compl.inter (goodChild_measurable n c (M+1)).compl
  have mg : Measurable fun x => G (eraseRoot (treeAt n x)) := hG.comp (eraseRoot_continuous.measurable.comp (treeAt_measurable n))
  rw [← size_part, hD]
  constructor
  · exact lintegral_mono fun x => by split_ifs <;> simp
  · have e : ENNReal.ofReal η * pairLaw (unitScale n) (sizeSet k) ≥
        ∫⁻ x in sizeSet k, {x | x ∉ goodChild n c M ∧ x ∉ goodChild n c (M + 1)}.indicator 1 x ∂pairLaw (unitScale n) := by
      rw [size_part, lintegral_indicator_one mb, mul_comm]; gcongr
    refine le_trans ?_ (add_le_add_right e _)
    rw [← lintegral_add_right _ (Measurable.indicator (f := (1 : PalmSample → ℝ≥0∞)) measurable_const mb)]
    refine lintegral_mono fun x => ?_
    by_cases a1 : x ∈ goodChild n c M <;> by_cases a2 : x ∈ goodChild n c (M+1) <;> simp [a1, a2, h1]

/-- **Nearby sizes.** -/
theorem smooth_of (h : HolesLikely) : Smooth := by
  intro E ε hε
  obtain ⟨M, hM⟩ := far_children E
  obtain ⟨C, hC, hsize⟩ := P1161.size_probability
  set η : ℝ := min (1 / 8) (ε / 5) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨c₀, hc₀, δ₁, hδ₁, hbad⟩ := h M η hη0
  let c := min c₀ 1
  have hc : 0 < c := lt_min hc₀ one_pos
  have hc1 : c ≤ c⁻¹ := (min_le_right _ _).trans ((one_le_inv₀ hc).2 (min_le_right _ _))
  let K : ℝ := C.toReal + 1
  have hK : 0 < K := by positivity
  obtain ⟨δ₂, hδ₂, hcl⟩ := hole_close hc hc1 (show 0 < η / (2 * K) by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  filter_upwards [hbad, hcl, hsize] with n b1 b2 b3 m hm hm' G hG h1 hE
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have m1 : (m : ℝ) ≤ (1 + δ₁) * n := hm'.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left δ₁ δ₂]) hn0)
  have m2 : (m : ℝ) ≤ (1 + δ₂) * n := hm'.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right δ₁ δ₂]) hn0)
  have pr := pairLaw_prob (unitScale_pos n)
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set ν := pairLaw (unitScale n) with hν
  have bad : ∀ k, n ≤ k → (k : ℝ) ≤ (1 + δ₁) * n → exactPalmLaw k (unitScale n) {x | x ∉ goodChild n c M ∧ x ∉ goodChild n c (M + 1)} ≤ ENNReal.ofReal η :=
    fun k h2 h3 => (measure_mono (show {x | x ∉ goodChild n c M ∧ x ∉ goodChild n c (M + 1)} ⊆ {x | x ∉ goodChild n c₀ M ∧ x ∉ goodChild n c₀ (M + 1)} from
      fun x hx => ⟨fun h => hx.1 (good_mono hc (min_le_left _ _) _ h), fun h => hx.2 (good_mono hc (min_le_left _ _) _ h)⟩)).trans (b1 k h2 h3)
  have bn := bad n le_rfl (by nlinarith)
  have bm := bad m hm m1
  -- the size n has a mass of order 1/n
  have hbn : 2 * (η / (2 * K) / (n + 1 : ℕ)) ≤ η * (ν (sizeSet n)).toReal := by
    have e1 : (1 : ℝ) ≤ C.toReal * (n + 1 : ℕ) * (ν (sizeSet n)).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.natCast_ne_top _)) (measure_ne_top ν (sizeSet n))) b3
      simpa only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast] using this
    have e2 : (0 : ℝ) ≤ (ν (sizeSet n)).toReal := ENNReal.toReal_nonneg
    have e3 : (1 : ℝ) ≤ K * (n + 1 : ℕ) * (ν (sizeSet n)).toReal := e1.trans (by gcongr; simp [K])
    have e4 : 2 * (η / (2 * K) / (n + 1 : ℕ)) = η * (1 / (K * (n + 1 : ℕ))) := by field_simp
    rw [e4]
    refine mul_le_mul_of_nonneg_left ?_ hη0.le
    rw [div_le_iff₀ (by positivity)]; linarith
  -- the good part of a test
  have main : ∀ G : S12.PrimaryInput → ℝ≥0∞, Measurable G → (∀ t, G t ≤ 1) → (∀ t t', (∀ a ∈ E, t a = t' a) → G t = G t') →
      ∃ D : ℕ → ℝ≥0∞, (∀ k, D k = ∫⁻ x in sizeSet k, (if x ∈ goodChild n c M ∨ x ∈ goodChild n c (M+1) then G (eraseRoot (treeAt n x)) else 0) ∂ν) ∧
        (∀ k, D k ≤ 1) ∧ (D m).toReal ≤ (D n).toReal + η * (ν (sizeSet n)).toReal ∧ (D n).toReal ≤ (D m).toReal + η * (ν (sizeSet n)).toReal := by
    intro G hG h1 hE
    let F₁ : ℕ → ℝ≥0∞ := fun k => ∫⁻ x in sizeSet k, {x | P1158.Cut x [M+1]}.indicator (fun x => firstRead n c G (restRead (unitScale n) [M+1] x)) x ∂ν
    let F₂ : ℕ → ℝ≥0∞ := fun k => ∫⁻ x in sizeSet k, {x | P1158.Cut x [M+2]}.indicator (fun x => secondRead n c M G (restRead (unitScale n) [M+2] x)) x ∂ν
    have c1 := b2 m hm m2 [M+1] (firstRead n c G) (firstRead_measurable n c hG) (fun o => by unfold firstRead; split_ifs <;> simp [h1])
      (fun o ho => ite_eq_right ho) F₁ fun _ => rfl
    have c2 := b2 m hm m2 [M+2] (secondRead n c M G) (secondRead_measurable n c M hG) (fun o => by unfold secondRead; split_ifs <;> simp [h1])
      (fun o ho => ite_eq_right fun h => ho h.1) F₂ fun _ => rfl
    have hsum : ∀ k, F₁ k + F₂ k = ∫⁻ x in sizeSet k, (if x ∈ goodChild n c M ∨ x ∈ goodChild n c (M+1) then G (eraseRoot (treeAt n x)) else 0) ∂ν := fun k => by
      have mf : Measurable ({x | P1158.Cut x [M+1]}.indicator fun x => firstRead n c G (restRead (unitScale n) [M+1] x)) :=
        ((firstRead_measurable n c hG).comp (restRead_measurable _ _)).indicator (measurableSet_setOfPred.2 (P1158.cut_measurable _))
      rw [← lintegral_add_left mf]
      exact lintegral_congr fun x => good_split hM hE x
    have hle : ∀ k, F₁ k + F₂ k ≤ 1 := fun k => by
      rw [hsum]
      calc _ ≤ ∫⁻ x in sizeSet k, 1 ∂ν := lintegral_mono fun x => by split_ifs <;> simp [h1]
        _ ≤ 1 := by simpa using prob_le_one
    have hfin : ∀ k, F₁ k + F₂ k ≠ ⊤ := fun k => ne_top_of_le_ne_top ENNReal.one_ne_top (hle k)
    have hq : 0 ≤ η / (2 * K) / (n + 1 : ℕ) := by positivity
    have conv : ∀ a b : ℕ, F₁ a ≤ F₁ b + ENNReal.ofReal (η / (2 * K) / (n + 1 : ℕ)) → F₂ a ≤ F₂ b + ENNReal.ofReal (η / (2 * K) / (n + 1 : ℕ)) →
        (F₁ a + F₂ a).toReal ≤ (F₁ b + F₂ b).toReal + η * (ν (sizeSet n)).toReal := fun a b d1 d2 => by
      have d3 : F₁ a + F₂ a ≤ (F₁ b + F₂ b) + ENNReal.ofReal (2 * (η / (2 * K) / (n + 1 : ℕ))) := by
        rw [two_mul, ENNReal.ofReal_add hq hq]
        exact (add_le_add d1 d2).trans_eq (by ring)
      have d4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin b, ENNReal.ofReal_ne_top⟩) d3
      rw [ENNReal.toReal_add (hfin b) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at d4
      linarith
    exact ⟨fun k => F₁ k + F₂ k, hsum, hle, conv m n c1.1 c2.1, conv n m c1.2 c2.2⟩
  obtain ⟨D, d1, d2, d3, d4⟩ := main G hG h1 hE
  obtain ⟨U, u1, u2, u3, u4⟩ := main (fun _ => 1) measurable_const (fun _ => le_rfl) fun _ _ _ => rfl
  have fin : ∀ {a : ℝ≥0∞}, a ≤ 1 → a ≠ ⊤ := fun h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  -- the bounds as real numbers
  have hI : ∀ k, ν (sizeSet k) * ∫⁻ x, G (eraseRoot (treeAt n x)) ∂exactPalmLaw k (unitScale n) ≤ ν (sizeSet k) := fun k => by
    rw [← size_part]
    calc _ ≤ ∫⁻ x in sizeSet k, 1 ∂ν := lintegral_mono fun x => h1 _
      _ = _ := by simp
  have real : ∀ k, exactPalmLaw k (unitScale n) {x | x ∉ goodChild n c M ∧ x ∉ goodChild n c (M + 1)} ≤ ENNReal.ofReal η →
      ((D k).toReal ≤ (ν (sizeSet k)).toReal * (∫⁻ x, G (eraseRoot (treeAt n x)) ∂exactPalmLaw k (unitScale n)).toReal ∧
        (ν (sizeSet k)).toReal * (∫⁻ x, G (eraseRoot (treeAt n x)) ∂exactPalmLaw k (unitScale n)).toReal ≤ (D k).toReal + η * (ν (sizeSet k)).toReal) ∧
      ((U k).toReal ≤ (ν (sizeSet k)).toReal ∧ (ν (sizeSet k)).toReal ≤ (U k).toReal + η * (ν (sizeSet k)).toReal) := fun k hk => by
    have f1 := size_bounds hk hG h1 (d1 k)
    have f2 := size_bounds hk (G := fun _ => 1) measurable_const (fun _ => le_rfl) (u1 k)
    have f3 : ν (sizeSet k) * ∫⁻ _, 1 ∂exactPalmLaw k (unitScale n) = ν (sizeSet k) := (size_part k fun _ => 1).symm.trans (setLIntegral_one _)
    simp only [← hν] at f1 f2
    rw [f3] at f2
    have t1 := measure_ne_top ν (sizeSet k)
    have up : ∀ {A X : ℝ≥0∞}, X ≤ 1 → A ≤ X + ENNReal.ofReal η * ν (sizeSet k) → A.toReal ≤ X.toReal + η * (ν (sizeSet k)).toReal := fun hX hA => by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin hX, ENNReal.mul_ne_top ENNReal.ofReal_ne_top t1⟩) hA
      rwa [ENNReal.toReal_add (fin hX) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top t1), ENNReal.toReal_mul, ENNReal.toReal_ofReal hη0.le] at this
    rw [← ENNReal.toReal_mul]
    exact ⟨⟨ENNReal.toReal_mono (ne_top_of_le_ne_top t1 (hI k)) f1.1, up (d2 k) f1.2⟩, ENNReal.toReal_mono t1 f2.1, up (u2 k) f2.2⟩
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := real m bm
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := real n bn
  have hbpos : 0 < (ν (sizeSet n)).toReal := by
    have : 0 < 2 * (η / (2 * K) / (n + 1 : ℕ)) := by positivity
    exact pos_of_mul_pos_right (this.trans_le hbn) hη0.le
  have hapos : 0 < (ν (sizeSet m)).toReal := by nlinarith [min_le_left (1/8 : ℝ) (ε/5)]
  have one : ∀ k, 0 < (ν (sizeSet k)).toReal → ∫⁻ x, G (eraseRoot (treeAt n x)) ∂exactPalmLaw k (unitScale n) ≤ 1 := fun k hk => by
    have hz : ν (sizeSet k) ≠ 0 := fun h => by rw [h] at hk; simp at hk
    exact (ENNReal.mul_le_mul_iff_right hz (measure_ne_top _ _)).1 ((hI k).trans_eq (mul_one _).symm)
  have r1 := one m hapos
  have r2 := one n hbpos
  obtain ⟨s1, s2⟩ := close_ratio hη0 (min_le_left _ _) hbpos ENNReal.toReal_nonneg (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top r1)
    p1 p2 q1 q2 d3 d4 p3 p4 q3 q4 u3 u4
  have hη5 : 5 * η ≤ ε := by linarith [min_le_right (1/8 : ℝ) (ε/5)]
  have back : ∀ {a b : ℝ≥0∞}, a ≤ 1 → b ≤ 1 → a.toReal ≤ b.toReal + 5 * η → a ≤ b + ENNReal.ofReal ε := fun ha hb h => by
    rw [← ENNReal.ofReal_toReal (fin ha), ← ENNReal.ofReal_toReal (fin hb), ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le]
    exact ENNReal.ofReal_le_ofReal (h.trans (by linarith))
  exact ⟨back r1 r2 s1, back r2 r1 s2⟩

end CriticalFK.P1906
#print axioms CriticalFK.P1906.smooth_of
