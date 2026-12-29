import CriticalFK.P1257Sphere

/-! P1257: the repaired `P508.Gap5` (p. 178, whole-trunk decay in every band), for the central
start of P1259 and any two drawings with the properties of p. 178. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1257
open I01 S19 F14

/-- The bad roots have small probability in one critical disk, uniformly in `ell`. -/
theorem badRoot_bound (hE : I01.E9_13_actual) (hP : S19.P10_6) {G : Bool → ℝ → Geometry}
    (hG : ∀ red ell, Drawing (G red ell)) (hR : ∀ red, RecurrenceFor (G red))
    (hS : ∀ red, SameBad (G red)) (hB : ∀ red, BadTimeFor (G red 1)) {a b D : ℝ} (ha : 0 < a) (hab : a ≤ b) (hD : 0 < D)
    {η : ℝ} (hη : 0 < η) : ∃ C > b, 1 ≤ C ∧ ∃ K : Bool → ℝ, (∀ red, 0 < K red) ∧
      ∀ᶠ n in atTop, ∀ ell p, PerimeterWindow a b n p →
        diskLaw p {x | diskCode x.1 x.2 ∈
          BadRoot (fun red => G red ell) K (D * Real.log (C * S03.B n)) (C * S03.B n)} ≤ ENNReal.ofReal (3 * η) := by
  obtain ⟨C₀, hC₀, hcross⟩ := cross_bound hP.1 ha hab hη
  have hbC : b < max C₀ 1 := hC₀.trans_le (le_max_left _ _)
  choose K hK hlong using fun red => disk_trunks hE hP.2.1 (hG red) (hR red) (hS red) (hB red) ha hab hbC hD hη
  refine ⟨max C₀ 1, hbC, le_max_right _ _, K, hK, ?_⟩
  filter_upwards [hcross _ (le_max_left _ _), hlong true, hlong false] with n h1 h2 h3 ell p hp
  set P := max C₀ 1 * S03.B n
  have e : {x : S03.Disk p × (ℕ → Bool) | diskCode x.1 x.2 ∈ BadRoot (fun red => G red ell) K (D * Real.log P) P} =
      ({x | diskCode x.1 x.2 ∈ CrossCode P} ∪ {x | diskCode x.1 x.2 ∈ OffCode P}) ∪
        (LongTrunk (G true ell) (K true) (D * Real.log P) P p ∪
          LongTrunk (G false ell) (K false) (D * Real.log P) P p) := rfl
  rw [e]
  calc _ ≤ (ENNReal.ofReal η + 0) + (ENNReal.ofReal η + ENNReal.ofReal η) :=
        (measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (h1 p hp) (off_null P hp.1).le))
          ((measure_union_le _ _).trans (add_le_add (h2 ell p hp) (h3 ell p hp))))
    _ = _ := by
        rw [add_zero, ← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add hη.le (by linarith)]
        congr 1; ring

/-- A smaller window of central loops is contained in a larger one. -/
theorem flags_mono {n m m' : ℕ} (h : m ≤ m') (c : ST1.F (ST4.size n))
    (hm : P1259.centralFlags c m' = []) : P1259.centralFlags c m = [] := by
  simp only [P1259.centralFlags, Finset.toList_eq_nil, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies] at hm ⊢
  exact fun t ht => hm ⟨ht.1, P1259.window_mono h ht.2.1, P1259.window_mono h ht.2.2⟩

/-- **Repaired `P508.Gap5`**, for any two drawings of the disks which carry the original sphere. -/
theorem trunks_of_drawings (hcen : P1259.CentralExists) (hL : S19.L10_7) (hP : S19.P10_6)
    (hE : I01.E9_13_actual) (hU : I01.U9_6c) {G : Bool → ℝ → Geometry}
    (hG : ∀ red ell, Drawing (G red ell)) (hR : ∀ red, RecurrenceFor (G red))
    (hS : ∀ red, SameBad (G red)) (hB : ∀ red, BadTimeFor (G red 1)) {D₀ : ℝ} (hD₀ : 0 < D₀) (hC : Carries G D₀) :
    ∃ β > 0, ∀ η > 0, ∃ C > 0, ∀ᶠ n in atTop,
      finiteLaw n (sphereFailure n β C) ≤ ENNReal.ofReal η := by
  refine ⟨1/16, by norm_num, fun η hη => ?_⟩
  obtain ⟨m₀, hm₀⟩ := hcen (η/4) (by positivity)
  set m := m₀ + 1 with hm
  have hm1 : (1:ℝ) ≤ m := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m₀]
  have ha : 0 < 1 / ((m:ℝ)+1) := by positivity
  have hab : 1 / ((m:ℝ)+1) < (m:ℝ)+1 :=
    ((div_lt_one (by linarith)).2 (by linarith)).trans (by linarith)
  obtain ⟨R, hR0, htrans⟩ := code_cut_transfer hL ha hab
  obtain ⟨A₀, hA₀, hdeg⟩ := hL.2.2
  set D := D₀ * (3 * A₀ + 1) with hDdef
  have hD : 0 < D := by positivity
  obtain ⟨C, -, hC1, K, hK, hbad⟩ := badRoot_bound hE hP hG hR hS hB ha hab.le hD
    (η := η / (12 * R)) (by positivity)
  obtain ⟨K₁, hK₁, hscale⟩ := scale_const hU hC1
  have hKt := hK true
  have hKf := hK false
  refine ⟨(K true + K false) * K₁ + 1, by positivity, ?_⟩
  have := P502.seedsLaw_probability
  filter_upwards [hm₀, (tendsto_add_atTop_nat 1).eventually htrans,
    (tendsto_add_atTop_nat 1).eventually hbad, hscale, log_unit, log_small hE D,
    unit_tendsto.eventually_ge_atTop (Real.exp 1),
    hdeg.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (show 0 < η/4 by positivity)))]
    with n hm₀ htrans hbad hscale hlog hsmall hBe hdeg
  set B := S03.B (n+1)
  have hB0 : 0 < B := (Real.exp_pos 1).trans_le hBe
  have hlB : 1 ≤ Real.log B := (Real.le_log_iff_exp_le hB0).2 hBe
  have hlC : Real.log B ≤ Real.log (C*B) :=
    Real.log_le_log hB0 (le_mul_of_one_le_left hB0.le hC1)
  set L := max 1 (A₀ * Real.log (n + 1 : ℝ)) with hLdef
  set S := BadRoot (fun red => G red (14 * L)) K (D * Real.log (C * B)) (C * B) with hSdef
  set N : Set (ST1.Sample (ST4.size n)) :=
    {y | ¬ DegreeBound y.1 (A₀ * Real.log (n + 1 : ℝ))} with hN
  have hsub : sphereFailure n (1/16) ((K true + K false) * K₁ + 1) ⊆
      (({y | P1259.centralFlags y.1 m₀ = []} ×ˢ univ) ∪ (N ×ˢ univ)) ∪
      ({x | P1259.centralFlags x.1.1 m ≠ [] ∧ rootCode true x.1.1 x.2 ∈ S} ∪
        {x | P1259.centralFlags x.1.1 m ≠ [] ∧ rootCode false x.1.1 x.2 ∈ S}) := by
    intro x hx
    by_contra hc
    simp only [mem_union, mem_prod, mem_univ, and_true, not_or, mem_ofPred_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
    have hfl : P1259.centralFlags x.1.1 m ≠ [] := fun h => h1 (flags_mono (by omega) _ h)
    have h2 : DegreeBound x.1.1 (A₀ * Real.log (n + 1 : ℝ)) := by
      by_contra h; exact h2 h
    have hgood : ∀ j, rootCode j x.1.1 x.2 ∉ S := by
      rintro (_ | _) h
      · exact h4 ⟨hfl, h⟩
      · exact h3 ⟨hfl, h⟩
    have hdL : DegreeBound x.1.1 L := fun a =>
      ⟨(h2 a).1.trans (le_max_right _ _), (h2 a).2.trans (le_max_right _ _)⟩
    have hLB : D₀ * L ≤ D * Real.log B := by
      have : L ≤ (3 * A₀ + 1) * Real.log B := by
        refine max_le (by nlinarith) ?_
        nlinarith [mul_le_mul_of_nonneg_left hlog hA₀.le]
      rw [hDdef, mul_assoc]; exact mul_le_mul_of_nonneg_left this hD₀.le
    obtain ⟨i, u, hu, v, hv, hlong⟩ := hx
    have el : (P1259.sphereTrunks x).length = (P1259.sphereBalancedCodes x).length :=
      List.length_map _
    have hi : i.val < (P1259.sphereBalancedCodes x).length := el ▸ i.isLt
    set z := (P1259.sphereBalancedCodes x)[i.val] with hz
    have et : (P1259.sphereTrunks x)[i] = originalTrunk x.1 z := by
      change (P1259.sphereTrunks x)[i.val] = _
      simp only [P1259.sphereTrunks, List.getElem_map, hz]
    rw [et] at hu hv hlong
    -- a larger logarithmic allowance only enlarges the bad set
    have hgood' : ∀ j, rootCode j x.1.1 x.2 ∉ BadRoot (fun red => G red (14 * L)) K (D * Real.log B) (C * B) := by
      intro j h
      apply hgood j
      rcases h with h | h
      · exact Or.inl h
      · refine Or.inr (h.imp ?_ ?_) <;>
        · rintro ⟨k, a, q, y, e1, e2, e3, e4⟩
          exact ⟨k, a, q, y, e1, e2, e3.mono (mul_le_mul_of_nonneg_left hlC hD.le), e4⟩
    obtain ⟨red, k, hk, hd⟩ := good_sample hC x (le_max_left _ _) hdL hLB
      (show 0 < C * B by positivity) hgood' (List.getElem_mem hi) hu hv
    have hq : 0 < z.1.perimeter := hk.1
    have hband : (originalTrunk x.1 z).band = ⌊Real.log (B / z.1.perimeter)⌋₊ := rfl
    have hkb := band_shift hB0 hC1 hk
    set X := Real.exp (-(⌊Real.log (B / z.1.perimeter)⌋₊ : ℝ)/16) with hX
    have hX0 : 0 < X := Real.exp_pos _
    have hkX : Real.exp (-(k:ℝ)/16) ≤ X := by
      apply Real.exp_le_exp.2
      have : (⌊Real.log (B / z.1.perimeter)⌋₊ : ℝ) ≤ k := by exact_mod_cast hkb
      linarith
    have hb0 : 0 ≤ b n := (S18.A_pos ..).le
    have hsc : 0 ≤ S18.scale A (C*B) := (S18.A_pos ..).le
    have hKr : K red ≤ K true + K false := by cases red <;> linarith
    have h5 : K red * S18.scale A (C*B) * Real.exp (-(k:ℝ)/16) ≤
        (K true + K false) * (K₁ * b n) * X := by gcongr
    have h6 := hsmall _ hq
    rw [hband, show -(1/16:ℝ) * (⌊Real.log (B / z.1.perimeter)⌋₊ : ℝ) =
      -(⌊Real.log (B / z.1.perimeter)⌋₊ : ℝ)/16 by ring] at hlong
    refine absurd (hlong.trans_le hd) (not_lt.2 ?_)
    calc _ ≤ (K true + K false) * (K₁ * b n) * X + b n * X := add_le_add h5 h6
      _ = _ := by ring
  have hr : ∀ j, finiteLaw n {x | P1259.centralFlags x.1.1 m ≠ [] ∧ rootCode j x.1.1 x.2 ∈ S} ≤
      ENNReal.ofReal (η/4) := fun j => by
    refine (code_root_bound S j m).trans ((htrans S j _ (hbad (14 * L))).trans ?_)
    rw [← ENNReal.ofReal_mul hR0.le]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq; field_simp; norm_num
  have h0 : finiteLaw n ({y | P1259.centralFlags y.1 m₀ = []} ×ˢ univ) ≤ ENNReal.ofReal (η/4) := by
    rw [finiteLaw, Measure.prod_prod, measure_univ, mul_one]; exact hm₀
  have h1 : finiteLaw n (N ×ˢ univ) ≤ ENNReal.ofReal (η/4) := by
    rw [finiteLaw, Measure.prod_prod, measure_univ, mul_one]
    have e : ST1.sampleMeasure (ST4.size n) N = ST1.FiniteModel.finiteModelMeasure (ST4.size n)
        {c | ¬ DegreeBound c (A₀ * Real.log (n + 1 : ℝ))} := by
      rw [← P266.sampleMeasure_fst, Measure.map_apply P266.measurable_class
        MeasurableSpace.measurableSet_top]
      rfl
    rw [e]; exact hdeg.le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add h0 h1))
    ((measure_union_le _ _).trans (add_le_add (hr true) (hr false)))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal; linarith

#print axioms trunks_of_drawings
end CriticalFK.P1257
