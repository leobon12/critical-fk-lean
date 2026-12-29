import CriticalFK.P1142Mix
import CriticalFK.P1142Rec

/-! P1142: at a fixed point the mean given the union and both records has a version which is
measurable for the two records alone. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H)
open LQGMetric (DistOn TestOn)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P1142
open P25 P25.Disc

theorem meas_free {Ω : Type} [MeasurableSpace Ω] {C : Ω → Set ℂ}
    (hC : Measurable[_, hittingSigma] C) (hCc : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω)) (z : ℂ) :
    MeasurableSet {ω | z ∈ H \ C ω} := by
  have e : {ω | z ∈ H \ C ω} = ⋃ n : ℕ, {ω | Fr (2 * dn n) (C ω) z} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · exact fun h => (dn_lim.eventually (eventually_Fr (hCc ω).2 h)).exists
    · rintro ⟨n, hn⟩
      exact hn.sub (dn_pos n) (mem_closedBall_self (dn_pos n).le)
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_Fr' hC (fun ω => (hCc ω).1) _).preimage measurable_prodMk_right

theorem slice_meas {Ω : Type} [MeasurableSpace Ω] {f : Ω × ℂ → ℝ} (hf : Measurable f) (ω : Ω) :
    Measurable fun y => f (ω, y) := hf.comp measurable_prodMk_left

theorem cancel {x a b c m : ℝ≥0∞} (hm : m ≠ 0) (hm' : m ≠ ⊤) (h : x * m ≤ a * m + b * c) :
    x ≤ a + b * (m⁻¹ * c) := by
  calc x = x * m * m⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hm hm', mul_one]
    _ ≤ (a * m + b * c) * m⁻¹ := mul_le_mul_left h _
    _ = a * (m * m⁻¹) + b * (m⁻¹ * c) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hm hm', mul_one]

theorem kap_small {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal (48 ^ 2) * (2 * kap t t⁻¹) ≤ ε := by
  set K : ℝ := 4 + 4 * Real.exp (Real.log 48 / 2) with hK
  have hl : Tendsto (fun n => ENNReal.ofReal (48 ^ 2 * (2 * (K * dn n)))) atTop (𝓝 0) := by
    have := ((((tendsto_nhdsWithin_iff.1 dn_lim).1.const_mul K).const_mul 2).const_mul (48 ^ 2))
    simpa using ENNReal.tendsto_ofReal this
  obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  have hd := dn_pos n
  refine ⟨dn n, hd, le_trans (le_of_eq ?_) hn.le⟩
  rw [kap, inv_inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; rw [hK]; ring

variable {Ω : Type} {𝒢 𝒢' 𝒥 ℋ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h gA gB gC : Ω → DistOn upperHalfPlaneOpens} {A B : Ω → Set ℂ}
  {vA vB vC : Ω → ℂ → ℝ}

/-- Events which almost surely stop to happen have small probability. -/
theorem late_small {N : ℕ → Set Ω} (hN : ∀ k, MeasurableSet (N k))
    (h : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ N k) : Tendsto (fun k => P (N k)) atTop (𝓝 0) := by
  have h1 := tendstoInMeasure_of_tendsto_ae (μ := P) (f := fun k => (N k).indicator fun _ => (1 : ℝ))
    (g := fun _ => 0) (fun k => (measurable_const.indicator (hN k)).aestronglyMeasurable) (by
      filter_upwards [h] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with k hk
      rw [indicator_of_notMem hk])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 1 one_pos)
    (fun _ => zero_le) fun k => measure_mono fun ω hω => ?_
  show (1 : ℝ≥0∞) ≤ edist ((N k).indicator (fun _ => (1 : ℝ)) ω) 0
  rw [indicator_of_mem hω, edist_dist, dist_zero_right, norm_one, ENNReal.ofReal_one]

/-- The normalized error of the two sides. -/
def JJ (t : ℝ) (k : ℕ) (z : ℂ) (S S' : Set ℂ) (g g' gu : DistOn upperHalfPlaneOpens) : ℝ≥0∞ :=
  (mass (ball 0 (rn k)))⁻¹ * (I t t⁻¹ (rn k) S (S ∪ S') z g gu + I t t⁻¹ (rn k) S' (S ∪ S') z g' gu)

theorem point_JJ {S₁ S₂ : Set ℂ} (h1 : IsOpen (H \ S₁)) (h2 : IsOpen (H \ S₂))
    (hC : IsOpen (H \ (S₁ ∪ S₂))) {z : ℂ} (hz : z ∈ H \ (S₁ ∪ S₂))
    (s1 : IsSimplyConnected (connectedComponentIn (H \ S₁) z))
    (s2 : IsSimplyConnected (connectedComponentIn (H \ S₂) z))
    (s3 : IsSimplyConnected (connectedComponentIn (H \ (S₁ ∪ S₂)) z))
    {g₁ g₂ g : DistOn upperHalfPlaneOpens} {v₁ v₂ v : ℂ → ℝ}
    (hv₁ : InnerProductSpace.HarmonicOnNhd v₁ (H \ S₁))
    (hT₁ : ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ S₁ → g₁ φ = ∫ x, v₁ x * φ x)
    (hv₂ : InnerProductSpace.HarmonicOnNhd v₂ (H \ S₂))
    (hT₂ : ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ S₂ → g₂ φ = ∫ x, v₂ x * φ x)
    (hv : InnerProductSpace.HarmonicOnNhd v (H \ (S₁ ∪ S₂)))
    (hT : ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ (S₁ ∪ S₂) → g φ = ∫ x, v x * φ x)
    (hQ : Measurable fun y => Q S₁ (S₁ ∪ S₂) g₁ g₂ y) {t e : ℝ} (ht : 0 < t) (he : 0 < e) :
    ∀ᶠ k in atTop, ENNReal.ofReal |v z - Rk (rn k) S₁ (S₁ ∪ S₂) g₁ g₂ z| ≤
      ENNReal.ofReal e + ENNReal.ofReal (48 ^ 2) * JJ t k z S₁ S₂ g₁ g₂ g := by
  obtain ⟨R, hR, hR2⟩ := point_close h1 h2 hC hz s1 s2 s3 hv₁ hT₁ hv₂ hT₂ hv hT hQ ht
    (inv_pos.2 ht) he
  filter_upwards [rn_ev hR] with k hk
  unfold JJ
  exact cancel (mass_pos (rn_pos k) (rn_lt k)) (mass_lt_top (rn_lt k)).ne
    (hR2 (rn k) hk (rn_pos k) (rn_lt k))

theorem JJ_meas (hA : LSet 𝒢 P h A gA vA) (hB : LSet 𝒢' P h B gB vB)
    (hC : LSet ℋ P h (fun ω => A ω ∪ B ω) gC vC) (t : ℝ) (k : ℕ) (z : ℂ) :
    Measurable fun ω => JJ t k z (A ω) (B ω) (gA ω) (gB ω) (gC ω) :=
  ((measurable_I hA hC t t⁻¹ (rn k) z).add (measurable_I hB hC t t⁻¹ (rn k) z)).const_mul _

theorem JJ_int (hh : Measurable h) (hA : LSet 𝒢 P h A gA vA) (hB : LSet 𝒢' P h B gB vB)
    (hC : LSet ℋ P h (fun ω => A ω ∪ B ω) gC vC) (h1 : 𝒢 ≤ ℋ) (h2 : 𝒢' ≤ ℋ) {t : ℝ}
    (ht : 0 < t) (k : ℕ) (z : ℂ) :
    ∫⁻ ω, JJ t k z (A ω) (B ω) (gA ω) (gB ω) (gC ω) ∂P ≤ 2 * kap t t⁻¹ := by
  have hm := mass_pos (rn_pos k) (rn_lt k)
  have hm' : mass (ball 0 (rn k)) ≠ ⊤ := (mass_lt_top (rn_lt k)).ne
  unfold JJ
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hm),
    lintegral_add_left (measurable_I hA hC t t⁻¹ (rn k) z)]
  calc _ ≤ (mass (ball 0 (rn k)))⁻¹ * (kap t t⁻¹ * mass (ball 0 (rn k)) +
        kap t t⁻¹ * mass (ball 0 (rn k))) :=
        mul_le_mul_right (add_le_add (side_bound hh hA hC h1 ht t⁻¹ (rn_lt k) z)
          (side_bound hh hB hC h2 ht t⁻¹ (rn_lt k) z)) _
    _ = 2 * kap t t⁻¹ * ((mass (ball 0 (rn k)))⁻¹ * mass (ball 0 (rn k))) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hm hm', mul_one]

omit [IsProbabilityMeasure P] in
theorem Q_slice (hA : LSet 𝒢 P h A gA vA) (hB : LSet 𝒢' P h B gB vB)
    (hC : LSet ℋ P h (fun ω => A ω ∪ B ω) gC vC) (ω : Ω) :
    Measurable fun y => Q (A ω) (A ω ∪ B ω) (gA ω) (gB ω) y := by
  have a1 : Measurable[_, hittingSigma] A := hA.meas.mono hA.le le_rfl
  have c1 : Measurable[_, hittingSigma] fun ω => A ω ∪ B ω := hC.meas.mono hC.le le_rfl
  have a2 : Measurable gA := hA.gm.mono hA.le le_rfl
  have b2 : Measurable gB := hB.gm.mono hB.le le_rfl
  exact slice_meas (measurable_Q a1 hA.rel c1 hC.rel a2 b2) ω

omit [IsProbabilityMeasure P] in
theorem ev_close (hA : LSet 𝒢 P h A gA vA) (hB : LSet 𝒢' P h B gB vB)
    (hC : LSet ℋ P h (fun ω => A ω ∪ B ω) gC vC) {t e : ℝ} (ht : 0 < t) (he : 0 < e) (z : ℂ) :
    ∀ᵐ ω ∂P, z ∈ H \ (A ω ∪ B ω) → ∀ᶠ k in atTop,
      ENNReal.ofReal |vC ω z - Rk (rn k) (A ω) (A ω ∪ B ω) (gA ω) (gB ω) z| ≤
        ENNReal.ofReal e +
          ENNReal.ofReal (48 ^ 2) * JJ t k z (A ω) (B ω) (gA ω) (gB ω) (gC ω) := by
  filter_upwards [hA.harm, hA.eq, hA.cells, hB.harm, hB.eq, hB.cells, hC.harm, hC.eq, hC.cells]
    with ω a1 a2 a3 b1 b2 b3 c1 c2 c3 hz
  exact point_JJ (hA.rel ω).2 (hB.rel ω).2 (hC.rel ω).2 hz
    (a3 z ⟨hz.1, fun h => hz.2 (Or.inl h)⟩) (b3 z ⟨hz.1, fun h => hz.2 (Or.inr h)⟩)
    (c3 z hz) a1 a2 b1 b2 c1 c2 (Q_slice hA hB hC ω) ht he

/-- The probabilistic frame: an error with small mean, up to a small constant. -/
theorem Rec.of_error (hJ : 𝒥 ≤ mΩ) {Y : Ω → ℝ} (hY : Measurable Y) {R : ℕ → Ω → ℝ}
    (hR : ∀ k, Measurable[𝒥] (R k))
    (h : ∀ (a : ℝ≥0∞) (e : ℝ), 0 < a → 0 < e → ∃ J : ℕ → Ω → ℝ≥0∞, (∀ k, Measurable (J k)) ∧
      (∀ k, ∫⁻ ω, J k ω ∂P ≤ a) ∧
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ENNReal.ofReal |Y ω - R k ω| ≤ ENNReal.ofReal e + J k ω) :
    Rec 𝒥 P Y := by
  refine Rec.approx fun ε hε hεt => ?_
  have he2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have he2t : ε / 2 ≠ ⊤ := (ENNReal.half_lt_self hε.ne' hεt).ne_top
  set e : ℝ := (ε / 2).toReal / 2 with he
  have he0 : 0 < e := half_pos (ENNReal.toReal_pos he2.ne' he2t)
  have hee : ENNReal.ofReal e < ε / 2 := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal he0.le he2t, he]
    exact half_lt_self (ENNReal.toReal_pos he2.ne' he2t)
  obtain ⟨J, mJ, iJ, hev⟩ := h (ε / 2 * (ε / 2)) e (ENNReal.mul_pos he2.ne' he2.ne') he0
  set N : ℕ → Set Ω := fun k => {ω | ENNReal.ofReal e + J k ω < ENNReal.ofReal |Y ω - R k ω|}
    with hN
  have mN : ∀ k, MeasurableSet (N k) := fun k =>
    measurableSet_lt ((mJ k).const_add _) (ENNReal.measurable_ofReal.comp
      (measurable_norm.comp (hY.sub ((hR k).mono hJ le_rfl))))
  have hev' : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ N k :=
    hev.mono fun ω h => h.mono fun k hk => not_lt.2 hk
  obtain ⟨k, hk1⟩ := ((late_small mN hev').eventually (gt_mem_nhds he2)).exists
  refine ⟨R k, Rec.of_meas (hR k), ?_⟩
  have hsub : {ω | ε ≤ ENNReal.ofReal |Y ω - R k ω|} ⊆ N k ∪ {ω | ε / 2 ≤ J k ω} := by
    intro ω hω
    by_contra hc
    rw [mem_union, not_or] at hc
    have c1 : ENNReal.ofReal |Y ω - R k ω| ≤ ENNReal.ofReal e + J k ω := not_lt.1 hc.1
    have c2 : J k ω < ε / 2 := not_le.1 hc.2
    have := (show ε ≤ _ from hω).trans_lt (c1.trans_lt (ENNReal.add_lt_add hee c2))
    rw [ENNReal.add_halves] at this
    exact lt_irrefl _ this
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hk1.le
        ((meas_ge_le_lintegral_div (mJ k).aemeasurable he2.ne' he2t).trans
          (ENNReal.div_le_of_le_mul (iJ k)))
    _ = ε := ENNReal.add_halves ε

omit [IsProbabilityMeasure P] in
/-- The mean at a point, off the union, agrees with a measurable function. -/
theorem point_meas (hC : LSet ℋ P h (fun ω => A ω ∪ B ω) gC vC) (z : ℂ) :
    ∃ Y : Ω → ℝ, Measurable Y ∧
      {ω | z ∈ H \ (A ω ∪ B ω)}.indicator (fun ω => vC ω z) =ᵐ[P] Y := by
  have mV : Measurable fun ω => limUnder atTop fun n => pt (dn n) (dn_pos n) (gC ω) z :=
    lim_meas fun n =>
      (measurable_pt (hC.gm.mono hC.le le_rfl) (dn_pos n)).comp measurable_prodMk_right
  refine ⟨_, mV.indicator (meas_free (hC.meas.mono hC.le le_rfl) hC.rel z), ?_⟩
  filter_upwards [hC.harm, hC.eq] with ω c1 c2
  by_cases hω : ω ∈ {ω | z ∈ H \ (A ω ∪ B ω)}
  · rw [indicator_of_mem hω, indicator_of_mem hω]
    refine (Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)).symm
    filter_upwards [dn_lim.eventually (eventually_Fr (hC.rel ω).2 hω)] with n hn
    exact (pt_eq (hC.rel ω).2 c1 c2 (dn_pos n) hn).symm
  · rw [indicator_of_notMem hω, indicator_of_notMem hω]

theorem rec_point (hh : Measurable h) (hA : LSet 𝒢 P h A gA vA) (hB : LSet 𝒢' P h B gB vB)
    (hC : LSet ℋ P h (fun ω => A ω ∪ B ω) gC vC) (h1 : 𝒢 ≤ 𝒥) (h2 : 𝒢' ≤ 𝒥) (h3 : 𝒥 ≤ ℋ)
    (z : ℂ) :
    Rec 𝒥 P ({ω | z ∈ H \ (A ω ∪ B ω)}.indicator fun ω => vC ω z) := by
  have hJ : 𝒥 ≤ mΩ := h3.trans hC.le
  have aJ : Measurable[𝒥, hittingSigma] A := hA.meas.mono h1 le_rfl
  have bJ : Measurable[𝒥, hittingSigma] B := hB.meas.mono h2 le_rfl
  have cJ : Measurable[𝒥, hittingSigma] fun ω => A ω ∪ B ω :=
    @measurable_union_hitting Ω 𝒥 A B aJ bJ
  have hEJ : MeasurableSet[𝒥] {ω | z ∈ H \ (A ω ∪ B ω)} := @meas_free Ω 𝒥 _ cJ hC.rel z
  obtain ⟨Y, hY, eY⟩ := point_meas hC z
  refine Rec.congr (Rec.of_error hJ hY (R := fun k => {ω | z ∈ H \ (A ω ∪ B ω)}.indicator
    fun ω => Rk (rn k) (A ω) (A ω ∪ B ω) (gA ω) (gB ω) z) (fun k => ?_) ?_) eY
  · exact @ind_meas Ω 𝒥 _ (@measurable_Rk Ω 𝒥 A _ gA gB aJ hA.rel cJ hC.rel
      (hA.gm.mono h1 le_rfl) (hB.gm.mono h2 le_rfl) (rn k) z) _ hEJ
  · intro a e ha he
    obtain ⟨t, ht, hk⟩ := kap_small ha
    refine ⟨fun k ω => ENNReal.ofReal (48 ^ 2) * JJ t k z (A ω) (B ω) (gA ω) (gB ω) (gC ω),
      fun k => (JJ_meas hA hB hC t k z).const_mul _, fun k => ?_, ?_⟩
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (mul_le_mul_right (JJ_int hh hA hB hC (h1.trans h3) (h2.trans h3) ht k z) _).trans hk
    · filter_upwards [ev_close hA hB hC ht he z, eY] with ω hcl d
      by_cases hz : ω ∈ {ω | z ∈ H \ (A ω ∪ B ω)}
      · filter_upwards [hcl hz] with k hk
        rw [← d, indicator_of_mem hz, indicator_of_mem hz]
        exact hk
      · refine Eventually.of_forall fun k => ?_
        rw [← d, indicator_of_notMem hz, indicator_of_notMem hz, sub_self, abs_zero,
          ENNReal.ofReal_zero]
        exact zero_le

end CriticalFK.P1142
