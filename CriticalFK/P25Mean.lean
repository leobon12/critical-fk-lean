import CriticalFK.P25SideBound

/-! P25: the mean given the union of two local sets has the bounds of the two single means. -/
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H greenH zeroGFFTestCov)
open LQGMetric (DistOn TestOn IsZeroBoundaryGFF measurable_distOn_apply)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P25
open Disc
universe u

/-- The nearest boundary point of a cell of the union lies on one of the two sets. -/
theorem cov_dist {A B : Set ℂ} (hC : IsOpen (H \ (A ∪ B))) {z y : ℂ}
    (hy : y ∈ connectedComponentIn (H \ (A ∪ B)) z) :
    infDist y (connectedComponentIn (H \ A) z)ᶜ ≤ infDist y (connectedComponentIn (H \ (A ∪ B)) z)ᶜ ∨
    infDist y (connectedComponentIn (H \ B) z)ᶜ ≤
      infDist y (connectedComponentIn (H \ (A ∪ B)) z)ᶜ := by
  set O := connectedComponentIn (H \ (A ∪ B)) z with hO
  have hOo : IsOpen O := hC.connectedComponentIn
  have hOs : O ⊆ H \ (A ∪ B) := connectedComponentIn_subset _ _
  have hne : (Oᶜ).Nonempty := ⟨0, fun h => lt_irrefl (0 : ℝ) (hOs h).1⟩
  obtain ⟨p, hp, hd⟩ := hOo.isClosed_compl.exists_infDist_eq_dist hne y
  have hr : dist y p ≠ 0 := fun h => hp (dist_eq_zero.1 h ▸ hy)
  have hb : ball y (dist y p) ⊆ O := fun w hw => by
    by_contra hc
    have := infDist_le_dist_of_mem (x := y) (show w ∈ Oᶜ from hc)
    rw [hd, dist_comm y w] at this
    exact absurd hw (by rw [mem_ball]; exact not_lt.2 this)
  have hpn : p ∉ H \ (A ∪ B) := fun hpH => hp (by
    have h1 : IsPreconnected (insert p (ball y (dist y p))) :=
      (convex_ball y (dist y p)).isPreconnected.subset_closure (subset_insert _ _)
        (insert_subset (by rw [closure_ball y hr, mem_closedBall, dist_comm]) subset_closure)
    rw [hO, connectedComponentIn_eq hy]
    exact h1.subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_ball_self (lt_of_le_of_ne dist_nonneg hr.symm)))
      (insert_subset hpH (hb.trans hOs)) (mem_insert _ _))
  have key : p ∉ H \ A ∨ p ∉ H \ B := by
    by_contra hc
    push Not at hc
    exact hpn ⟨hc.1.1, fun h => h.elim hc.1.2 hc.2.2⟩
  rw [hd]
  exact key.imp (fun h => infDist_le_dist_of_mem fun k => h (connectedComponentIn_subset _ _ k))
    fun h => infDist_le_dist_of_mem fun k => h (connectedComponentIn_subset _ _ k)

theorem mass_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) : mass (ball 0 ρ) ≠ 0 := by
  intro h
  have h1 : volume (ball (0 : ℂ) ρ) ≤ mass (ball 0 ρ) := by
    rw [← setLIntegral_one]
    refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
    have hx1 : ‖x‖ < ρ := by simpa using hx
    have h0 := norm_nonneg x
    have : (1 : ℝ) ≤ wt ‖x‖ := by
      rw [wt]; exact (one_le_inv₀ (by nlinarith)).2 (by nlinarith)
    simpa using ENNReal.ofReal_le_ofReal this
  exact (measure_ball_pos volume (0 : ℂ) hρ).ne' (le_zero_iff.1 (h ▸ h1))

variable {Ω : Type u} {𝒢 𝒢' 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h gA gB gC : Ω → DistOn upperHalfPlaneOpens} {A B : Ω → Set ℂ}
  {vA vB vC : Ω → ℂ → ℝ}

/-- The averaged error over the weighted disc of radius `ρ`. -/
def I (η T ρ : ℝ) (S C : Set ℂ) (z : ℂ) (gA gC : DistOn upperHalfPlaneOpens) : ℝ≥0∞ :=
  ∫⁻ y, W ρ S z y * errL η T S C gA gC y

theorem measurable_I (hA : LSet 𝒢 P h A gA vA) {C : Ω → Set ℂ} (hC : LSet 𝒥 P h C gC vC)
    (η T ρ : ℝ) (z : ℂ) : Measurable fun ω => I η T ρ (A ω) (C ω) z (gA ω) (gC ω) := by
  have mA : Measurable[mΩ, hittingSigma] A := hA.meas.mono hA.le le_rfl
  have mC : Measurable[mΩ, hittingSigma] C := hC.meas.mono hC.le le_rfl
  have mgA : Measurable gA := hA.gm.mono hA.le le_rfl
  have mgC : Measurable gC := hC.gm.mono hC.le le_rfl
  have : Measurable fun p : Ω × ℂ => W ρ (A p.1) z p.2 *
      errL η T (A p.1) (C p.1) (gA p.1) (gC p.1) p.2 :=
    (measurable_W mA hA.rel ρ z).mul (Measurable.liminf fun n =>
      measurable_err mA hA.rel mC hC.rel mgA mgC (dn_pos n) η T)
  exact this.lintegral_prod_right'

/-- One sample point. -/
theorem point_bound {S₁ S₂ : Set ℂ} (h1 : IsOpen (H \ S₁)) (h2 : IsOpen (H \ S₂))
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
    {σ b : ℝ} (hσ : |σ| = 1) (b1 : ∀ y ∈ H \ S₁, σ * v₁ y ≤ b) (b2 : ∀ y ∈ H \ S₂, σ * v₂ y ≤ b)
    {η T ε : ℝ} (hη : 0 < η) (hT0 : 0 < T) (hε : 0 < ε) :
    ∃ R < 1, ∀ ρ, R < ρ → ρ < 1 →
      ENNReal.ofReal (σ * v z - b) * mass (ball 0 ρ) ≤ ENNReal.ofReal ε * mass (ball 0 ρ) +
        ENNReal.ofReal (48 ^ 2) * (I η T ρ S₁ (S₁ ∪ S₂) z g₁ g + I η T ρ S₂ (S₁ ∪ S₂) z g₂ g) := by
  have u1 : H \ (S₁ ∪ S₂) ⊆ H \ S₁ := sdiff_subset_sdiff_right subset_union_left
  have u2 : H \ (S₁ ∪ S₂) ⊆ H \ S₂ := sdiff_subset_sdiff_right subset_union_right
  obtain ⟨φ, f, hO⟩ := cell_of hC hz s3
  obtain ⟨φ₁, f₁, hA⟩ := cell_of h1 (u1 hz) s1
  obtain ⟨φ₂, f₂, hB⟩ := cell_of h2 (u2 hz) s2
  have hOs : connectedComponentIn (H \ (S₁ ∪ S₂)) z ⊆ H \ (S₁ ∪ S₂) :=
    connectedComponentIn_subset _ _
  have hu : InnerProductSpace.HarmonicOnNhd (fun x => σ * v x)
      (connectedComponentIn (H \ (S₁ ∪ S₂)) z) := fun x hx => by
    have := (hv x (hOs hx)).const_smul (c := σ)
    exact this
  have ab : ∀ {w : ℂ → ℝ} {y : ℂ}, σ * w y ≤ b → σ * v y - b ≤ |v y - w y| := fun {w y} hw =>
    calc _ ≤ σ * (v y - w y) := by rw [mul_sub]; linarith
      _ ≤ |σ * (v y - w y)| := le_abs_self _
      _ = _ := by rw [abs_mul, hσ, one_mul]
  obtain ⟨R, hR, hR2⟩ := two_sides hO hA hB (connectedComponentIn_mono z u1)
    (connectedComponentIn_mono z u2) (fun y hy => cov_dist hC hy) hu
    (wA := fun y => v y - v₁ y) (wB := fun y => v y - v₂ y)
    (fun y hy => ab (b1 y (u1 (hOs hy)))) (fun y hy => ab (b2 y (u2 (hOs hy))))
    (η := 1 - Real.exp (-η ^ 2)) (by
      have : Real.exp (-η ^ 2) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_lt_zero.2 (pow_pos hη 2))
      linarith) hT0 hε
  refine ⟨R, hR, fun ρ h3 h4 => (hR2 ρ h3 h4).trans ?_⟩
  have hae : ∀ᵐ y : ℂ, y ≠ z := by rw [ae_iff]; simp
  refine add_le_add le_rfl (mul_le_mul_right (add_le_add ?_ ?_) _)
  · refine lintegral_mono_ae ?_
    filter_upwards [hae] with y hy
    rw [W_eq h1 rfl hA h4 hy]
    exact mul_le_mul_right (part_le h1 hC subset_union_left hO hA hv₁ hT₁ hv hT y) _
  · refine lintegral_mono_ae ?_
    filter_upwards [hae] with y hy
    rw [W_eq h2 rfl hB h4 hy]
    exact mul_le_mul_right (part_le h2 hC subset_union_right hO hB hv₂ hT₂ hv hT y) _

/-- The radii. -/
def rn (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)
theorem rn_pos (k : ℕ) : 0 < rn k := by
  rw [rn, sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
theorem rn_lt (k : ℕ) : rn k < 1 := by
  rw [rn]; have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  linarith
theorem rn_ev {R : ℝ} (hR : R < 1) : ∀ᶠ k in atTop, R < rn k := by
  have : Tendsto rn atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at h2
    refine h2.congr fun k => ?_
    simp [rn]
  exact this.eventually (lt_mem_nhds hR)

theorem mean_le (hh : Measurable h) (hA : LSet 𝒢 P h A gA vA) (hB : LSet 𝒢' P h B gB vB)
    (hC : LSet 𝒥 P h (fun ω => A ω ∪ B ω) gC vC) (h1 : 𝒢 ≤ 𝒥) (h2 : 𝒢' ≤ 𝒥)
    {σ b : ℝ} (hσ : |σ| = 1) (bA : ∀ᵐ ω ∂P, ∀ y ∈ H \ A ω, σ * vA ω y ≤ b)
    (bB : ∀ᵐ ω ∂P, ∀ y ∈ H \ B ω, σ * vB ω y ≤ b) (z : ℂ) :
    ∀ᵐ ω ∂P, z ∈ H \ (A ω ∪ B ω) → σ * vC ω z ≤ b := by
  have hG : ∀ t : ℝ, 0 < t → ∃ G : Ω → ℝ≥0∞, Measurable G ∧
      ∫⁻ ω, G ω ∂P ≤ ENNReal.ofReal (48 ^ 2) * (2 * kap t t⁻¹) ∧
      ∀ᵐ ω ∂P, z ∈ H \ (A ω ∪ B ω) → ENNReal.ofReal (σ * vC ω z - b) ≤ G ω := by
    intro t ht
    set J : ℕ → Ω → ℝ≥0∞ := fun k ω => (mass (ball 0 (rn k)))⁻¹ *
      (I t t⁻¹ (rn k) (A ω) (A ω ∪ B ω) z (gA ω) (gC ω) +
        I t t⁻¹ (rn k) (B ω) (A ω ∪ B ω) z (gB ω) (gC ω)) with hJ
    have mJ : ∀ k, Measurable (J k) := fun k =>
      ((measurable_I hA hC t t⁻¹ (rn k) z).add (measurable_I hB hC t t⁻¹ (rn k) z)).const_mul _
    refine ⟨fun ω => ENNReal.ofReal (48 ^ 2) * liminf (fun k => J k ω) atTop,
      (Measurable.liminf mJ).const_mul _, ?_, ?_⟩
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_right ((lintegral_liminf_le mJ).trans ?_) _
      refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
      obtain ⟨k, hk⟩ := hc.exists
      refine hk.trans ?_
      have hm := mass_pos (rn_pos k) (rn_lt k)
      have hm' : mass (ball 0 (rn k)) ≠ ⊤ := (mass_lt_top (rn_lt k)).ne
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hm),
        lintegral_add_left (measurable_I hA hC t t⁻¹ (rn k) z)]
      calc _ ≤ (mass (ball 0 (rn k)))⁻¹ * (kap t t⁻¹ * mass (ball 0 (rn k)) +
            kap t t⁻¹ * mass (ball 0 (rn k))) :=
            mul_le_mul_right (add_le_add (side_bound hh hA hC h1 ht t⁻¹ (rn_lt k) z)
              (side_bound hh hB hC h2 ht t⁻¹ (rn_lt k) z)) _
        _ = 2 * kap t t⁻¹ * ((mass (ball 0 (rn k)))⁻¹ * mass (ball 0 (rn k))) := by ring
        _ = _ := by rw [ENNReal.inv_mul_cancel hm hm', mul_one]
    · filter_upwards [hA.harm, hA.eq, hA.cells, hB.harm, hB.eq, hB.cells, hC.harm, hC.eq, hC.cells,
        bA, bB] with ω a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 hz
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨R, hR, hR2⟩ := point_bound (hA.rel ω).2 (hB.rel ω).2 (hC.rel ω).2 hz
        (a3 z ⟨hz.1, fun h => hz.2 (Or.inl h)⟩) (b3 z ⟨hz.1, fun h => hz.2 (Or.inr h)⟩) (c3 z hz)
        a1 a2 b1 b2 c1 c2 hσ d1 d2 ht (inv_pos.2 ht) (show (0 : ℝ) < ε from hε)
      rw [add_comm]
      have hev : ∀ᶠ k in atTop, ENNReal.ofReal (σ * vC ω z - b) ≤
          ENNReal.ofReal ε + ENNReal.ofReal (48 ^ 2) * J k ω := by
        filter_upwards [rn_ev hR] with k hk
        have hm := mass_pos (rn_pos k) (rn_lt k)
        have hm' : mass (ball 0 (rn k)) ≠ ⊤ := (mass_lt_top (rn_lt k)).ne
        have := mul_le_mul_left (hR2 (rn k) hk (rn_lt k)) (mass (ball 0 (rn k)))⁻¹
        rw [mul_assoc, ENNReal.mul_inv_cancel hm hm', mul_one, add_mul, mul_assoc,
          ENNReal.mul_inv_cancel hm hm', mul_one, mul_assoc] at this
        rw [hJ]; simp only
        rwa [mul_comm (mass (ball 0 (rn k)))⁻¹]
      have h5 := le_liminf_of_le (by isBoundedDefault) hev
      refine h5.trans ?_
      rw [liminf_const_add _ _ _ (by isBoundedDefault) (by isBoundedDefault),
        ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top, ENNReal.ofReal_coe_nnreal]
  choose! G hGm hGi hGb using hG
  set K : ℝ := 4 + 4 * Real.exp (Real.log 48 / 2) with hK
  have hkap : ∀ n, ∫⁻ ω, G (dn n) ω ∂P ≤ ENNReal.ofReal (48 ^ 2 * (2 * (K * dn n))) := fun n => by
    have hd := dn_pos n
    refine (hGi _ hd).trans_eq ?_
    rw [kap, inv_inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; rw [hK]; ring
  have hinf : ∫⁻ ω, ⨅ n, G (dn n) ω ∂P = 0 := by
    have hl : Tendsto (fun n => ENNReal.ofReal (48 ^ 2 * (2 * (K * dn n)))) atTop (𝓝 0) := by
      have := ((((tendsto_nhdsWithin_iff.1 dn_lim).1.const_mul K).const_mul 2).const_mul (48 ^ 2))
      simpa using ENNReal.tendsto_ofReal this
    exact le_zero_iff.1 (ge_of_tendsto' hl fun n =>
      (lintegral_mono fun ω => iInf_le _ n).trans (hkap n))
  have h0 := (lintegral_eq_zero_iff (Measurable.iInf fun n => hGm _ (dn_pos n))).1 hinf
  filter_upwards [h0, ae_all_iff.2 fun n => hGb _ (dn_pos n)] with ω k1 k2 hz
  have : ENNReal.ofReal (σ * vC ω z - b) ≤ 0 := (le_iInf fun n => k2 n hz).trans k1.le
  have := ENNReal.ofReal_eq_zero.1 (le_zero_iff.1 this)
  linarith

end CriticalFK.P25
