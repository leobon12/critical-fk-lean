import CriticalFK.P1187Mean
import CriticalFK.P1142Pt

/-! P1239: at a fixed point, a harmonic function which is close to one recorded constant
or to another one is recorded. The proof is the one of P1142Pt, with two constants in place
of the means of two local sets. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P1239
open P25 hiding side_bound point_bound part_le
open P25.Disc
open P1187 (Nested J measurable_J side_bound part_le)
open P1142 (Rec rd_eq close_sum mean_close kap_small ind_meas meas_free cancel)

open Classical in
/-- The constant of the set with the comparable conformal radius. -/
def QC (S C : Set ℂ) (c₁ c₂ : ℝ) (y : ℂ) : ℝ :=
  limUnder atTop fun n => if rd (dn n) (dn_pos n) S C y ≤ Real.log 48 then c₁ else c₂

/-- Its weighted average over the cell of `z`. -/
def RC (ρ : ℝ) (S C : Set ℂ) (c₁ c₂ : ℝ) (z : ℂ) : ℝ :=
  (mass (ball 0 ρ)).toReal⁻¹ * ∫ y, (W ρ C z y).toReal * QC S C c₁ c₂ y

section Meas
variable {Ω : Type} [MeasurableSpace Ω] {A C : Ω → Set ℂ} {c₁ c₂ : Ω → ℝ}

theorem measurable_QC (hA : Measurable[_, hittingSigma] A)
    (hAc : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) (hC : Measurable[_, hittingSigma] C)
    (hCc : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω)) (h1 : Measurable c₁) (h2 : Measurable c₂) :
    Measurable fun p : Ω × ℂ => QC (A p.1) (C p.1) (c₁ p.1) (c₂ p.1) p.2 := by
  refine (StronglyMeasurable.limUnder fun n => ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  exact Measurable.ite (measurableSet_le (measurable_rd hA hAc hC hCc (dn_pos n)) measurable_const)
    (h1.comp measurable_fst) (h2.comp measurable_fst)

theorem measurable_RC (hA : Measurable[_, hittingSigma] A)
    (hAc : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) (hC : Measurable[_, hittingSigma] C)
    (hCc : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω)) (h1 : Measurable c₁) (h2 : Measurable c₂)
    (ρ : ℝ) (z : ℂ) : Measurable fun ω => RC ρ (A ω) (C ω) (c₁ ω) (c₂ ω) z := by
  have h : Measurable fun p : Ω × ℂ => (W ρ (C p.1) z p.2).toReal *
      QC (A p.1) (C p.1) (c₁ p.1) (c₂ p.1) p.2 :=
    (measurable_W hC hCc ρ z).ennreal_toReal.mul (measurable_QC hA hAc hC hCc h1 h2)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_mul _

end Meas

theorem QC_eq {S C : Set ℂ} {z : ℂ} {φ f φ' f' : ℂ → ℂ} (hS : IsOpen (H \ S))
    (hC : IsOpen (H \ C)) (hSC : S ⊆ C) (hO : Cell (connectedComponentIn (H \ C) z) z φ f)
    (hV : Cell (connectedComponentIn (H \ S) z) z φ' f') (c₁ c₂ : ℝ) {y : ℂ}
    (hy : y ∈ connectedComponentIn (H \ C) z) :
    (1 / 48 * cr φ' y ≤ cr φ y → QC S C c₁ c₂ y = c₁) ∧
      (¬ 1 / 48 * cr φ' y ≤ cr φ y → QC S C c₁ c₂ y = c₂) := by
  have hyV : y ∈ connectedComponentIn (H \ S) z :=
    connectedComponentIn_mono z (sdiff_subset_sdiff_right hSC) hy
  have hc := hO.cr_pos hy
  have hc' := hV.cr_pos hyV
  have hiff : 1 / 48 * cr φ' y ≤ cr φ y ↔
      Real.log (cr φ' y) - Real.log (cr φ y) ≤ Real.log 48 := by
    rw [← Real.log_le_log_iff (by positivity) hc, Real.log_mul (by norm_num) hc'.ne',
      one_div, Real.log_inv]
    constructor <;> intro h <;> linarith
  have h1 := dn_lim.eventually (rd_eq hS hC hSC hO hV hy)
  constructor
  · intro h
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [h1] with n k1
    rw [ite_eq_left (by rw [k1 (dn_pos n)]; exact hiff.1 h)]
  · intro h
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [h1] with n k1
    rw [ite_eq_right (by rw [k1 (dn_pos n)]; exact fun k => h (hiff.2 k))]

/-- The normalized error of the two sides. -/
def JC (t : ℝ) (k : ℕ) (z : ℂ) (S S' C : Set ℂ) (w₁ w₂ : ℂ → ℝ) : ℝ≥0∞ :=
  (mass (ball 0 (rn k)))⁻¹ * (J t t⁻¹ (rn k) S C z w₁ + J t t⁻¹ (rn k) S' C z w₂)

/-- One sample point. -/
theorem point_JC {S₁ S₂ C : Set ℂ} (h1 : IsOpen (H \ S₁)) (h2 : IsOpen (H \ S₂))
    (hC : IsOpen (H \ C)) (hCe : C = S₁ ∪ S₂) {z : ℂ} (hz : z ∈ H \ C)
    (s1 : ∀ y ∈ H \ S₁, IsSimplyConnected (connectedComponentIn (H \ S₁) y))
    (s2 : ∀ y ∈ H \ S₂, IsSimplyConnected (connectedComponentIn (H \ S₂) y))
    (s3 : IsSimplyConnected (connectedComponentIn (H \ C) z))
    {u w₁ w₂ : ℂ → ℝ} (hv : InnerProductSpace.HarmonicOnNhd u (H \ C)) {c₁ c₂ : ℝ}
    (b1 : ∀ y ∈ H \ C, w₁ y = u y - c₁) (b2 : ∀ y ∈ H \ C, w₂ y = u y - c₂)
    (hQ : Measurable fun y => QC S₁ C c₁ c₂ y) {t e : ℝ} (ht : 0 < t) (he : 0 < e) :
    ∀ᶠ k in atTop, ENNReal.ofReal |u z - RC (rn k) S₁ C c₁ c₂ z| ≤
      ENNReal.ofReal e + ENNReal.ofReal (48 ^ 2) * JC t k z S₁ S₂ C w₁ w₂ := by
  subst hCe
  have u1 : H \ (S₁ ∪ S₂) ⊆ H \ S₁ := sdiff_subset_sdiff_right subset_union_left
  have u2 : H \ (S₁ ∪ S₂) ⊆ H \ S₂ := sdiff_subset_sdiff_right subset_union_right
  obtain ⟨φ, f, hO⟩ := cell_of hC hz s3
  obtain ⟨φ₁, f₁, hA⟩ := cell_of h1 (u1 hz) (s1 z (u1 hz))
  obtain ⟨φ₂, f₂, hB⟩ := cell_of h2 (u2 hz) (s2 z (u2 hz))
  have hOs : connectedComponentIn (H \ (S₁ ∪ S₂)) z ⊆ H \ (S₁ ∪ S₂) :=
    connectedComponentIn_subset _ _
  have hq := fun y (hy : y ∈ connectedComponentIn (H \ (S₁ ∪ S₂)) z) =>
    QC_eq h1 hC subset_union_left hO hA c₁ c₂ hy
  obtain ⟨R, hR, hR2⟩ := close_sum hO hA hB (connectedComponentIn_mono z u1)
    (connectedComponentIn_mono z u2) (fun y hy => cov_dist hC hy) (u := u)
    (uA := fun y => u y - w₁ y) (uB := fun y => u y - w₂ y)
    (q := fun y => QC S₁ (S₁ ∪ S₂) c₁ c₂ y)
    (fun y hy h => by rw [(hq y hy).1 h, b1 y (hOs hy)]; ring)
    (fun y hy h => by rw [(hq y hy).2 h, b2 y (hOs hy)]; ring)
    (η := 1 - Real.exp (-t ^ 2)) (by
      have : Real.exp (-t ^ 2) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_lt_zero.2 (pow_pos ht 2))
      linarith) (inv_pos.2 ht) he
  have hae : ∀ᵐ y : ℂ, y ≠ z := by rw [ae_iff]; simp
  filter_upwards [rn_ev hR] with k h3
  have h0 := rn_pos k
  have h4 := rn_lt k
  have hw : (fun y => (W (rn k) (S₁ ∪ S₂) z y).toReal) =ᵐ[volume] fun y =>
      (dens (connectedComponentIn (H \ (S₁ ∪ S₂)) z) φ (rn k) y).toReal := by
    filter_upwards [hae] with y hy
    rw [W_eq hC rfl hO h4 hy]
  unfold JC
  refine cancel (mass_pos h0 h4) (mass_lt_top h4).ne
    ((mean_close hO (fun x hx => hv x (hOs hx)) hQ h0 h4 hw).trans ((hR2 _ h3 h4).trans ?_))
  simp only [sub_sub_cancel]
  refine add_le_add le_rfl (mul_le_mul_right (add_le_add ?_ ?_) _)
  · refine lintegral_mono_ae ?_
    filter_upwards [hae] with y hy
    rw [W_eq h1 rfl hA h4 hy]
    exact mul_le_mul_right (part_le h1 hC subset_union_left hO hA w₁ y) _
  · refine lintegral_mono_ae ?_
    filter_upwards [hae] with y hy
    rw [W_eq h2 rfl hB h4 hy]
    exact mul_le_mul_right (part_le h2 hC subset_union_right hO hB w₂ y) _

variable {Ω : Type} {𝒢 𝒢' 𝒥 𝓛 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {A B C : Ω → Set ℂ} {w₁ w₂ : Ω × ℂ → ℝ}

theorem JC_int (N1 : Nested 𝒢 𝓛 P A C w₁) (N2 : Nested 𝒢' 𝓛 P B C w₂)
    (h1 : 𝒢 ≤ 𝓛) (h2 : 𝒢' ≤ 𝓛) (hle : 𝓛 ≤ mΩ)
    (hA : Measurable[𝒢, hittingSigma] A) (rA : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω))
    (hB : Measurable[𝒢', hittingSigma] B) (rB : ∀ ω, B ω ⊆ H ∧ IsOpen (H \ B ω))
    (hC : Measurable[𝓛, hittingSigma] C) (rC : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω))
    (hw1 : Measurable w₁) (hw2 : Measurable w₂)
    (sA : ∀ᵐ ω ∂P, ∀ y ∈ H \ A ω, IsSimplyConnected (connectedComponentIn (H \ A ω) y))
    (sB : ∀ᵐ ω ∂P, ∀ y ∈ H \ B ω, IsSimplyConnected (connectedComponentIn (H \ B ω) y))
    {t : ℝ} (ht : 0 < t) (k : ℕ) (z : ℂ) :
    (Measurable fun ω => JC t k z (A ω) (B ω) (C ω) (fun y => w₁ (ω, y)) fun y => w₂ (ω, y)) ∧
    ∫⁻ ω, JC t k z (A ω) (B ω) (C ω) (fun y => w₁ (ω, y)) (fun y => w₂ (ω, y)) ∂P ≤
      2 * kap t t⁻¹ := by
  have hm := mass_pos (rn_pos k) (rn_lt k)
  have hm' : mass (ball 0 (rn k)) ≠ ⊤ := (mass_lt_top (rn_lt k)).ne
  have mA := measurable_J (hA.mono (h1.trans hle) le_rfl) rA
    (hC.mono hle le_rfl) rC hw1 t t⁻¹ (rn k) z
  have mB := measurable_J (hB.mono (h2.trans hle) le_rfl) rB
    (hC.mono hle le_rfl) rC hw2 t t⁻¹ (rn k) z
  unfold JC
  refine ⟨(mA.add mB).const_mul _, ?_⟩
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hm), lintegral_add_left mA]
  calc _ ≤ (mass (ball 0 (rn k)))⁻¹ * (kap t t⁻¹ * mass (ball 0 (rn k)) +
        kap t t⁻¹ * mass (ball 0 (rn k))) :=
        mul_le_mul_right (add_le_add (side_bound N1 h1 hA rA hC rC hw1 hle sA ht t⁻¹ (rn_lt k) z)
          (side_bound N2 h2 hB rB hC rC hw2 hle sB ht t⁻¹ (rn_lt k) z)) _
    _ = 2 * kap t t⁻¹ * ((mass (ball 0 (rn k)))⁻¹ * mass (ball 0 (rn k))) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hm hm', mul_one]

/-- The mean at a point is recorded by any record which knows the sets and the constants. -/
theorem rec_pt (N1 : Nested 𝒢 𝓛 P A C w₁) (N2 : Nested 𝒢' 𝓛 P B C w₂)
    (h1 : 𝒢 ≤ 𝒥) (h2 : 𝒢' ≤ 𝒥) (h3 : 𝒥 ≤ 𝓛) (hle : 𝓛 ≤ mΩ)
    (hA : Measurable[𝒢, hittingSigma] A) (rA : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω))
    (hB : Measurable[𝒢', hittingSigma] B) (rB : ∀ ω, B ω ⊆ H ∧ IsOpen (H \ B ω))
    (hC : Measurable[𝒥, hittingSigma] C) (rC : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω))
    (hw1 : Measurable w₁) (hw2 : Measurable w₂)
    (sA : ∀ᵐ ω ∂P, ∀ y ∈ H \ A ω, IsSimplyConnected (connectedComponentIn (H \ A ω) y))
    (sB : ∀ᵐ ω ∂P, ∀ y ∈ H \ B ω, IsSimplyConnected (connectedComponentIn (H \ B ω) y))
    {c₁ c₂ : Ω → ℝ} (hc1 : Measurable[𝒥] c₁) (hc2 : Measurable[𝒥] c₂)
    {E : Set Ω} (hEm : MeasurableSet[𝒥] E) {u : Ω → ℂ → ℝ} (z : ℂ)
    (hu : Measurable fun ω => u ω z)
    (hE : ∀ᵐ ω ∂P, ω ∈ E → C ω = A ω ∪ B ω ∧
      InnerProductSpace.HarmonicOnNhd (u ω) (H \ C ω) ∧
      (∀ y ∈ H \ C ω, IsSimplyConnected (connectedComponentIn (H \ C ω) y)) ∧
      (∀ y ∈ H \ C ω, w₁ (ω, y) = u ω y - c₁ ω) ∧
      ∀ y ∈ H \ C ω, w₂ (ω, y) = u ω y - c₂ ω) :
    Rec 𝒥 P ((E ∩ {ω | z ∈ H \ C ω}).indicator fun ω => u ω z) := by
  have hJ : 𝒥 ≤ mΩ := h3.trans hle
  have hF : MeasurableSet[𝒥] (E ∩ {ω | z ∈ H \ C ω}) := hEm.inter (@meas_free Ω 𝒥 C hC rC z)
  have aJ : Measurable[𝒥, hittingSigma] A := hA.mono h1 le_rfl
  refine Rec.of_error hJ (hu.indicator (hJ _ hF)) (R := fun k => (E ∩ {ω | z ∈ H \ C ω}).indicator
    fun ω => RC (rn k) (A ω) (C ω) (c₁ ω) (c₂ ω) z) (fun k => ?_) ?_
  · exact @ind_meas Ω 𝒥 _ (@measurable_RC Ω 𝒥 A C c₁ c₂ aJ rA hC rC hc1 hc2 (rn k) z) _ hF
  intro a e ha he
  obtain ⟨t, ht, hk⟩ := kap_small ha
  have hi := fun k => JC_int N1 N2 (h1.trans h3) (h2.trans h3) hle hA rA hB rB
    (hC.mono h3 le_rfl) rC hw1 hw2 sA sB ht k z
  refine ⟨fun k ω => ENNReal.ofReal (48 ^ 2) *
      JC t k z (A ω) (B ω) (C ω) (fun y => w₁ (ω, y)) fun y => w₂ (ω, y),
    fun k => (hi k).1.const_mul _, fun k => ?_, ?_⟩
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_right (hi k).2 _).trans hk
  · filter_upwards [sA, sB, hE] with ω a3 b3 hE
    by_cases hz : ω ∈ E ∩ {ω | z ∈ H \ C ω}
    · obtain ⟨d0, d1, d2, d3, d4⟩ := hE hz.1
      have hQ : Measurable fun y => QC (A ω) (C ω) (c₁ ω) (c₂ ω) y :=
        P1142.slice_meas (f := fun p : Ω × ℂ => QC (A p.1) (C p.1) (c₁ p.1) (c₂ p.1) p.2)
          (measurable_QC (aJ.mono hJ le_rfl) rA (hC.mono hJ le_rfl) rC (hc1.mono hJ le_rfl)
            (hc2.mono hJ le_rfl)) ω
      filter_upwards [point_JC (rA ω).2 (rB ω).2 (rC ω).2 d0 hz.2 a3 b3 (d2 z hz.2) d1 d3 d4
        hQ ht he] with k hk
      rw [indicator_of_mem hz, indicator_of_mem hz]
      exact hk
    · refine Eventually.of_forall fun k => ?_
      rw [indicator_of_notMem hz, indicator_of_notMem hz, sub_self, abs_zero, ENNReal.ofReal_zero]
      exact zero_le

end CriticalFK.P1239
