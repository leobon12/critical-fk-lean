import CriticalFK.P802Mean

/-! P802: the through-set bound and the two inequalities needed for rigidity. -/
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H)
open LQGMetric (DistOn TestOn IsZeroBoundaryGFF)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P802
open P25
universe u
variable {Ω : Type u} {𝒢 𝒢' 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h gA gB gC : Ω → DistOn upperHalfPlaneOpens} {A B : Ω → Set ℂ}
  {vA vB vC : Ω → ℂ → ℝ}

/-- Countably many bumps and a dense set suffice to bound the harmonic representative everywhere. -/
theorem bounded_mean (hA : LSet 𝒢 P h A gA vA) {K : ℝ}
    (kA : ∀ δ (hδ : 0 < δ) y, ∀ᵐ ω ∂P, |pt δ hδ (gA ω) y| ≤ K) :
    ∀ᵐ ω ∂P, ∀ y ∈ H \ A ω, |vA ω y| ≤ K := by
  obtain ⟨Z, hZc, hZd⟩ := exists_countable_dense ℂ
  have hZ : ∀ᵐ ω ∂P, ∀ y ∈ Z, ∀ n, |pt (dn n) (dn_pos n) (gA ω) y| ≤ K :=
    (ae_ball_iff hZc).2 fun y _ => ae_all_iff.2 fun n => kA _ (dn_pos n) y
  filter_upwards [hZ, hA.harm, hA.eq] with ω hZ hv he
  have hb : ∀ y ∈ Z, y ∈ H \ A ω → |vA ω y| ≤ K := by
    intro y hy hyA
    obtain ⟨n, hn⟩ := (dn_lim.eventually (eventually_Fr (hA.rel ω).2 hyA)).exists
    simpa only [pt_eq (hA.rel ω).2 hv he (dn_pos n) hn] using hZ y hy n
  intro y hy
  by_contra hc
  have hc : K < |vA ω y| := lt_of_not_ge hc
  have ho : IsOpen ((H \ A ω) ∩ (fun x => |vA ω x|) ⁻¹' Ioi K) :=
    hv.continuousOn.abs.isOpen_inter_preimage (hA.rel ω).2 isOpen_Ioi
  obtain ⟨x, hxZ, hx⟩ := hZd.exists_mem_open ho ⟨y, hy, hc⟩
  exact (not_lt_of_ge (hb x hxZ hx.1)) hx.2

lemma signed_le_abs {σ : ℝ} (hσ : |σ| = 1) (x : ℝ) : σ * x ≤ |x| := by
  calc σ * x ≤ |σ * x| := le_abs_self _
    _ = |x| := by rw [abs_mul, hσ, one_mul]

/-- The comparison gives both a sign and a bound, using only bounded means through `A`. -/
theorem comparison_bounds (hh : Measurable h) (hA : LSet 𝒢 P h A gA vA)
    (hB : LSet 𝒢' P h B gB vB) (hC : LSet 𝒥 P h (fun ω => A ω ∪ B ω) gC vC)
    (h1 : 𝒢 ≤ 𝒥) (h2 : 𝒢' ≤ 𝒥) {K : ℝ}
    (kA : ∀ δ (hδ : 0 < δ) y, ∀ᵐ ω ∂P, |pt δ hδ (gA ω) y| ≤ K)
    {z : ℂ} {G : Set Ω} {σ : ℝ} (hσ : |σ| = 1)
    (hcmp : ∀ᵐ ω ∂P, ω ∈ G → ∀ y ∈ connectedComponentIn (H \ B ω) z,
      y ∉ A ω → σ * vA ω y ≤ σ * vB ω y) :
    ∀ᵐ ω ∂P, ω ∈ G → z ∈ H \ (A ω ∪ B ω) →
      0 ≤ σ * (vB ω z - vC ω z) ∧ σ * (vB ω z - vC ω z) ≤ |vB ω z| + K := by
  have hCB : ∀ ω, connectedComponentIn (H \ (A ω ∪ B ω)) z ⊆
      connectedComponentIn (H \ B ω) z := fun ω =>
    connectedComponentIn_mono z (sdiff_subset_sdiff_right subset_union_right)
  have hsub : ∀ ω, connectedComponentIn (H \ (A ω ∪ B ω)) z ⊆ H \ (A ω ∪ B ω) :=
    fun ω => connectedComponentIn_subset _ _
  have up : ∀ᵐ ω ∂P, ω ∈ G → z ∈ H \ (A ω ∪ B ω) → σ * (vC ω z - vB ω z) ≤ 0 := by
    apply mean_compare hh hA hB hC h1 h2
    · filter_upwards [hC.harm, hB.harm] with ω hc hb _ y hy
      exact ((hc y (hsub ω hy)).sub (hb y
        ⟨(hsub ω hy).1, fun h => (hsub ω hy).2 (Or.inr h)⟩)).const_smul (c := σ)
    · filter_upwards [hcmp] with ω hc hG y hy
      have h := hc hG y (hCB ω hy) (fun h => (hsub ω hy).2 (Or.inl h))
      have ha := signed_le_abs hσ (vC ω y - vA ω y)
      nlinarith
    · exact ae_of_all _ fun ω _ y _ => signed_le_abs hσ (vC ω y - vB ω y)
  have hnσ : |-σ| = 1 := by rwa [abs_neg]
  have lo : ∀ᵐ ω ∂P, ω ∈ G → z ∈ H \ (A ω ∪ B ω) → -σ * vC ω z - K ≤ 0 := by
    apply mean_compare hh hA hB hC h1 h2
    · filter_upwards [hC.harm] with ω hc _ y hy
      exact ((hc y (hsub ω hy)).const_smul (c := -σ)).sub (InnerProductSpace.harmonicAt_const K)
    · filter_upwards [bounded_mean hA kA] with ω hb _ y hy
      have h := (signed_le_abs hnσ (vA ω y)).trans
        (hb y ⟨(hsub ω hy).1, fun h => (hsub ω hy).2 (Or.inl h)⟩)
      have ha := signed_le_abs hnσ (vC ω y - vA ω y)
      nlinarith
    · filter_upwards [bounded_mean hA kA, hcmp] with ω hb hc hG y hy
      have h := (signed_le_abs hnσ (vA ω y)).trans
        (hb y ⟨(hsub ω hy).1, fun h => (hsub ω hy).2 (Or.inl h)⟩)
      have hc := hc hG y (hCB ω hy) (fun h => (hsub ω hy).2 (Or.inl h))
      have ha := signed_le_abs hnσ (vC ω y - vB ω y)
      nlinarith
  filter_upwards [up, lo] with ω hu hl hG hz
  have hu := hu hG hz
  have hl := hl hG hz
  have hb := signed_le_abs hσ (vB ω z)
  constructor <;> nlinarith

end CriticalFK.P802
