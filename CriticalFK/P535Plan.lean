import CriticalFK.P535Budgets
import CriticalFK.I01StatementsActual8

/-! Independent analytic and topological obligations for P535. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P535

/-- Unit-charge two-modulus, reciprocal to extremal length. -/
def modulus (Γ : Set (S15.Curve ST1.Sphere)) : ℝ≥0∞ :=
  ⨅ (ρ : ST1.Sphere → ℝ≥0∞) (_ : Measurable ρ)
    (_ : ∀ γ ∈ Γ, 1 ≤ S15.lineIntegral ρ γ), S15.energy S15.roundArea ρ

/-- Extended absolute difference; finite-energy densities are finite almost everywhere. -/
def densityDifference (ρ σ : ST1.Sphere → ℝ≥0∞) (x : ST1.Sphere) : ℝ≥0∞ :=
  (ρ x - σ x) + (σ x - ρ x)

/-- Normalize densities by their infimal curve charge in both directions.
Use P30.le_extremalLength and P30.exists_density_round (P30Sph.lean).
Treat zero modulus, infinite modulus, and zero energy separately; densities may
be infinite on area-null sets. -/
def Gap1 : Prop :=
  ∀ Γ, S15.extremalLength S15.roundArea Γ = (modulus Γ)⁻¹

/-- Choose near minimizers for nested unit-charge constraints. The midpoint is
feasible for the smaller family. The L2 parallelogram identity therefore makes
near minimizers Cauchy; take a sufficiently sparse subsequence, still feasible
for the nth family. Use parallelogram_law_with_norm (InnerProductSpace/Basic)
or lintegral_add_left (Integral/Lebesgue/Add) after removing the densities'
area-null infinity sets. -/
def Gap2 : Prop :=
  ∀ Γ : ℕ → Set (S15.Curve ST1.Sphere), Monotone Γ →
    (⨆ n, modulus (Γ n)) ≠ ∞ →
    ∃ ρ : ℕ → ST1.Sphere → ℝ≥0∞,
      (∀ n, Measurable (ρ n)) ∧
      (∀ n γ, γ ∈ Γ n → 1 ≤ S15.lineIntegral (ρ n) γ) ∧
      Tendsto (fun n => S15.energy S15.roundArea (ρ n)) atTop
        (𝓝 (⨆ n, modulus (Γ n))) ∧
      ∀ n, S15.energy S15.roundArea (densityDifference (ρ n) (ρ (n+1))) ≤
        (ENNReal.ofReal ((1/2 : ℝ)^n))^2

/-- Fuglede's summable-differences argument. Sum the absolute increments;
ENNReal.lintegral_Lp_add_le (Integral/MeanInequalities) bounds each tail's L2
norm; lintegral_tsum (Integral/Lebesgue/Add) handles its curve integrals.
Outside curves with infinite tail integral, line integrals converge. Add the
tail to charge exceptional curves; its energy tends to zero. Put infinity on
the area-null union of pointwise infinity sets. -/
def Gap3 : Prop :=
  ∀ (Γ : Set (S15.Curve ST1.Sphere)) (ρ : ℕ → ST1.Sphere → ℝ≥0∞)
    (M : ℝ≥0∞), M ≠ ∞ →
    (∀ n, Measurable (ρ n)) →
    Tendsto (fun n => S15.energy S15.roundArea (ρ n)) atTop (𝓝 M) →
    (∀ n, S15.energy S15.roundArea (densityDifference (ρ n) (ρ (n+1))) ≤
      (ENNReal.ofReal ((1/2 : ℝ)^n))^2) →
    (∀ γ ∈ Γ, ∀ᶠ n in atTop, 1 ≤ S15.lineIntegral (ρ n) γ) →
    modulus Γ ≤ M

/-- A decreasing capacity continuous on increasing families is upper
semicontinuous on open buffered tests. For each fixed curve, acceptance is open
in the forward uniform homeomorphism: inverse-image containment in an open U
is avoidance of the image of compact U-complement. Extend this avoidance
definition to all continuous maps. Use ContinuousMap.isOpen_setOfPred_mapsTo
(Topology/CompactOpen), a countable neighborhood base, and
UpperSemicontinuous.measurable (BorelSpace/Order). -/
def Gap4 : Prop :=
  ∀ F : Set (S15.Curve ST1.Sphere) → ℝ≥0∞, Antitone F →
    (∀ Γ : ℕ → Set (S15.Curve ST1.Sphere), Monotone Γ →
      F (⋃ n, Γ n) = ⨅ n, F (Γ n)) →
    ∀ q r, ∃ v : C(ST1.Sphere, ST1.Sphere) → ℝ≥0∞,
      @Measurable _ _ (borel _) inferInstance v ∧
      ∀ e : ST1.Sphere ≃ₜ ST1.Sphere,
        v ⟨e, e.continuous⟩ = F {γ | (I01.tests q r).Accepts
          (S12.curveRead ((⟨e.symm, e.symm.continuous⟩ :
            C(ST1.Sphere, ST1.Sphere)).comp γ))}

theorem modulus_mono {Γ Δ : Set (S15.Curve ST1.Sphere)} (h : Γ ⊆ Δ) :
    modulus Γ ≤ modulus Δ := by
  refine le_iInf fun ρ => le_iInf fun hm => le_iInf fun hρ => ?_
  exact iInf_le_of_le ρ (iInf_le_of_le hm
    (iInf_le_of_le (fun γ hγ => hρ γ (h hγ)) le_rfl))

theorem modulus_iUnion (h2 : Gap2) (h3 : Gap3)
    (Γ : ℕ → Set (S15.Curve ST1.Sphere)) (hΓ : Monotone Γ) :
    modulus (⋃ n, Γ n) = ⨆ n, modulus (Γ n) := by
  have hle : (⨆ n, modulus (Γ n)) ≤ modulus (⋃ n, Γ n) :=
    iSup_le fun n => modulus_mono (subset_iUnion Γ n)
  apply le_antisymm _ hle
  by_cases htop : (⨆ n, modulus (Γ n)) = ∞
  · rw [htop]; exact le_top
  obtain ⟨ρ, hm, hc, he, hd⟩ := h2 Γ hΓ htop
  apply h3 _ ρ _ htop hm he hd
  intro γ hγ
  obtain ⟨n, hn⟩ := mem_iUnion.mp hγ
  exact eventually_atTop.2 ⟨n, fun m hnm => hc m γ (hΓ hnm hn)⟩

theorem extremalLength_iUnion (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (Γ : ℕ → Set (S15.Curve ST1.Sphere)) (hΓ : Monotone Γ) :
    S15.extremalLength S15.roundArea (⋃ n, Γ n) =
      ⨅ n, S15.extremalLength S15.roundArea (Γ n) := by
  calc
    _ = (modulus (⋃ n, Γ n))⁻¹ := h1 _
    _ = (⨆ n, modulus (Γ n))⁻¹ := congrArg Inv.inv (modulus_iUnion h2 h3 Γ hΓ)
    _ = ⨅ n, (modulus (Γ n))⁻¹ := ENNReal.inv_iSup _
    _ = _ := iInf_congr fun n => (h1 (Γ n)).symm

theorem VariationalMeasurability_repaired_plan
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) :
    I01.VariationalMeasurability_repaired := by
  intro Ω _ x _ hx j
  apply D7_3_of_measurable
  intro q
  obtain ⟨v, hv, he⟩ := h4 (S15.extremalLength S15.roundArea)
    (fun _ _ h => P30.extremalLength_anti _ h)
    (extremalLength_iUnion h1 h2 h3) q.unpair.1 q.unpair.2
  have hcomp := hv.comp (hx j)
  convert hcomp using 1
  funext ω
  exact (he (x.coordinate ω j)).symm

end CriticalFK.P535
