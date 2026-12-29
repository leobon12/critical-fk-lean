import CriticalFK.P01A16
import CriticalFK.P01Law

/-! Internal logarithmic bounds, before passage to the plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge
open AllChargeCovariance (IsStrongMetric)
open HigherDimLQGMetric (IsNormalizedLGF IsLGFPlusCont addFun)
open HigherDimLFPP.DGZ (cbox obox latPt isOpen_obox convex_obox)
open HigherDimLFPP.Perc (Zd LAdj)
open CriticalFK.P01.Skel
open scoped ENNReal
namespace CriticalFK.P01.Internal
variable {d : ℕ}

/-- Internal bounds at all sufficiently small scales, on every bounded box. -/
def Bound (M : LSCMetric (Space d)) (θ : ℝ) : Prop :=
  ∀ R : ℕ, ∃ (m₀ : ℕ) (C : ℝ), 1 ≤ m₀ ∧ 0 ≤ C ∧
    ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ cbox (0 : Space d) R,
      ∀ y ∈ cbox (0 : Space d) R, y ∈ cbox x (Real.exp (-m)) →
        intDist M.toExtMetric (cbox x (10 * Real.exp (-m))) x y ≤
          ENNReal.ofReal (C * (m : ℝ) ^ (-θ))

/-- The only finite-distance input required by the multiscale proof. -/
def FixedFinite (D : Distribution d → LSCMetric (Space d)) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d), IsNormalizedLGF h P →
    ∀ (U : Opens (Space d)), IsConnected (U : Set (Space d)) →
    ∀ x ∈ U, ∀ y ∈ U, ∀ᵐ ω ∂P, intDist (D (h ω)).toExtMetric U x y < ∞

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

 theorem ae_edge {ξ : ℝ} (hd : 2 ≤ d) (hξ : 0 < ξ)
    {D : Distribution d → LSCMetric (Space d)}
    (hD : IsStrongMetric ξ (SubcriticalLimit.Mx.qd d) D) (hfin : FixedFinite D)
    (S : Setup K P) {v' : Zd d} (hv : LAdj 0 v') :
    ∀ᵐ ω ∂P, ec S (fun _ => D) ξ 0 0 v' ω < ∞ := by
  have := S.isProbabilityMeasure
  have hF : IsFam ξ {ξ} (fun _ => D) :=
    ⟨countable_singleton _, by rintro _ rfl; exact ⟨hξ, le_rfl⟩, by rintro _ rfl; exact hD⟩
  have hp0 : latPt (msh 0) (0 : Zd d) = 0 := by ext i; simp [latPt]
  have h0 : (0 : Space d) ∈ obox (0 : Space d) 2 := fun i => by simp
  have h1 : latPt (msh 0) v' ∈ obox (0 : Space d) 2 := fun i => by
    have h2 : |(0 : Zd d) i - v' i| ≤ 1 := (Finset.single_le_sum (f := fun i => |(0 : Zd d) i - v' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hv.le
    rw [Pi.zero_apply, zero_sub, abs_neg] at h2
    have h3 : |(v' i : ℝ)| ≤ 1 := by exact_mod_cast h2
    change |msh 0 * (v' i : ℝ) - 0| < 2
    rw [msh_zero, one_mul, sub_zero]; linarith
  have ht := hfin P S.h (Field.normalized_setup hd S)
    ⟨obox 0 2, isOpen_obox 0 2⟩ ⟨⟨0, h0⟩, (convex_obox (0 : Space d) 2).isPreconnected⟩ 0 h0 _ h1
  filter_upwards [ht, A16.ae_weyl hd S hF] with ω ht hw
  obtain ⟨-, hr, -, he⟩ := hw ξ rfl
  obtain ⟨B, -, hB⟩ := A16.exists_bound (-S.G ω) 2
  rw [ec, Xf_zero, hp0, msh_zero, mul_one, ← msh_zero, he]
  refine (Proofs.intDist_weylMet_le hr (by fun_prop) (fun x => Real.exp_pos _) (Real.exp_pos (ξ * B))
    (fun x hx => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hB x hx) hξ.le)) _ _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact (Proofs.intDist_anti _ (HigherDimLFPP.DGZ.obox_subset_cbox _ _) _ _).trans_lt ht

 theorem setup_bound {ξ θ : ℝ} (hd : 2 ≤ d) (hξ : 0 < ξ)
    {D : Distribution d → LSCMetric (Space d)}
    (hD : IsStrongMetric ξ (SubcriticalLimit.Mx.qd d) D) (hfin : FixedFinite D)
    (hθ : 0 < θ) (hθc : θ < ξ / (2 * SubcriticalLimit.Mx.qd d))
    (S : Setup K P) : ∀ᵐ ω ∂P, Bound (D (S.h ω)) θ := by
  obtain ⟨p₀, hp₀, H⟩ := A16.ae_family hd (A15.main hd) K (cmax := ξ)
  have hF : IsFam ξ {ξ} (fun _ => D) :=
    ⟨countable_singleton _, by rintro _ rfl; exact ⟨hξ, le_rfl⟩, by rintro _ rfl; exact hD⟩
  obtain ⟨A, hA, hpE⟩ := exists_pE_le S hF (finite_singleton _)
    (by intro ζ hζ v hv; obtain rfl := mem_singleton_iff.1 hζ; exact ae_edge hd hξ hD hfin S hv)
    (ENNReal.ofReal_pos.2 hp₀)
  filter_upwards [H S _ _ hF ξ θ hξ (by rintro _ rfl; exact le_rfl) hθ hθc A hA (hpE A le_rfl)] with ω h R
  obtain ⟨m, C, hm, hC, hb⟩ := (h R).2
  exact ⟨m, C, hm, hC, hb ξ rfl⟩

 theorem normalized_bound {ξ θ : ℝ} (hd : 2 ≤ d) (hξ : 0 < ξ)
    {D : Distribution d → LSCMetric (Space d)}
    (hD : IsStrongMetric ξ (SubcriticalLimit.Mx.qd d) D) (hfin : FixedFinite D)
    (hθ : 0 < θ) (hθc : θ < ξ / (2 * SubcriticalLimit.Mx.qd d))
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d)
    (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, Bound (D (h ω)) θ := by
  let K : NoiseKernel d := ⟨_, HigherDimLQGMetric.wns_isLFPPKernel⟩
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  have := S₀.isProbabilityMeasure
  exact Law.ae_mem_of_noise hd {g | Bound (D g) θ}
    (fun S => setup_bound hd hξ hD hfin hθ hθc S) S₀ P h hh.1.measurable
    (by rw [SubcriticalLimit.ST.map_eq_normLGFLaw hd hh,
      SubcriticalLimit.ST.map_eq_normLGFLaw hd (Field.normalized_setup hd S₀)])

end CriticalFK.P01.Internal
