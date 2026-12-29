import CriticalFK.P1155Reg
import CriticalFK.P201GreenC
import CriticalFK.P201Cut
import IGBlueprint.Lib.N39_3FinHil
import IGBlueprint.Lib.N37_4FinTipHar
import IGBlueprint.Lib.N11_1FinTrB

/-! P1155: every test is close, in the Green variance, to the Laplacian of a function
supported in `F` plus a test supported away from `F`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N37_4Fin (lapT lapT_eq zsT green_lap)
open IGBlueprint.Lib.N30_2AmbientCov (ambientRiesz ambientRiesz_mem)
open IGBlueprint.Lib.N26_1Fin (inner_aR ambientRiesz_add ambientRiesz_smul ambientRiesz_lap greenCov_eq)
open scoped RealInnerProductSpace ContDiff
namespace CriticalFK.P1155
open P201 (gv adm mulT Cut)

variable {U : Window} (hU : Bornology.IsBounded (points U))

include hU

theorem gv_sq {A : Window} (hA : A ≤ U) (φ : Test U) : gv (A : Set ℂ) φ = ‖ambientRiesz A φ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← greenCov_eq (adm hU) hA]; rfl

theorem riesz_lapT {A : Window} (hA : A ≤ U) (u : Test U) (hu : tsupport u ⊆ (A : Set ℂ)) :
    ambientRiesz A (lapT U u) = gradFeat (A : Set ℂ) u := by
  rw [lapT_eq]
  exact ambientRiesz_lap (adm hU) hA ⟨u, u.contDiff, u.hasCompactSupport, hu⟩

/-- **The variance after adding a Laplacian.** -/
theorem gv_lap {A : Window} (hA : A ≤ U) (ψ u : Test U) (hu : tsupport u ⊆ (A : Set ℂ)) :
    gv (A : Set ℂ) (ψ + lapT U u) =
      gv (A : Set ℂ) ψ + 2 * (∫ z, u z * ψ z) + gv (points U) (lapT U u) := by
  have h1 : gv (points U) (lapT U u) = gv (A : Set ℂ) (lapT U u) := (green_lap (adm hU) hA u hu).symm
  have h2 : ⟪ambientRiesz A ψ, ambientRiesz A (lapT U u)⟫ = ∫ z, u z * ψ z := by
    rw [riesz_lapT hU hA u hu]
    exact inner_aR (adm hU) hA ψ ⟨u.contDiff, u.hasCompactSupport, hu⟩
  rw [h1, gv_sq hU hA, gv_sq hU hA, gv_sq hU hA, ambientRiesz_add (adm hU) hA, norm_add_sq_real, h2]

omit hU in
theorem feat_sq {f : ℂ → ℝ} (hf : f ∈ zeroSpace (U : Set ℂ)) :
    ‖gradFeat (U : Set ℂ) f‖ ^ 2 = (2 * Real.pi)⁻¹ * En f :=
  Lib.N39_3Fin.lin_norm (D := U) ⟨f, hf⟩

theorem l2_feat : ∃ C : ℝ, 0 < C ∧ ∀ f ∈ zeroSpace (U : Set ℂ),
    ∫ z, f z ^ 2 ≤ C * ‖gradFeat (U : Set ℂ) f‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := P201.poincare hU
  refine ⟨C, hC, fun f hf => (h f hf).trans_eq ?_⟩
  have h1 : ‖gradFeat (U : Set ℂ) f‖ ^ 2 = dirichletEnergyOn (U : Set ℂ) f :=
    norm_gradFeat_sq ((isDNSpace_zeroSpace _).smooth f hf) ((isDNSpace_zeroSpace _).energy f hf)
  rw [h1]; rfl

/-- The Riesz vectors as a linear map. -/
def rL : Test U →ₗ[ℝ] GradSpace (U : Set ℂ) where
  toFun := ambientRiesz U
  map_add' := ambientRiesz_add (adm hU) le_rfl
  map_smul' := ambientRiesz_smul (adm hU) le_rfl

omit hU in
/-- Tests supported in a set. -/
def inS (U : Window) (F : Set ℂ) : Submodule ℝ (Test U) where
  carrier := {u | tsupport u ⊆ F}
  zero_mem' := by
    show tsupport (fun _ : ℂ => (0 : ℝ)) ⊆ F
    simp [tsupport]
  add_mem' := fun {a b} ha hb => (tsupport_add (a : ℂ → ℝ) b).trans (union_subset ha hb)
  smul_mem' := fun c a ha => (tsupport_smul_subset_right (fun _ : ℂ => c) (a : ℂ → ℝ)).trans ha

omit hU in
theorem mem_inS {F : Set ℂ} {u : Test U} : u ∈ inS U F ↔ tsupport u ⊆ F := Iff.rfl

/-- The energy vector which sees neither Laplacians in `F` nor tests off `F` vanishes. -/
theorem vec_zero {F : Window} (hF : F ≤ U) (N : Finset ℂ)
    (hN : ∀ z ∈ closure (F : Set ℂ), z ∉ N → Good F z) {x : GradSpace (U : Set ℂ)}
    (hx : x ∈ gradClosure (U : Set ℂ) (zeroSpace U))
    (h1 : ∀ u : Test U, tsupport u ⊆ (F : Set ℂ) → ⟪x, ambientRiesz U (lapT U u)⟫ = 0)
    (h2 : ∀ a : Test U, tsupport a ⊆ (F : Set ℂ)ᶜ → ⟪x, ambientRiesz U a⟫ = 0) : x = 0 := by
  obtain ⟨f, hf, hlim⟩ := Lib.N11_1FinCov.exists_seq U.isOpen hx
  let T : ℕ → Test U := fun n => ⟨f n, (hf n).1, (hf n).2.1, (hf n).2.2⟩
  have hT : ∀ n, ambientRiesz U (lapT U (T n)) = gradFeat (U : Set ℂ) (f n) := fun n =>
    riesz_lapT hU le_rfl (T n) (hf n).2.2
  have hd : Tendsto (fun n => ‖gradFeat (U : Set ℂ) (f n) - x‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hlim
  obtain ⟨B, hB⟩ := hlim.norm.bddAbove_range
  have hB' : ∀ n, ‖gradFeat (U : Set ℂ) (f n)‖ ≤ B := fun n => hB ⟨n, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0)
  obtain ⟨C, hC, hP⟩ := l2_feat hU
  obtain ⟨C', hC', hgv⟩ := P201.gv_le_l2 hU
  have hL2 : ∀ n, ∫ z, f n z ^ 2 ≤ C * B ^ 2 := fun n => (hP _ (hf n)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB' n) 2) hC.le)
  have hE : ∀ n, En (f n) ≤ 2 * Real.pi * B ^ 2 := fun n => by
    have h3 := feat_sq (hf n)
    have h4 : En (f n) = 2 * Real.pi * ‖gradFeat (U : Set ℂ) (f n)‖ ^ 2 := by
      rw [h3]; field_simp
    rw [h4]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB' n) 2) (by positivity)
  -- the functions vanish off the closure in the limit
  let V : Window := ⟨(U : Set ℂ) \ closure (F : Set ℂ), U.isOpen.sdiff isClosed_closure⟩
  obtain ⟨χ, hχ⟩ := P201.exists_cut V
  have hoff : ∀ n, ∫ z in (closure (F : Set ℂ))ᶜ, f n z ^ 2 ≤
      Real.sqrt (C' * (C * B ^ 2)) * ‖gradFeat (U : Set ℂ) (f n) - x‖ := by
    intro n
    have hi := int_sq (hf n).1.continuous (hf n).2.1
    have b1 : ∀ j, ∫ z, χ j z * f n z ^ 2 ≤
        Real.sqrt (C' * (C * B ^ 2)) * ‖gradFeat (U : Set ℂ) (f n) - x‖ := by
      intro j
      let a : Test U := mulT (χ j) (hχ.smooth j) (T n)
      have ha : tsupport a ⊆ (F : Set ℂ)ᶜ := (tsupport_mul_subset_left (f := χ j) (g := f n)).trans
        ((hχ.supp j).trans fun z hz hzF => hz.2 (subset_closure hzF))
      have e1 : ∫ z, χ j z * f n z ^ 2 = ⟪gradFeat (U : Set ℂ) (f n) - x, ambientRiesz U a⟫ := by
        rw [inner_sub_left, h2 a ha, sub_zero, real_inner_comm, inner_aR (adm hU) le_rfl a (hf n)]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        show χ j z * f n z ^ 2 = f n z * (χ j z * f n z); ring
      have e2 : ‖ambientRiesz U a‖ ≤ Real.sqrt (C' * (C * B ^ 2)) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [← gv_sq hU le_rfl]
        refine (hgv U le_rfl a).trans (mul_le_mul_of_nonneg_left (le_trans ?_ (hL2 n)) hC'.le)
        have ia := int_sq a.contDiff.continuous a.hasCompactSupport
        refine (setIntegral_le_integral ia (ae_of_all _ fun z => sq_nonneg _)).trans
          (integral_mono ia hi fun z => ?_)
        show (χ j z * f n z) ^ 2 ≤ f n z ^ 2
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ.nonneg j z) (hχ.le_one j z))
      rw [e1, mul_comm]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left e2 (norm_nonneg _))
    have b2 : Tendsto (fun j => ∫ z, χ j z * f n z ^ 2) atTop
        (𝓝 (∫ z, (closure (F : Set ℂ))ᶜ.indicator (fun z => f n z ^ 2) z)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => f n z ^ 2)
        (fun j => ((hχ.smooth j).continuous.mul ((hf n).1.continuous.pow 2)).aestronglyMeasurable) hi
        (fun j => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
      · rw [Real.norm_of_nonneg (mul_nonneg (hχ.nonneg j z) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (hχ.le_one j z)
      · by_cases hz : z ∈ (V : Set ℂ)
        · rw [indicator_of_mem (show z ∈ (closure (F : Set ℂ))ᶜ from hz.2)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hχ.event z hz] with j hj
          rw [hj, one_mul]
        · have h0 : (closure (F : Set ℂ))ᶜ.indicator (fun z => f n z ^ 2) z = 0 := by
            by_cases hzF : z ∈ closure (F : Set ℂ)
            · exact indicator_of_notMem (show z ∉ (closure (F : Set ℂ))ᶜ from fun h => h hzF) _
            · have h3 : f n z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
                hz ⟨(hf n).2.2 h, hzF⟩
              rw [indicator_of_mem (show z ∈ (closure (F : Set ℂ))ᶜ from hzF), h3]; simp
          rw [h0]
          refine tendsto_const_nhds.congr fun j => ?_
          rw [image_eq_zero_of_notMem_tsupport fun h => hz (hχ.supp j h), zero_mul]
    rw [← integral_indicator isClosed_closure.measurableSet.compl]
    exact le_of_tendsto' b2 b1
  -- approximation from inside
  obtain ⟨M', hM', hreg⟩ := reg (hU.subset hF) N hN (M := 2 * Real.pi * B ^ 2) (P := C * B ^ 2)
    (by positivity) (by positivity)
  set R := Real.sqrt ((2 * Real.pi)⁻¹ * M') with hR
  have key : ∀ m, ⟪x, gradFeat (U : Set ℂ) (f m)⟫ ≤ R * ‖gradFeat (U : Set ℂ) (f m) - x‖ := by
    intro m
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set φ := lapT U (T m) with hφ
    obtain ⟨δ, hδ, hr⟩ := hreg φ φ.continuous φ.hasCompactSupport ε hε
    have hev : ∀ᶠ n in atTop, ⟪gradFeat (U : Set ℂ) (f n), gradFeat (U : Set ℂ) (f m)⟫ ≤
        R * ‖gradFeat (U : Set ℂ) (f m) - x‖ + ε := by
      have h3 := hd.const_mul (Real.sqrt (C' * (C * B ^ 2)))
      rw [mul_zero] at h3
      filter_upwards [h3.eventually (Iio_mem_nhds hδ)] with n hn
      obtain ⟨u, hu, hu1, hu2⟩ := hr (f n) (hf n).1 (hf n).2.1 (hE n) (hL2 n) ((hoff n).trans hn.le)
      have huU : u ∈ zeroSpace (U : Set ℂ) := ⟨hu.1, hu.2.1, hu.2.2.trans hF⟩
      let u' : Test U := ⟨u, huU.1, huU.2.1, huU.2.2⟩
      have c1 : ⟪gradFeat (U : Set ℂ) (f n), gradFeat (U : Set ℂ) (f m)⟫ = ∫ z, f n z * φ z := by
        rw [← hT m, real_inner_comm]; exact inner_aR (adm hU) le_rfl φ (hf n)
      have c2 : ⟪gradFeat (U : Set ℂ) (f m) - x, gradFeat (U : Set ℂ) u⟫ = ∫ z, u z * φ z := by
        have h4 := h1 u' hu.2.2
        rw [riesz_lapT hU le_rfl u' huU.2.2] at h4
        change ⟪x, gradFeat (U : Set ℂ) u⟫ = 0 at h4
        rw [inner_sub_left, h4, sub_zero, ← hT m]; exact inner_aR (adm hU) le_rfl φ huU
      have c3 : ‖gradFeat (U : Set ℂ) u‖ ≤ R := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [feat_sq huU]
        exact mul_le_mul_of_nonneg_left hu1 (by positivity)
      have c4 := (real_inner_le_norm (gradFeat (U : Set ℂ) (f m) - x) (gradFeat (U : Set ℂ) u)).trans
        (mul_le_mul_of_nonneg_left c3 (norm_nonneg _))
      have c5 : ∫ z, (f n z - u z) * φ z = (∫ z, f n z * φ z) - ∫ z, u z * φ z := by
        rw [← integral_sub (Lib.N26_1Fin.integrable_mul φ (hf n).1.continuous)
          (Lib.N26_1Fin.integrable_mul φ hu.1.continuous)]
        exact integral_congr_ae (ae_of_all _ fun z => sub_mul _ _ _)
      rw [c5, ← c1, ← c2] at hu2
      have := (abs_le.1 hu2).2
      rw [mul_comm] at c4
      linarith
    exact le_of_tendsto (hlim.inner tendsto_const_nhds) hev
  have h3 : ⟪x, x⟫ ≤ R * 0 :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.inner hlim) (hd.const_mul R) key
  rw [mul_zero] at h3
  rw [real_inner_self_eq_norm_sq] at h3
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))

/-- **Density.** -/
theorem dense {F : Window} (hF : F ≤ U) (N : Finset ℂ)
    (hN : ∀ z ∈ closure (F : Set ℂ), z ∉ N → Good F z) (ψ : Test U) {ε : ℝ} (hε : 0 < ε) :
    ∃ u a : Test U, tsupport u ⊆ (F : Set ℂ) ∧ tsupport a ⊆ (F : Set ℂ)ᶜ ∧
      gv (points U) (ψ - (lapT U u + a)) ≤ ε := by
  set S : Submodule ℝ (GradSpace (U : Set ℂ)) :=
    ((inS U F).map (lapT U : Test U →ₗ[ℝ] Test U) ⊔ inS U (F : Set ℂ)ᶜ).map (rL hU) with hS
  have hSc : S.topologicalClosure ≤ gradClosure (U : Set ℂ) (zeroSpace U) := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨φ, -, rfl⟩
    exact ambientRiesz_mem U φ
  have : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨y, hy, x, hx, hyx⟩ := S.topologicalClosure.exists_add_mem_mem_orthogonal (ambientRiesz U ψ)
  have hxS : ∀ φ ∈ (inS U F).map (lapT U : Test U →ₗ[ℝ] Test U) ⊔ inS U (F : Set ℂ)ᶜ,
      ⟪x, ambientRiesz U φ⟫ = 0 := fun φ hφ => by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hx _ (S.le_topologicalClosure ⟨φ, hφ, rfl⟩)
  have hx0 : x = 0 := by
    refine vec_zero hU hF N hN ?_ (fun u hu => hxS _ (Submodule.mem_sup_left ⟨u, hu, rfl⟩))
      fun a ha => hxS _ (Submodule.mem_sup_right ha)
    have : x = ambientRiesz U ψ - y := by rw [hyx]; abel
    rw [this]; exact sub_mem (ambientRiesz_mem U ψ) (hSc hy)
  rw [hx0, add_zero] at hyx
  rw [← hyx] at hy
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hy (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  obtain ⟨_, ⟨u, hu, rfl⟩, a, ha, rfl⟩ := Submodule.mem_sup.1 hφ
  refine ⟨u, a, hu, ha, ?_⟩
  have e : ambientRiesz U (ψ - (lapT U u + a)) = ambientRiesz U ψ - ambientRiesz U (lapT U u + a) :=
    (rL hU).map_sub _ _
  rw [show (points U) = (U : Set ℂ) from rfl, gv_sq hU le_rfl, e]
  rw [dist_eq_norm] at hd
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hd.le 2
  rw [Real.sq_sqrt hε.le] at h3
  exact h3

end CriticalFK.P1155
