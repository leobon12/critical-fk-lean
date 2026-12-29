import CriticalFK.P1155Stage
import CriticalFK.P801Stable
import CriticalFK.P201Good

/-! P1235: the density of (Laplacians of functions in `D`) + (tests off `D`) for every
stable window `D`, from the case of finite unions of discs. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric
open IGBlueprint.Lib.N37_4Fin (lapT green_lap)
open IGBlueprint.Lib.N30_2AmbientCov (ambientRiesz ambientRiesz_mem)
namespace CriticalFK.P1235
open P201 (gv adm)
open P801 P1155

variable {U : Window} (hU : Bornology.IsBounded (points U))
include hU

/-- `gv (φ + ψ) ≤ 2 gv φ + 2 gv ψ`. -/
theorem gv_two {W : Window} (hW : W ≤ U) (φ ψ : Test U) :
    gv (W : Set ℂ) (φ + ψ) ≤ 2 * gv (W : Set ℂ) φ + 2 * gv (W : Set ℂ) ψ := by
  have h := P201.gv_add_le hU hW φ ψ (s := 1 / 2) (by norm_num) (by norm_num)
  refine h.trans (le_of_eq ?_)
  ring

/-- Inside a window the test is a Laplacian up to a small variance. -/
theorem inner_approx {D : Window} (hD : D ≤ U) (φ : Test U) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Test U, tsupport u ⊆ (D : Set ℂ) ∧ gv (D : Set ℂ) (φ - lapT U u) ≤ ε := by
  obtain ⟨f, hf, hlim⟩ := Lib.N11_1FinCov.exists_seq D.isOpen (ambientRiesz_mem D φ)
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually
    (Iio_mem_nhds (Real.sqrt_pos.2 hε))
  obtain ⟨n, hn⟩ := h1.exists
  let u : Test U := ⟨f n, (hf n).1, (hf n).2.1, (hf n).2.2.trans hD⟩
  refine ⟨u, (hf n).2.2, ?_⟩
  have e1 : ambientRiesz D (φ - lapT U u) = ambientRiesz D φ - gradFeat (D : Set ℂ) (f n) := by
    have e2 := riesz_lapT hU hD u (hf n).2.2
    have e3 : φ - lapT U u = φ + (-1 : ℝ) • lapT U u := by rw [neg_one_smul, sub_eq_add_neg]
    rw [e3, Lib.N26_1Fin.ambientRiesz_add (adm hU) hD, Lib.N26_1Fin.ambientRiesz_smul (adm hU) hD, e2,
      neg_one_smul, ← sub_eq_add_neg]
    rfl
  rw [gv_sq hU hD, e1, norm_sub_rev]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hn) 2
  rwa [Real.sq_sqrt hε.le] at h3

/-- **Density for stable windows.** -/
theorem dense_stable {D : Window} (hs : StableWindow D) (hcl : closure (points D) ⊆ points U)
    (φ : Test U) {ε : ℝ} (hε : 0 < ε) :
    ∃ u a : Test U, tsupport u ⊆ (D : Set ℂ) ∧ tsupport a ⊆ (D : Set ℂ)ᶜ ∧
      gv (points U) (φ - (lapT U u + a)) ≤ ε := by
  have hDU : D ≤ U := subset_closure.trans hcl
  set δ := ε / 14 with hδ
  have hδ0 : 0 < δ := by positivity
  -- a finite union of discs around the closure with almost the same variance
  let φ' : Test (⊤ : Window) := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  obtain ⟨V, hVb, hDV, hV⟩ := hs φ' δ hδ0
  obtain ⟨σ, h1, h2⟩ := P201.compact_fu hs.bounded.isCompact_closure (O := V ⊓ U)
    (fun z hz => ⟨hDV hz, hcl hz⟩)
  set E := P201.fu σ with hE
  have hEU : E ≤ U := h2.trans inf_le_right
  have hDE : D ≤ E := subset_closure.trans h1
  have hED : gv (E : Set ℂ) φ ≤ gv (D : Set ℂ) φ + δ :=
    (greenCov_mono (W := E) (V := V) (h2.trans inf_le_left) hVb φ').trans hV
  obtain ⟨N, hN⟩ := fu_good σ
  obtain ⟨u₀, a, hu₀, ha, hd⟩ := dense hU hEU N hN φ hδ0
  obtain ⟨u, hu, hud⟩ := inner_approx hU hDU φ hδ0
  -- the variance of `φ - lap u` in `E`
  have hneg : tsupport (-u : Test U) ⊆ (D : Set ℂ) := by
    have : tsupport (-u : Test U) = tsupport u := tsupport_neg (u : ℂ → ℝ)
    rwa [this]
  have e0 : φ - lapT U u = φ + lapT U (-u) := by rw [map_neg, sub_eq_add_neg]
  have k1 : gv (E : Set ℂ) (φ - lapT U u) ≤ 2 * δ := by
    have a1 := gv_lap hU hDU φ (-u) hneg
    have a2 := gv_lap hU hEU φ (-u) (hneg.trans hDE)
    rw [← e0] at a1 a2
    linarith
  have k2 : gv (E : Set ℂ) (φ - lapT U u₀) ≤ δ := by
    have a1 : gv (E : Set ℂ) (φ - lapT U u₀) = gv (E : Set ℂ) (φ - (lapT U u₀ + a)) := by
      refine P201.gv_congr E fun z hz => ?_
      show φ z - lapT U u₀ z = φ z - (lapT U u₀ z + a z)
      rw [image_eq_zero_of_notMem_tsupport fun h => ha h hz, add_zero]
    rw [a1]
    exact (P201.gv_mono hU hEU le_rfl _).trans hd
  have k3 : gv (points U) (lapT U (u₀ - u)) ≤ 6 * δ := by
    have hsu : tsupport (u₀ - u : Test U) ⊆ (E : Set ℂ) :=
      (tsupport_sub (u₀ : ℂ → ℝ) u).trans (union_subset hu₀ (hu.trans hDE))
    have a1 : gv (points U) (lapT U (u₀ - u)) = gv (E : Set ℂ) (lapT U (u₀ - u)) :=
      (green_lap (adm hU) hEU _ hsu).symm
    have a2 : lapT U (u₀ - u) = (φ - lapT U u) + -(φ - lapT U u₀) := by rw [map_sub]; abel
    have a3 := gv_two hU hEU (φ - lapT U u) (-(φ - lapT U u₀))
    rw [P201.gv_neg] at a3
    rw [a1, a2]; linarith
  refine ⟨u, a, hu, ha.trans (compl_subset_compl.2 hDE), ?_⟩
  have e1 : φ - (lapT U u + a) = (φ - (lapT U u₀ + a)) + lapT U (u₀ - u) := by rw [map_sub]; abel
  have a3 := gv_two hU (W := U) le_rfl (φ - (lapT U u₀ + a)) (lapT U (u₀ - u))
  rw [e1]
  refine a3.trans ?_
  have : ε = 14 * δ := by rw [hδ]; ring
  change gv (points U) _ ≤ _ at hd
  change 2 * gv (points U) _ + 2 * gv (points U) _ ≤ _
  linarith

end CriticalFK.P1235
