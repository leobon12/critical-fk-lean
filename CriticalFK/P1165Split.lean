import CriticalFK.P1165Record
import CriticalFK.P201Splice
import CriticalFK.P209Loops
import CriticalFK.P209Single

/-! P1165: the bounded side of the wall of a node is its cell, and the character of a layer splits
at a cell. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1165
open S10 P38 P201 P203

/-- A connected open set whose boundary is the wall fills a side which it meets. -/
theorem side_eq {T A B D : Set Sph} (h : P209.TwoSides T A B) (hD : IsOpen D)
    (hne : D.Nonempty) (hf : frontier D = T) (hs : D ⊆ A) : D = A := by
  refine Subset.antisymm hs ?_
  obtain ⟨x, hx⟩ := hne
  refine h.connA.isPreconnected.subset_of_closure_inter_subset hD ⟨x, hs hx, hx⟩ ?_
  rintro y ⟨hy, hyA⟩
  by_contra hn
  refine h.disjA.le_bot ⟨hyA, ?_⟩
  rw [← hf, frontier, hD.interior_eq]
  exact ⟨hy, hn⟩

/-- The side of a valid wall which is a given bounded cell. -/
theorem side_cell {W : S10.Wall} (hW : W.Valid) {V : Window}
    (hc : IsPreconnected (points V)) {q : ℂ} (hq : q ∈ points V)
    (hT : W.loop.trace = frontier (onSphere V)) :
    (W.leftPoint = pole → W.right = onSphere V) ∧
      (W.leftPoint = pt q → W.left = onSphere V) := by
  have h2 := P209.wall_sides hW
  have hD : IsOpen (onSphere V) := P202.isOpen_onSphere _
  have hcD : IsPreconnected (onSphere V) := hc.image _ OnePoint.continuous_coe.continuousOn
  have hne : (onSphere V).Nonempty := ⟨pt q, mem_image_of_mem _ hq⟩
  have hd : Disjoint (onSphere V) W.loop.trace := by
    rw [hT]; exact (disjoint_frontier_iff_isOpen.2 hD).symm
  have hl : W.leftPoint ∈ W.left := mem_connectedComponentIn hW.2
  constructor
  · intro hp
    have hn : pole ∉ onSphere V := by
      rintro ⟨z, _, hz⟩
      exact OnePoint.coe_ne_infty z hz
    rcases h2.side_of hcD hd with hs | hs
    · have he := side_eq h2 hD hne hT.symm hs
      rw [hp, ← he] at hl
      exact (hn hl).elim
    · exact (side_eq h2.symm hD hne hT.symm hs).symm
  · intro hp
    rcases h2.side_of hcD hd with hs | hs
    · exact (side_eq h2 hD hne hT.symm hs).symm
    · rw [hp] at hl
      exact (h2.disj.le_bot ⟨hl, hs (mem_image_of_mem _ hq)⟩).elim

theorem preimage_onSphere (V : Window) : (pt ⁻¹' onSphere V : Set ℂ) = points V :=
  Set.preimage_image_eq _ OnePoint.coe_injective

/-- The two sides have disjoint windows. -/
theorem sideWindow_disjoint {W : S10.Wall} (hW : W.Valid) :
    Disjoint (points (sideWindow W .left)) (points (sideWindow W .right)) := by
  rw [P209.points_sideWindow hW, P209.points_sideWindow hW]
  exact (P209.wall_sides hW).disj.preimage pt

theorem cis_mul_charGaussian (x m v : ℝ) :
    cis x * charGaussian m v = charGaussian (x + m) v := by
  unfold cis charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The character of a revealed layer. -/
def layerChar (U : Window) (φ : Test U) (A : Layer) : ℂ :=
  charGaussian (∫ z, layerMean U A z * φ z) (greenCov (points U \ A.trace) φ φ)

theorem measurable_layerChar {U : Window} (hU : Bornology.IsBounded (points U)) (φ : Test U) :
    Measurable (layerChar U φ) := meas_charL hU φ

theorem norm_layerChar_le {U : Window} (hU : Bornology.IsBounded (points U)) (φ : Test U)
    (A : Layer) : ‖layerChar U φ A‖ ≤ 1 :=
  P202.norm_charGaussian_le _ (gv_nonneg hU (off_le U A) φ)

theorem integrable_mean {U : Window} {A : Layer} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n, idx (off U A) n → |A.label n| ≤ B) (φ : Test U) :
    Integrable (fun z => layerMean U A z * φ z) :=
  (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).bdd_mul (c := B)
    (P202.measurable_layerMean_z U A).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact mean_abs hB h z)

/-- **A layer character splits at a cell.** -/
theorem layerChar_split {U : Window} (hU : Bornology.IsBounded (points U)) {A : Layer} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ n, idx (off U A) n → |A.label n| ≤ B) (k : ℕ) (φ ψ : Test U)
    (hφ : ∀ z ∈ points (cel (off U A) k), φ z = 0)
    (hψ : ∀ z ∉ points (cel (off U A) k), ψ z = 0) :
    layerChar U (φ + ψ) A = layerChar U φ A *
      charGaussian (A.label k * ∫ z, ψ z) (greenCov (points (cel (off U A) k)) ψ ψ) := by
  let V := cel (off U A) k
  let D := rest (off U A) k
  have hW := off_le U A
  have hD : D ≤ U := fun z hz => hW hz.1
  have hV : V ≤ U := (cel_le _ _).trans hW
  have hDV : Disjoint (D : Set ℂ) V :=
    disjoint_left.2 fun z h1 h2 => h1.2 (mem_cel.1 h2).2.1
  have hWe : (off U A : Set ℂ) = (D : Set ℂ) ∪ V := by
    ext z
    refine ⟨fun hz => ?_, fun hz => hz.elim (fun h => h.1) fun h => cel_le _ _ h⟩
    by_cases hi : ix (off U A) z = k
    · have hv := mem_cel_ix hz; rw [hi] at hv; exact Or.inr hv
    · exact Or.inl ⟨hz, hi⟩
  have hz0 (O : Window) (χ : Test U) (hχ : ∀ z ∈ (O : Set ℂ), χ z = 0) :
      gv (O : Set ℂ) χ = 0 := by
    have e : gv (O : Set ℂ) χ = gv (O : Set ℂ) ((0 : ℝ) • χ) := gv_congr O fun z hz => by
      show _ = (0 : ℝ) * _
      rw [hχ z hz, zero_mul]
    rw [e, gv_smul]; ring
  have hψD : ∀ z ∈ (D : Set ℂ), ψ z = 0 := fun z hz => hψ z fun hv => hDV.le_bot ⟨hz, hv⟩
  have g1 : gv (off U A : Set ℂ) (φ + ψ) = gv (D : Set ℂ) φ + gv (V : Set ℂ) ψ := by
    rw [hWe, gv_union hU hDV hD hV]
    congr 1
    · exact gv_congr D fun z hz => by show φ z + ψ z = φ z; rw [hψD z hz, add_zero]
    · exact gv_congr V fun z hz => by show φ z + ψ z = ψ z; rw [hφ z hz, zero_add]
  have g2 : gv (off U A : Set ℂ) φ = gv (D : Set ℂ) φ := by
    rw [hWe, gv_union hU hDV hD hV, hz0 V φ hφ, add_zero]
  have m1 : ∫ z, layerMean U A z * (φ + ψ) z =
      (∫ z, layerMean U A z * φ z) + A.label k * ∫ z, ψ z := by
    rw [← integral_const_mul, ← integral_add (integrable_mean hB h φ)]
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show layerMean U A z * (φ z + ψ z) = layerMean U A z * φ z + A.label k * ψ z
      by_cases hz : z ∈ V
      · have hm : layerMean U A z = A.label k := by
          obtain ⟨h1, h2, -⟩ := mem_cel.1 hz
          rw [layerMean_eq, ite_eq_left h1, h2]
        rw [hm]; ring
      · rw [hψ z hz]; ring
    · exact (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul _
  show charGaussian _ (gv (off U A : Set ℂ) (φ + ψ)) =
    charGaussian _ (gv (off U A : Set ℂ) φ) * charGaussian _ (gv (V : Set ℂ) ψ)
  rw [g1, g2, m1]
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end CriticalFK.P1165
