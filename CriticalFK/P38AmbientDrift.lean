import CriticalFK.P38LayerDrift
import CriticalFK.P38CutMass

/-! The layer drift for one fixed ambient test, including tests which do
not vanish near the boundary of the current cell. Cutoffs and Fatou's
lemma justify its use at every level of the nesting. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

def windowEnergy {U : Window} (a : ℝ) (φ : Test U) (V : Window) : ℝ :=
  P201.gv (points (V ⊓ U)) φ + a ^ 2 * testMass φ V ^ 2

def ambientLayerCost {U : Window} (a : ℝ) (φ : Test U) (V : Window) (A : Layer) : ℝ :=
  P201.gv (points (P201.off V A ⊓ U)) φ + 2 * a ^ 2 * cellSquareMass φ V A

theorem measurable_windowEnergy {U : Window} (hU : Bornology.IsBounded (points U))
    (a : ℝ) (φ : Test U) : Measurable (windowEnergy a φ) :=
  (P201.meas_gv hU φ).add (((measurable_testMass φ).pow_const 2).const_mul _)

theorem measurable_ambientLayerCost {U : Window} (hU : Bornology.IsBounded (points U))
    (a : ℝ) (φ : Test U) :
    Measurable fun p : Window × Layer => ambientLayerCost a φ p.1 p.2 :=
  ((P201.meas_gv hU φ).comp P201.meas_off).add
    ((measurable_cellSquareMass φ).const_mul _)

theorem windowEnergy_nonneg {U : Window} (hU : Bornology.IsBounded (points U))
    (a : ℝ) (φ : Test U) (V : Window) : 0 ≤ windowEnergy a φ V :=
  add_nonneg (P201.gv_nonneg hU inf_le_right φ) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem ambientLayerCost_nonneg {U : Window} (hU : Bornology.IsBounded (points U))
    (a : ℝ) (φ : Test U) (V : Window) (A : Layer) : 0 ≤ ambientLayerCost a φ V A :=
  add_nonneg (P201.gv_nonneg hU inf_le_right φ)
    (mul_nonneg (by positivity) (cellSquareMass_nonneg φ V A))

theorem tendsto_layerCost_cut {U V : Window} (hU : Bornology.IsBounded (points U))
    (hV : V ≤ U) {χ : ℕ → ℂ → ℝ} (hc : P201.Cut V χ) (a : ℝ)
    {φ : Test U} (hφ : ∀ z, 0 ≤ φ z) (A : Layer) :
    Tendsto (fun j => layerCost a (P201.nearV hc φ j) A) atTop
      (𝓝 (ambientLayerCost a φ V A)) := by
  have hg := P201.gv_near hU hc φ hV (P201.off_le V A)
  have hm := (tendsto_cellSquareMass_cut hc hφ A).const_mul (2 * a ^ 2)
  unfold layerCost ambientLayerCost
  rw [inf_eq_left.2 ((P201.off_le V A).trans hV)]
  have he (j : ℕ) : P201.gv (points V \ A.trace) (P201.nearV hc φ j) =
      P201.gv (points (P201.off V A)) (P201.near hc φ j) := rfl
  simp_rw [he]
  exact hg.add hm

theorem ambient_layer_drift {U V : Window} (hU : Bornology.IsBounded (points U))
    (hV : V ≤ U) {c a : ℝ} (ha : 0 < a) {P : Measure (Fld V × Layer)}
    (hP : TwoValuedCoupling V c a a P) {φ : Test U} (hφ : ∀ z, 0 ≤ φ z) :
    ∫⁻ x, ENNReal.ofReal (ambientLayerCost a φ V x.2) ∂P ≤
      ENNReal.ofReal (windowEnergy a φ V) := by
  obtain ⟨χ, hc⟩ := P201.exists_cut V
  let f : ℕ → Fld V × Layer → ℝ≥0∞ :=
    fun j x => ENNReal.ofReal (layerCost a (P201.nearV hc φ j) x.2)
  let b : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal
    (P201.gv (points V) (P201.nearV hc φ j) + a ^ 2 * (∫ z, P201.nearV hc φ j z) ^ 2)
  have hf (j : ℕ) : Measurable (f j) :=
    ((measurable_layerCost (hU.subset hV) a _).comp measurable_snd).ennreal_ofReal
  have hb (j : ℕ) : (∫⁻ x, f j x ∂P) ≤ b j :=
    layer_drift (hU.subset hV) ha hP (fun z => mul_nonneg (hc.nonneg j z) (hφ z))
  have ht (x : Fld V × Layer) :
      Tendsto (fun j => f j x) atTop (𝓝 (ENNReal.ofReal (ambientLayerCost a φ V x.2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_layerCost_cut hU hV hc a hφ x.2)
  have hbt : Tendsto b atTop (𝓝 (ENNReal.ofReal (windowEnergy a φ V))) := by
    have hg := P201.gv_near hU hc φ hV le_rfl
    have hm := ((tendsto_integral_cut hc φ).pow 2).const_mul (a ^ 2)
    unfold b windowEnergy
    rw [inf_eq_left.2 hV]
    have he (j : ℕ) : P201.gv (points V) (P201.nearV hc φ j) =
        P201.gv (points V) (P201.near hc φ j) := rfl
    simp_rw [he]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hg.add hm)
  calc
    _ = ∫⁻ x, liminf (fun j => f j x) atTop ∂P :=
      lintegral_congr fun x => (ht x).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ x, f j x ∂P) atTop := lintegral_liminf_le hf
    _ ≤ liminf b atTop := Filter.liminf_le_liminf (Eventually.of_forall hb)
    _ = _ := hbt.liminf_eq

theorem ambientLayerCost_eq_child_energy {U V : Window}
    (hU : Bornology.IsBounded (points U)) (hV : V ≤ U) (a : ℝ)
    {φ : Test U} (hφ : ∀ z, 0 ≤ φ z) (A : Layer) :
    ENNReal.ofReal (ambientLayerCost a φ V A) =
      ∑' i, (ENNReal.ofReal (windowEnergy a φ (cell V A i)) +
        ENNReal.ofReal (a ^ 2 * testMass φ (cell V A i) ^ 2)) := by
  have hc (i : ℕ) : cell V A i ≤ U := (P202.cell_le' V A i).trans hV
  have hg := green_hasSum hU hc (fun _ _ h => cells_disjoint V A h) φ
  rw [iUnion_cell] at hg
  have hm := (summable_sq_of_nonneg (fun i => testMass_nonneg hφ (cell V A i))
    (hasSum_cellMass_ambient φ V A).summable).mul_left (a ^ 2)
  have he : Summable fun i => windowEnergy a φ (cell V A i) := by
    simpa only [windowEnergy, inf_eq_left.2 (hc _)] using hg.summable.add hm
  rw [ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg
    (fun i => windowEnergy_nonneg hU a φ (cell V A i)) he,
    ← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hm,
    ← ENNReal.ofReal_add (tsum_nonneg fun i => windowEnergy_nonneg hU a φ (cell V A i))
      (tsum_nonneg fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  congr 1
  simp only [windowEnergy, inf_eq_left.2 (hc _)]
  rw [hg.summable.tsum_add hm, hg.tsum_eq, tsum_mul_left]
  unfold ambientLayerCost cellSquareMass
  rw [inf_eq_left.2 ((P201.off_le V A).trans hV)]
  change P201.gv (points V \ A.trace) φ + 2 * a ^ 2 * _ = _
  ring

#print axioms ambient_layer_drift

end CriticalFK.P38
