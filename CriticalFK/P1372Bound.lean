import CriticalFK.P1372Nested
import CriticalFK.P1209Avg
import CriticalFK.P1317Average

/-! P1372: the averaged error of the two records, weighted by the disc of the side. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
open InteractingSLE (hittingSigma)
open InteractingSLE.GFF InteractingSLE.LocalSets
namespace CriticalFK.P1372
open S10 P801 P1209
open P25 (dn dn_pos rn rn_lt kap fub)
open P25.Disc (mass)
open P1187 (up errF errFL measurable_errF side_one up_rel)

/-- The averaged error of the finer mean against the coarser one. -/
def avg (k n : ℕ) (z : ℂ) (η ρ : ℝ) (S A O : Window) (r : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, P25.W ρ (up (lft n) S) z y * errFL η η⁻¹ (up (lft n) A) (up (lft n) O)
    (fun y => r (P1183.bk (rationalPoint k) (y - lft n))) y

variable {Ω : Type} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {k n : ℕ} {V : Ω → S10.Wall} {s : Side} {D : Set Ω} {A O : Ω → Window}
  {X M₀ M₂ : PlaneTest → Ω → ℝ} {v₀ v₂ : Ω → ℂ → ℝ} {r : Ω × ℂ → ℝ}

/-- The same for the random windows. -/
def ravg (k n : ℕ) (V : Ω → S10.Wall) (s : Side) (D : Set Ω) (A O : Ω → Window) (r : Ω × ℂ → ℝ)
    (z : ℂ) (η ρ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  avg k n z η ρ (WA k n D V s ω) (cut k D A ω) (cut k D O ω) fun x => r (ω, x)

theorem Two.measurable_ravg (T : Two k n 𝒢 𝒥 P V s D A O X M₀ M₂ v₀ v₂ r) (z : ℂ) (η ρ : ℝ) :
    Measurable (ravg k n V s D A O r z η ρ) := by
  have h := T.le1.trans T.le2
  have h1 : Measurable[_, hittingSigma] fun ω => up (lft n) (WA k n D V s ω) :=
    (P1187.measurable_up _).comp (measurable_WA k n s (T.mV.mono h le_rfl) (h _ T.mD))
  have h2 : Measurable[_, hittingSigma] fun ω => up (lft n) (cut k D A ω) :=
    (P1187.measurable_up _).comp (measurable_cut k (h _ T.mD) (T.mA.mono h le_rfl))
  have h3 : Measurable[_, hittingSigma] fun ω => up (lft n) (cut k D O ω) :=
    (P1187.measurable_up _).comp (measurable_cut k (h _ T.mD) (T.mO.mono T.le2 le_rfl))
  have h4 := (P25.measurable_W h1 (fun ω => up_rel _ _) ρ z).mul
    (Measurable.liminf fun i => measurable_errF h2 (fun ω => up_rel _ _) h3
      (fun ω => up_rel _ _) (measurable_dr (k := k) (n := n) T.mr) (dn_pos i) η η⁻¹)
  exact h4.lintegral_prod_right'

theorem Two.bound [IsProbabilityMeasure P]
    (T : Two k n 𝒢 𝒥 P V s D A O X M₀ M₂ v₀ v₂ r) (z : ℂ) {η : ℝ}
    (hη : 0 < η) {ρ : ℝ} (hρ : ρ < 1) :
    ∫⁻ ω, ravg k n V s D A O r z η ρ ω ∂P ≤ kap η η⁻¹ * mass (ball 0 ρ) := by
  have h := T.le1.trans T.le2
  have h1 : Measurable[𝒢, hittingSigma] fun ω => up (lft n) (WA k n D V s ω) :=
    (P1187.measurable_up _).comp (measurable_WA k n s T.mV T.mD)
  have h2 : Measurable[𝒢, hittingSigma] fun ω => up (lft n) (cut k D A ω) :=
    (P1187.measurable_up _).comp (measurable_cut k T.mD T.mA)
  have h3 : Measurable[𝒥, hittingSigma] fun ω => up (lft n) (cut k D O ω) :=
    (P1187.measurable_up _).comp (measurable_cut k (T.le1 _ T.mD) T.mO)
  have mw := measurable_dr (k := k) (n := n) T.mr
  have hk : kap η η⁻¹ ≠ ⊤ := by
    unfold kap
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have b1 := fub (P := P) (w := fun p : Ω × ℂ => P25.W ρ (up (lft n) (WA k n D V s p.1)) z p.2)
    (e := fun i p => errF (dn i) (dn_pos i) η η⁻¹ (up (lft n) (cut k D A p.1))
      (up (lft n) (cut k D O p.1)) (fun y => dr k n r (p.1, y)) p.2)
    (P25.measurable_W (h1.mono h le_rfl) (fun ω => up_rel _ _) ρ z)
    (fun i => measurable_errF (h2.mono h le_rfl) (fun ω => up_rel _ _) (h3.mono T.le2 le_rfl)
      (fun ω => up_rel _ _) mw (dn_pos i) η η⁻¹) hk fun i y =>
      side_one T.nested T.le1 h2 (fun ω => up_rel _ _) h3 (fun ω => up_rel _ _) mw T.le2 hη η⁻¹
        (dn_pos i) ((@P25.measurable_W Ω 𝒢 _ h1 (fun ω => up_rel _ _) ρ z).comp
          (@measurable_prodMk_right Ω ℂ 𝒢 _ y)) y
  refine b1.trans (mul_le_mul_right ?_ _)
  calc _ ≤ ∫⁻ _, mass (ball 0 ρ) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [T.geo] with ω hω
        refine P25.lintegral_W (up_rel _ _).2 (fun y hy => ?_) hρ
        by_cases hL : ω ∈ D ∧ sid (rationalPoint k) (V ω) s ≤ dsk n
        · have e : WA k n D V s ω = sid (rationalPoint k) (V ω) s := ite_eq_left hL
          rw [e] at hy ⊢
          exact simply_up (hω hL.1).1 hL.2 y hy
        · have e : WA k n D V s ω = ⊥ := ite_eq_right hL
          rw [e, P1187.compl_up] at hy
          exact hy.2.elim
    _ = _ := by simp

theorem Two.envelope [IsProbabilityMeasure P]
    (T : Two k n 𝒢 𝒥 P V s D A O X M₀ M₂ v₀ v₂ r) (z : ℂ) :
    P1317.Envelope P fun a j => ravg k n V s D A O r z (dn a) (rn j) := by
  refine ⟨fun a j => T.measurable_ravg z _ _, 4 + 4 * Real.exp (Real.log 48 / 2), by positivity,
    fun a j => (T.bound z (dn_pos a) (rn_lt j)).trans (le_of_eq ?_)⟩
  have hd := dn_pos a
  rw [kap, inv_inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  congr 2; ring

end CriticalFK.P1372
