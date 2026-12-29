import CriticalFK.P888Plan

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1003
open S49 ST3 P719 P467 P610 S44

/-- Joint change of chart, retaining the original perimeter as a parameter. -/
def Transport : Prop := S41.C1 → S41.C2 → ∀ (s : Side) (σ : List ℕ), σ ≠ [] →
  ∀ Ψ : ℝ × MDuo → ℝ≥0∞, Measurable Ψ →
    ∫⁻ p in At s σ, Ψ (total p.1.1, content s σ p) ∂markedLaw =
      ∫⁻ x, (mc s σ x).elim 0 (fun z =>
        areaMean (fun p => Ψ (total x.1, p)) (Reader.level s σ.length z.2)) ∂S44.duoLaw

/-- Singleton conditioning extended to jointly measurable perimeter tests. -/
def Conditional : Prop := S41.C1 → S41.C2 → ∀ (s : Side) (σ : List ℕ), σ ≠ [] →
  ∀ Ψ : ℝ × S44.Duo → ℝ≥0∞, Measurable Ψ →
    ∫⁻ x, (mc s σ x).elim 0 (fun z => Ψ (total x.1, z.2)) ∂S44.duoLaw =
      ∫⁻ x, (mc s σ x).elim 0 (fun z =>
        ∫⁻ y, Ψ (total x.1, y)
          ∂kd 2 (S41.heights (cellValue s σ.length) (cellValue s σ.length))
            (S41.sideLens 2 z.2.1)) ∂S44.duoLaw

theorem outline (ht : Transport) (hc : Conditional) : P888.Gap4 := by
  intro c1 c2 V mV hV s σ hσ Φ mΦ
  let Ψ : ℝ × MDuo → ℝ≥0∞ := fun p => Φ (p.1, V p.2)
  have mΨ : Measurable Ψ := mΦ.comp (measurable_fst.prodMk (mV.comp measurable_snd))
  let J : ℝ × S44.Duo → ℝ≥0∞ := fun p =>
    areaMean (fun z => Ψ (p.1, z)) (zeroLevel (cellValue s σ.length) p.2)
  have mJ : Measurable J := by
    let K : Kernel (ℝ × S44.Duo) ℂ := areaKernel.comap Prod.snd measurable_snd
    have m : Measurable (fun p : (ℝ × S44.Duo) × ℂ => Ψ (p.1.1, (p.1.2, p.2))) :=
      mΨ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have mi := Measurable.lintegral_kernel_prod_right' (κ := K) m
    exact mi.comp (measurable_fst.prodMk
      ((measurable_zeroLevel _).comp measurable_snd))
  change (∫⁻ p in At s σ, Ψ (total p.1.1, content s σ p) ∂markedLaw) = _
  rw [ht c1 c2 s σ hσ Ψ mΨ]
  change (∫⁻ x, (mc s σ x).elim 0 (fun z => J (total x.1, z.2)) ∂S44.duoLaw) = _
  rw [hc c1 c2 s σ hσ J mJ]
  apply lintegral_congr_ae
  filter_upwards [cell_lengths_transfer c1 c2 s hσ (hV (cellValue s σ.length)),
    tree_ok c1 c2] with x hx ht
  rw [← cell_mc ht s hσ]
  cases he : S44.cell s x σ with
  | none => rfl
  | some z =>
    change (∫⁻ y, areaMean (fun p => Φ (total x.1, V p))
      (zeroLevel (cellValue s σ.length) y)
      ∂kd 2 (S41.heights (cellValue s σ.length) (cellValue s σ.length))
        (S41.sideLens 2 z.duo.1)) = _
    exact hx (nd z) (by rw [← cell_mc ht s hσ, he]; rfl)
      (fun y => Φ (total x.1, y)) (mΦ.comp (measurable_const.prodMk measurable_id))

end CriticalFK.P1003
#print axioms CriticalFK.P1003.outline
