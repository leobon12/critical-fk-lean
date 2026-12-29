import CriticalFK.P206Disintegrate
import IGBlueprint.Lib.N30_2PairLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! Measurable recovery from fibrewise coupling rigidity. The geometric
criterion may be checked separately for each mark; no jointly measurable
choice of conformal charts is required. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
namespace CriticalFK.P206
open Lib.N30_2PairLaw

theorem recovers_field_of_conditional_rigidity
    {Ω A Q : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace Q] [StandardBorelSpace Q]
    (P : Measure Ω) [IsFiniteMeasure P]
    (a : Ω → A) (H : Ω → PlaneField)
    (ha : AEMeasurable a P) (hH : AEMeasurable H P)
    (q : PlaneField → Q) (hq : Measurable q)
    {U : Window} (F : PlaneField → Fld U) (hF : Measurable F)
    (K : Kernel A PlaneField) [IsMarkovKernel K]
    (hj : P.map (fun x => (a x, H x)) = (P.map a).compProd K)
    (hrigid : ∀ᵐ b ∂P.map a, ∀ ν : Measure (PlaneField × PlaneField),
      ν.map Prod.fst = K b → ν.map Prod.snd = K b →
      (∀ᵐ p ∂ν, q p.1 = q p.2) → ∀ᵐ p ∂ν, F p.1 = F p.2) :
    Recovers P (fun x => (a x, q (H x))) (F ∘ H) := by
  let := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  let : Nonempty PlaneField := ⟨0⟩
  let R := fun x => (a x, q (H x))
  have hR : AEMeasurable R P := ha.prodMk (hq.comp_aemeasurable hH)
  let μ := pairedLaw P R H
  let T : (A × Q) × (PlaneField × PlaneField) → A := fun x => x.1.1
  have hT : Measurable T := measurable_fst.fst
  have hl : μ.map (fun x => (T x, x.2.1)) = P.map (fun x => (a x, H x)) := by
    have he := congrArg (fun m : Measure ((A × Q) × PlaneField) =>
      m.map (fun x => (x.1.1, x.2))) (pairedLaw_fst hR hH)
    rw [Measure.map_map (measurable_fst.fst.prodMk measurable_snd)
      (measurable_fst.prodMk measurable_snd.fst),
      AEMeasurable.map_map_of_aemeasurable
        (measurable_fst.fst.prodMk measurable_snd).aemeasurable (hR.prodMk hH)] at he
    exact he
  have hr : μ.map (fun x => (T x, x.2.2)) = P.map (fun x => (a x, H x)) := by
    have he := congrArg (fun m : Measure ((A × Q) × PlaneField) =>
      m.map (fun x => (x.1.1, x.2))) (pairedLaw_snd hR hH)
    rw [Measure.map_map (measurable_fst.fst.prodMk measurable_snd)
      (measurable_fst.prodMk measurable_snd.snd),
      AEMeasurable.map_map_of_aemeasurable
        (measurable_fst.fst.prodMk measurable_snd).aemeasurable (hR.prodMk hH)] at he
    exact he
  have hμ : μ.map T = P.map a := by
    have he := congrArg (fun m : Measure (A × PlaneField) => m.map Prod.fst) hl
    rw [Measure.map_map measurable_fst (hT.prodMk measurable_snd.fst),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        (ha.prodMk hH)] at he
    exact he
  let L := condDistrib Prod.snd T μ
  have hL : μ.map (fun x => (T x, x.2)) = (P.map a).compProd L := by
    rw [← hμ]
    exact (compProd_map_condDistrib hT.aemeasurable measurable_snd.aemeasurable).symm
  have hLl : L.map Prod.fst =ᵐ[P.map a] K := by
    apply Kernel.ae_eq_of_compProd_eq
    rw [Measure.compProd_map measurable_fst, ← hL,
      Measure.map_map (measurable_id.prodMap measurable_fst)
        (hT.prodMk measurable_snd)]
    exact hl.trans hj
  have hLr : L.map Prod.snd =ᵐ[P.map a] K := by
    apply Kernel.ae_eq_of_compProd_eq
    rw [Measure.compProd_map measurable_snd, ← hL,
      Measure.map_map (measurable_id.prodMap measurable_snd)
        (hT.prodMk measurable_snd)]
    exact hr.trans hj
  have hrecord (j : PlaneField × PlaneField → PlaneField) (hj' : Measurable j)
      (he : μ.map (fun x => (x.1, j x.2)) = P.map (fun x => (R x, H x))) :
      ∀ᵐ x ∂μ, x.1.2 = q (j x.2) := by
    have hm : MeasurableSet {x : (A × Q) × PlaneField | x.1.2 = q x.2} :=
      measurableSet_eq_fun measurable_fst.snd (hq.comp measurable_snd)
    have hgood : ∀ᵐ x ∂P.map (fun x => (R x, H x)), x.1.2 = q x.2 :=
      (ae_map_iff (hR.prodMk hH) hm).mpr (.of_forall fun _ => rfl)
    rw [← he] at hgood
    exact ae_of_ae_map (measurable_fst.prodMk (hj'.comp measurable_snd)).aemeasurable hgood
  have heq : ∀ᵐ x ∂μ, q x.2.1 = q x.2.2 := by
    filter_upwards [hrecord Prod.fst measurable_fst (pairedLaw_fst hR hH),
      hrecord Prod.snd measurable_snd (pairedLaw_snd hR hH)] with x hx hy
    exact hx.symm.trans hy
  have hqset : MeasurableSet {p : PlaneField × PlaneField | q p.1 = q p.2} :=
    measurableSet_eq_fun (hq.comp measurable_fst) (hq.comp measurable_snd)
  have heqL : ∀ᵐ b ∂P.map a, ∀ᵐ p ∂L b, q p.1 = q p.2 := by
    apply Measure.ae_ae_of_ae_compProd (p := fun x : A × (PlaneField × PlaneField) =>
      q x.2.1 = q x.2.2)
    rw [← hL]
    exact (ae_map_iff (hT.prodMk measurable_snd).aemeasurable
      (measurable_snd hqset)).mpr heq
  have hdiag : ∀ᵐ x ∂(P.map a).compProd L, F x.2.1 = F x.2.2 := by
    apply (Measure.ae_compProd_iff
      (measurableSet_eq_fun (hF.comp measurable_snd.fst)
        (hF.comp measurable_snd.snd))).mpr
    filter_upwards [hrigid, hLl, hLr, heqL] with b hb hbl hbr hbq
    apply hb (L b) _ _ hbq
    · simpa only [Kernel.map_apply _ measurable_fst] using hbl
    · simpa only [Kernel.map_apply _ measurable_snd] using hbr
  rw [← hL] at hdiag
  apply recovers_field_of_pairedLaw_eq hR hH hF
  exact ae_of_ae_map (hT.prodMk measurable_snd).aemeasurable hdiag

/-- The recovery uses only null sets, so the marking marginal may be
sigma-finite (or merely s-finite). An equivalent finite marking measure
retains exactly the same conditional field kernels. -/
theorem recovers_field_of_conditional_rigidity_sfinite
    {Ω A Q : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace Q] [StandardBorelSpace Q]
    (P : Measure Ω) (a : Ω → A) (H : Ω → PlaneField)
    (ha : AEMeasurable a P) (hH : AEMeasurable H P) [SFinite (P.map a)]
    (q : PlaneField → Q) (hq : Measurable q)
    {U : Window} (F : PlaneField → Fld U) (hF : Measurable F)
    (K : Kernel A PlaneField) [IsMarkovKernel K]
    (hj : P.map (fun x => (a x, H x)) = (P.map a).compProd K)
    (hrigid : ∀ᵐ b ∂P.map a, ∀ ν : Measure (PlaneField × PlaneField),
      ν.map Prod.fst = K b → ν.map Prod.snd = K b →
      (∀ᵐ p ∂ν, q p.1 = q p.2) → ∀ᵐ p ∂ν, F p.1 = F p.2) :
    Recovers P (fun x => (a x, q (H x))) (F ∘ H) := by
  let ν := P.map a
  let M := ν.toFinite.compProd K
  have hMf : M.map Prod.fst = ν.toFinite := Measure.fst_compProd _ _
  have hMj : M.map (fun x => (x.1, x.2)) = (M.map Prod.fst).compProd K := by
    rw [hMf]
    exact Measure.map_id
  have hg : ∀ᵐ b ∂M.map Prod.fst, ∀ η : Measure (PlaneField × PlaneField),
      η.map Prod.fst = K b → η.map Prod.snd = K b →
      (∀ᵐ p ∂η, q p.1 = q p.2) → ∀ᵐ p ∂η, F p.1 = F p.2 := by
    rw [hMf, ae_toFinite]
    exact hrigid
  obtain ⟨_, g, hgm, hge⟩ := recovers_field_of_conditional_rigidity
    M Prod.fst Prod.snd measurable_fst.aemeasurable measurable_snd.aemeasurable
    q hq F hF K hMj hg
  have he : ∀ᵐ x ∂ν.compProd K, g (x.1, q x.2) = F x.2 :=
    ((absolutelyContinuous_toFinite ν).compProd_left K).ae_le hge
  rw [← hj] at he
  exact ⟨ha.prodMk (hq.comp_aemeasurable hH), g, hgm,
    ae_of_ae_map (ha.prodMk hH) he⟩

end CriticalFK.P206
