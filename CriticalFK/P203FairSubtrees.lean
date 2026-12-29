import CriticalFK.P203FairExtension

/-! The first-layer signs remain fair after retaining the full oriented
descendant trees in finitely many cells. The observation contains every
depth of those subtrees, rather than only finitely many generations. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10 P38

def directedSubtrees {m : ℕ} (U : Window) (c : ℝ) (j : Fin m → ℕ)
    (h : Fld U) : Fin m → WallSystem :=
  fun k => eraseLevels (signedSubtreeSystem U c h [j k])

theorem measurable_directedSubtrees (hF : S43.U6_1a)
    {U : Window} (hU : Bornology.IsBounded (points U))
    (c : ℝ) {m : ℕ} (j : Fin m → ℕ) : Measurable (directedSubtrees U c j) := by
  apply measurable_pi_iff.2
  intro k
  exact measurable_eraseLevels.comp
    ((measurable_signedSubtreeSystem hF.1 hU [j k]).comp
      (measurable_const.prodMk measurable_id))

theorem fair_signs_with_directedSubtrees (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) {c : ℝ} (hfair : S43.FairLabels U c)
    {n m : ℕ} (I : Layer → Fin n → ℕ) (hIm : Measurable I)
    (hIt : ∀ A A', A.trace = A'.trace → I A = I A')
    (j : Fin m → ℕ) (hj : Function.Injective j)
    {B : Set Layer} (hB : MeasurableSet B)
    (hBt : ∀ A A', A.trace = A'.trace → (A ∈ B ↔ A' ∈ B))
    (hIi : ∀ A ∈ B, Function.Injective (I A))
    (hIa : ∀ A ∈ B, ∀ k, CellIndex U A (I A k))
    (hja : ∀ A ∈ B, ∀ k, CellIndex U A (j k))
    (ε : Fin n → Bool) {D : Set (Fin m → WallSystem)} (hD : MeasurableSet D) :
    gffLaw U (fun _ => c) {h | rootLayer U c h ∈ B ∧
      (fun k => layerSign c (rootLayer U c h) (I (rootLayer U c h) k)) = ε ∧
      directedSubtrees U c j h ∈ D} =
    (1 / 2 : ℝ≥0∞) ^ n *
      gffLaw U (fun _ => c) {h | rootLayer U c h ∈ B ∧ directedSubtrees U c j h ∈ D} := by
  letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
  let G : Set (Fld U) := {h | ∀ (n : ℕ) (i : Fin n → ℕ),
    Function.Injective i → (∀ k, CellIndex U (rootLayer U c h) (i k)) →
    (P202.fibre U (signedRootCoupling U c) (rootLayer U c h)).map
      (directedSubtrees U c i) =
    Measure.pi (fun k => (gffLaw (cell U (rootLayer U c h) (i k)) (fun _ => 0)).map
      (directedDiskSystem (cell U (rootLayer U c h) (i k)) 0))}
  have hG : ∀ᵐ h ∂gffLaw U (fun _ => c), h ∈ G :=
    fibre_directedSubtrees_product hF hU c
  refine fair_signs_with_observation hF hU hfair (directedSubtrees U c j)
    (measurable_directedSubtrees hF hU.2 c j) I hIm hIt hB hBt hIi hIa hG ?_ ε hD
  intro h hh k hk ht hb
  have hbk := (hBt _ _ ht).1 hb
  rw [hh m j hj (hja _ hb), hk m j hj (hja _ hbk)]
  congr 1
  funext a
  rw [cell_of_trace_eq U ht]

end CriticalFK.P203
