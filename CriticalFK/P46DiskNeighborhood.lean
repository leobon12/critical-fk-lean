import CriticalFK.P46ChartPatches
import CriticalFK.P46LocalLength

/-! Rational chart pairs form a local base away from the tracked points and cylinder ends. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P46
open P02 ST2

theorem transition_pt_of_relation {k : ℕ} (a b : Fin 3 → Fin k) (p : Fin k → ℂ)
    {ψ : ℂ → ℂ} {z : ℂ}
    (he : finiteChart a p (pt (ψ z)) = finiteChart b p (pt z)) :
    finiteTransition a b p (pt z) = pt (ψ z) := by
  change (finiteChart a p).symm (finiteChart b p (pt z)) = _
  rw [← he, Homeomorph.symm_apply_apply]

theorem planeTransition_of_relation {k : ℕ} (a b : Fin 3 → Fin k) (p : Fin k → ℂ)
    {ψ : ℂ → ℂ} {z : ℂ}
    (he : finiteChart a p (pt (ψ z)) = finiteChart b p (pt z)) :
    planeMap (finiteTransition a b p) z = ψ z := by
  rw [planeMap, transition_pt_of_relation a b p he]
  rfl

theorem rational_chart_neighborhood {k : ℕ} (a b : Fin 3 → Fin k) (p : Fin k → ℂ)
    (hp : Function.Injective p) (hp0 : ∀ i, p i ≠ 0)
    (U V : Window) (ψ : ℂ → ℂ) (hm : MapsTo ψ (points V) (points U))
    (he : ∀ z ∈ points V, finiteChart a p (pt (ψ z)) = finiteChart b p (pt z))
    (hmarks : ∀ z ∈ points U, ∀ i, finiteChart a p (pt z) ≠ pt (p i))
    {z : ℂ} (hz : z ∈ points V)
    (hzinf : finiteChart b p (pt z) ≠ pole) (hz0 : finiteChart b p (pt z) ≠ pt 0) :
    ∃ r s : P02.RationalDisk, 0 < r.2.2 ∧ 0 < s.2.2 ∧
      z ∈ points (P02.diskWindow s) ∧
      Metric.closedBall (P02.diskCenter r) (r.2.2 : ℝ) ⊆ points U ∧
      Metric.closedBall (P02.diskCenter s) (s.2.2 : ℝ) ⊆ points V ∧
      GoodChartPair a b (P02.diskWindow r) (P02.diskWindow s) p := by
  let K : Set Sphere := insert pole (insert (pt 0) (range (fun i => pt (p i))))
  have hK : IsClosed K := ((finite_range (fun i => pt (p i))).insert (pt 0) |>.insert pole).isClosed
  have hFa : Continuous (fun w : ℂ => finiteChart a p (pt w)) :=
    (finiteChart a p).continuous.comp OnePoint.continuous_coe
  let O : Set ℂ := points U ∩ (fun w => finiteChart a p (pt w)) ⁻¹' Kᶜ
  have hO : IsOpen O := U.isOpen.inter (hK.isOpen_compl.preimage hFa)
  have hzO : ψ z ∈ O := by
    refine ⟨hm hz, ?_⟩
    change finiteChart a p (pt (ψ z)) ∉ K
    rw [he z hz]
    rintro (h | h | ⟨i, hi⟩)
    · exact hzinf h
    · exact hz0 h
    · exact hmarks (ψ z) (hm hz) i ((he z hz).trans hi.symm)
  obtain ⟨r, hr, hzr, hclR⟩ := exists_rational_disk hO hzO
  let T : Set ℂ := points V ∩ (fun w => finiteTransition a b p (pt w)) ⁻¹'
    (pt '' points (P02.diskWindow r))
  have hT : IsOpen T := V.isOpen.inter
    ((OnePoint.isOpenMap_coe _ (P02.diskWindow r).isOpen).preimage
      ((finiteTransition a b p).continuous.comp OnePoint.continuous_coe))
  have hzT : z ∈ T := ⟨hz, ⟨ψ z, hzr, (transition_pt_of_relation a b p (he z hz)).symm⟩⟩
  obtain ⟨s, hs, hzs, hclS⟩ := exists_rational_disk hT hzT
  have hcr : closure (points (P02.diskWindow r)) ⊆ Metric.closedBall (P02.diskCenter r) (r.2.2 : ℝ) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hcs : closure (points (P02.diskWindow s)) ⊆ Metric.closedBall (P02.diskCenter s) (s.2.2 : ℝ) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  refine ⟨r, s, hr, hs, hzs, fun w hw => (hclR hw).1,
    fun w hw => (hclS hw).1, hp, hp0, ?_, fun w hw => (hclS (hcs hw)).2⟩
  intro w hw
  have h := (hclR (hcr hw)).2
  exact ⟨fun he => h (Or.inl he), fun he => h (Or.inr (Or.inl he)),
    fun i he => h (Or.inr (Or.inr ⟨i, he.symm⟩))⟩

end CriticalFK.P46
