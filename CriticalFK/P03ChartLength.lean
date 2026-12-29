import CriticalFK.P03SphereExtension

/-! Curve lengths and internal distances commute with a regular chart. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P03

theorem chart_curveLength {U : Window} (d : P02.Distance U)
    (c : ST2.SphereDistance) (j : U → ST2.Sphere)
    (h : ∀ x y, ENNReal.ofReal (c (j x, j y)) = d (x, y))
    (γ : C(unitInterval, U)) (ρ : C(unitInterval, ST2.Sphere))
    (he : ∀ t, ρ t = j (γ t)) : ST2.curveLength c ρ = P02.curveLength d γ := by
  unfold ST2.curveLength P02.curveLength
  congr 1
  funext n
  congr 1
  funext t
  congr 1
  funext ht
  congr 1
  funext h0
  congr 1
  funext hn
  apply Finset.sum_congr rfl
  intro i hi
  rw [he, he, h]

theorem chart_internalDistance {U : Window} (d : P02.Distance U)
    (c : ST2.SphereDistance) (j : U → ST2.Sphere) (hj : IsEmbedding j)
    (h : ∀ x y, ENNReal.ofReal (c (j x, j y)) = d (x, y))
    (A : Set U) (x y : U) :
    ST2.internalDistance c (j '' A) (j x) (j y) = P02.internalDistance d A x y := by
  apply le_antisymm
  · refine le_iInf fun γ => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hA => ?_
    let ρ : C(unitInterval, ST2.Sphere) := ⟨j ∘ γ, hj.continuous.comp γ.continuous⟩
    have hρ0 : ρ 0 = j x := congrArg j h0
    have hρ1 : ρ 1 = j y := congrArg j h1
    have hρA : ∀ t, ρ t ∈ j '' A := fun t => ⟨γ t, hA t, rfl⟩
    exact (iInf_le_of_le ρ <| iInf_le_of_le hρ0 <| iInf_le_of_le hρ1 <|
      iInf_le_of_le hρA le_rfl).trans_eq (chart_curveLength d c j h γ ρ (fun _ => rfl))
  · refine le_iInf fun ρ => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hA => ?_
    let v : unitInterval → U := fun t => Classical.choose (hA t)
    have hvA : ∀ t, v t ∈ A := fun t => (Classical.choose_spec (hA t)).1
    have hv : ∀ t, j (v t) = ρ t := fun t => (Classical.choose_spec (hA t)).2
    have hvcont : Continuous v := hj.isInducing.continuous_iff.mpr (by
      have he : j ∘ v = ρ := funext hv
      rw [he]
      exact ρ.continuous)
    let γ : C(unitInterval, U) := ⟨v, hvcont⟩
    have hγ0 : γ 0 = x := hj.injective ((hv 0).trans h0)
    have hγ1 : γ 1 = y := hj.injective ((hv 1).trans h1)
    exact (iInf_le_of_le γ <| iInf_le_of_le hγ0 <| iInf_le_of_le hγ1 <|
      iInf_le_of_le hvA le_rfl).trans_eq
        (chart_curveLength d c j h γ ρ (fun t => (hv t).symm)).symm

theorem regular_sphere_length (d : P02.Distance S01.sampledPlaneWindow)
    (hd : P02.IsLocalLengthMetric d) (c : ST2.SphereDistance)
    (h : ∀ x y : S01.sampledPlaneWindow,
      ENNReal.ofReal (c (pt (x : ℂ), pt (y : ℂ))) = d (x, y)) :
    ∀ x ∈ ST2.punctured, ∀ y ∈ ST2.punctured,
      ST2.internalDistance c ST2.punctured x y = ENNReal.ofReal (c (x, y)) := by
  intro x hx y hy
  obtain ⟨u, rfl⟩ := regular_chart_surjective ⟨x, hx⟩
  obtain ⟨v, rfl⟩ := regular_chart_surjective ⟨y, hy⟩
  have hr : (fun z : S01.sampledPlaneWindow => pt (z : ℂ)) '' univ = ST2.punctured := by
    rw [image_univ, regular_pt_range]
  rw [← hr, chart_internalDistance d c _ regular_pt_embedding h, hd.length, h]

end CriticalFK.P03
