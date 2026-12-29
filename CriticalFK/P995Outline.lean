import CriticalFK.P893Plan
import CriticalFK.P625Flat

/-! Two steps for transporting the critical measures across a given patch. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P995
open S49 ST3

/-- Covariance of the genuine critical limits on real Borel subsets of a patch. -/
def RealCovariance : Prop :=
  ∀ (h : PField) (D A B : Set ℂ) (u : P721.FlatSide h D A)
    (v : P721.FlatSide h D B) (p : P893.Patch u v),
    ∀ C ⊆ p.I, MeasurableSet C →
      S04.boundaryCritical u.W u.I (chg 2 u.W u.f h) C =
        S04.boundaryCritical v.W v.I (chg 2 v.W v.f h) (p.g '' C)

/-- Transport needs continuity and injectivity only where the measures live. -/
def SupportedTransport : Prop :=
  ∀ (μ ν : Measure ℝ) (I J K : Set ℝ) (a b : ℝ → ℂ) (g : ℝ → ℝ),
    MeasurableSet I → MeasurableSet J → MeasurableSet K → K ⊆ I →
    μ Iᶜ = 0 → ν Jᶜ = 0 →
    ContinuousOn a I → ContinuousOn b J → InjOn a I → InjOn b J →
    MapsTo g K J → EqOn (b ∘ g) a K →
    (∀ C ⊆ K, MeasurableSet C → μ C = ν (g '' C)) →
    (μ.map a).restrict (a '' K) = (ν.map b).restrict (a '' K)

theorem covariance_of_steps (hr : RealCovariance) (ht : SupportedTransport) :
    P893.Gap2 := by
  intro h D A B u v p
  have cu : ContinuousOn (fun x : ℝ => u.f x) u.I :=
    u.cont.comp Complex.continuous_ofReal.continuousOn
      (fun x hx => Or.inr ⟨x, hx, rfl⟩)
  have cv : ContinuousOn (fun x : ℝ => v.f x) v.I :=
    v.cont.comp Complex.continuous_ofReal.continuousOn
      (fun x hx => Or.inr ⟨x, hx, rfl⟩)
  have iu : InjOn (fun x : ℝ => u.f x) u.I := by
    intro x hx y hy he
    exact Complex.ofReal_injective
      (u.inj (Or.inr ⟨x, hx, rfl⟩) (Or.inr ⟨y, hy, rfl⟩) he)
  have iv : InjOn (fun x : ℝ => v.f x) v.I := by
    intro x hx y hy he
    exact Complex.ofReal_injective
      (v.inj (Or.inr ⟨x, hx, rfl⟩) (Or.inr ⟨y, hy, rfl⟩) he)
  have he := ht _ _ u.I v.I p.I (fun x : ℝ => u.f x)
    (fun x : ℝ => v.f x) p.g u.edge.1.measurableSet v.edge.1.measurableSet
    p.edge.1.measurableSet p.subset (u.good.spec u.edge.1).1
    (v.good.spec v.edge.1).1 cu cv iu iv
    (fun x hx => (p.chart.2.2 x hx).1) p.boundary (hr h D A B u v p)
  simpa only [P721.FlatSide.length, Measure.restrict_smul, P893.Patch.arc] using
    congrArg (fun m : Measure ℂ => ENNReal.ofReal (S04.boundaryScale 2) • m) he

/-- Borel tests of the physical measures reduce to Borel tests on the source edge. -/
theorem supportedTransport_of : SupportedTransport := by
  intro μ ν I J K a b g mI mJ mK hKI hμ hν ca cb ia ib hg he hc
  have ma := P625.aem_supported mI hμ ca
  have mb := P625.aem_supported mJ hν cb
  have mArc := mK.image_of_continuousOn_injOn (ca.mono hKI) (ia.mono hKI)
  apply Measure.ext
  intro E mE
  let C := a ⁻¹' E ∩ K
  have mC : MeasurableSet C := by
    have hm := ((ca.mono hKI).measurable_piecewise
      (continuousOn_const (c := (0 : ℂ))) mK) mE
    have eqC : C = (K.piecewise a (fun _ => 0)) ⁻¹' E ∩ K := by
      ext x
      by_cases hx : x ∈ K <;> simp [C, hx]
    rw [eqC]
    exact hm.inter mK
  have preA : a ⁻¹' (E ∩ a '' K) ∩ I = C := by
    ext x
    constructor
    · rintro ⟨⟨hxE, ⟨y, hy, hay⟩⟩, hxI⟩
      have hxy := ia (hKI hy) hxI hay
      exact ⟨hxE, hxy ▸ hy⟩
    · rintro ⟨hxE, hxK⟩
      exact ⟨⟨hxE, x, hxK, rfl⟩, hKI hxK⟩
  have preB : b ⁻¹' (E ∩ a '' K) ∩ J = g '' C := by
    ext y
    constructor
    · rintro ⟨⟨hyE, ⟨x, hxK, hax⟩⟩, hyJ⟩
      have hgxy : g x = y := ib (hg hxK) hyJ ((he hxK).trans hax)
      refine ⟨x, ⟨?_, hxK⟩, hgxy⟩
      change a x ∈ E
      rw [hax]
      exact hyE
    · rintro ⟨x, ⟨hxE, hxK⟩, rfl⟩
      have eb : b (g x) = a x := he hxK
      refine ⟨⟨?_, x, hxK, eb.symm⟩, hg hxK⟩
      rw [eb]
      exact hxE
  rw [Measure.restrict_apply mE, Measure.restrict_apply mE,
    Measure.map_apply_of_aemeasurable ma (mE.inter mArc),
    Measure.map_apply_of_aemeasurable mb (mE.inter mArc)]
  calc
    μ (a ⁻¹' (E ∩ a '' K)) = μ (a ⁻¹' (E ∩ a '' K) ∩ I) :=
      (measure_inter_conull hμ).symm
    _ = μ C := congrArg μ preA
    _ = ν (g '' C) := hc C inter_subset_right mC
    _ = ν (b ⁻¹' (E ∩ a '' K) ∩ J) := congrArg ν preB.symm
    _ = ν (b ⁻¹' (E ∩ a '' K)) := measure_inter_conull hν

/-- The two pullbacks agree on the smaller window, so edge covariance applies. -/
theorem realCovariance_of : RealCovariance := by
  intro h D A B u v p C hC mC
  have fields : restrictField p.W (chg 2 u.W u.f h) =
      chg 2 p.W p.ψ (chg 2 v.W v.f h) := by
    rw [S03S2.rest_chg 2 u.conf p.sub, chg_comp 2 v.conf p.chart.1]
    exact S03S2.chg_congr' 2 p.bulk.symm h
  exact P223.edge_global u.edge v.edge ⟨u.good.lim, u.good.good⟩
    ⟨v.good.lim, v.good.good⟩ p.sub p.subset p.chart fields hC mC

theorem Gap2_of : CriticalFK.P893.Gap2 :=
  covariance_of_steps realCovariance_of supportedTransport_of

end CriticalFK.P995

#print axioms CriticalFK.P995.covariance_of_steps
#print axioms CriticalFK.P995.supportedTransport_of
#print axioms CriticalFK.P995.realCovariance_of
#print axioms CriticalFK.P995.Gap2_of
