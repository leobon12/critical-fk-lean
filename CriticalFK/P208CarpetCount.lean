import CriticalFK.P208CountWindows

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P208
open S10 P202

/-- A null carpet cannot fill a nonempty open domain. -/
theorem off_nonempty_of_null {U : Window} (hU : (points U).Nonempty) {A : Layer}
    (hn : volume (A.trace ∩ points U) = 0) : (points (P201.off U A)).Nonempty := by
  by_contra h
  have hs : points U ⊆ A.trace := by
    intro z hz
    by_contra hzA
    exact h ⟨z, hz, hzA⟩
  rw [inter_eq_self_of_subset_right hs] at hn
  exact U.isOpen.measure_ne_zero volume hU hn

/-- A conull field property descends through a finite field/layer
disintegration. The claim is about the original field marginal. -/
theorem fibre_ae_of_field_ae {U : Window} {P : Measure (Fld U × Layer)}
    [IsFiniteMeasure P] {R : Fld U → Prop}
    (h : ∀ᵐ T ∂P.map Prod.fst, R T) :
    ∀ᵐ A ∂P.map Prod.snd, ∀ᵐ T ∂fibre U P A, R T := by
  have := P223.layer_standardBorel
  have : Nonempty (Fld U × Layer) := ⟨(0, emptyLayer)⟩
  have hh : ∀ᵐ x ∂P.map Prod.swap, R x.2 :=
    ae_map_of measurable_swap (ae_of_ae_map measurable_fst.aemeasurable h)
  rw [← fibre_joint] at hh
  exact Measure.ae_ae_of_ae_compProd hh

/-- Counts eligible for a revealed carpet are constant in its Gaussian
field fibre when eligibility places them outside every compact fresh
test. Only countably many local versions are descended. The full count
may have infinite expected mass, but must be finite almost surely. -/
theorem fibre_carpet_count_constant {U : Window} (hU : ZBAdmissible U)
    (hne : (points U).Nonempty) {c a b : ℝ}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P)
    {Z : Type} [MeasurableSpace Z]
    [MeasurableSpace.CountableOrCountablyGenerated (Fld U) Z]
    (K : Kernel (Fld U) Z)
    (hfin : ∀ᵐ T ∂P.map Prod.fst, K T univ < ∞)
    (E : Layer → Set Z) (hE : ∀ A, MeasurableSet (E A))
    (V : Finset (ℕ × ℕ) → Set Z) (hV : ∀ F, MeasurableSet (V F))
    (hsub : ∀ A F, kb F ⊆ points (P201.off U A) → E A ⊆ V F)
    (hlocal : ∀ F, ∃ C : Window, C ≤ U ∧
      Disjoint (points C) (points (fb F)) ∧
      ∃ L : Kernel (Fld C) Z, ∀ᵐ T ∂P.map Prod.fst,
        (K.restrict (hV F)) T = L (restrictField C T)) :
    ∀ᵐ A ∂P.map Prod.snd, ∃ ν : Measure Z, IsFiniteMeasure ν ∧
      ∀ᵐ T ∂fibre U P A, (K.restrict (hE A)) T = ν := by
  have := P223.layer_standardBorel
  have : Nonempty (Fld U × Layer) := ⟨(0, emptyLayer)⟩
  choose C hCU hCB L hL using hlocal
  have hlocals := ae_all_iff.2 fun F => fibre_ae_of_field_ae (hL F)
  have hchars : ∀ᵐ A ∂P.map Prod.snd,
      P201.Chars (fibre U P A) (layerMean U A) (P201.off U A) :=
    ae_map_of measurable_snd (P202.fibre_char hU hP)
  have hvalid : ∀ᵐ A ∂P.map Prod.snd, ValidLayer U A ∧
      volume (A.trace ∩ points U) = 0 ∧ IsConnected (A.trace ∪ (points U)ᶜ) ∧
      ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b :=
    ae_map_of measurable_snd hP.2.2.1
  filter_upwards [hchars, hvalid, fibre_ae_of_field_ae hfin, hlocals]
    with A hchar hA hf hl
  apply gaussian_count_constant_of_rational_collars hU (P201.off_le U A)
    (off_nonempty_of_null hne hA.2.1) (locInt_layerMean hA.2.2.2 _)
    (layerMean_harmonic U A) hchar (K.restrict (hE A))
  · filter_upwards [hf] with T hT
    exact (Measure.restrict_le_self (s := E A) univ).trans_lt hT
  · intro F hF
    refine ⟨C F, hCU F, hCB F, (L F).restrict (hE A), ?_⟩
    filter_upwards [hl F] with T hT
    simp only [Kernel.restrict_apply]
    rw [← hT, Kernel.restrict_apply, Measure.restrict_restrict (hE A),
      inter_eq_left.mpr (hsub A F hF)]

end CriticalFK.P208
