import CriticalFK.P225Meas
import CriticalFK.P225Tail

/-!
# P225: countably many pairs of regions

`Idx V`: two regions `O ⊆ O'` of the plane and three open sets of the sphere, all of a countable family. `Adm j T`: the countably many
conditions on the chart and the range of the code `T` under which `O, O'` are a pair `Reg2`. `exists_adm`: there is such a pair as soon as
the closed range, seen in the chart, is bounded away from infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib S11

attribute [local instance] CurveBorel.sph_secondCountable

/-- A pair of regions with witnesses. -/
structure Idx (V : Window) where
  O : Set ℂ
  O' : Set ℂ
  A : Set Sph
  A' : Set Sph
  B : Set Sph
  hO : O ∈ fins ℂ
  hO' : O' ∈ fins ℂ
  hA : A ∈ fins Sph
  hA' : A' ∈ fins Sph
  hB : B ∈ fins Sph
  zero : (0 : ℂ) ∈ O
  bdd : Bornology.IsBounded O
  sub : closure O ⊆ O'
  subA : closure A ⊆ A'
  subB : closure B ⊆ onSphere V

instance (V : Window) : Countable (Idx V) := by
  have h1 : Countable (fins ℂ) := fins_countable.to_subtype
  have h2 : Countable (fins Sph) := fins_countable.to_subtype
  let F : Idx V → fins ℂ × fins ℂ × fins Sph × fins Sph × fins Sph := fun j => (⟨j.O, j.hO⟩, ⟨j.O', j.hO'⟩, ⟨j.A, j.hA⟩, ⟨j.A', j.hA'⟩, ⟨j.B, j.hB⟩)
  refine Function.Injective.countable (f := F) fun j j' h => ?_
  obtain ⟨O, O', A, A', B, _⟩ := j
  obtain ⟨P, P', C, C', D, _⟩ := j'
  simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- A countable dense part. -/
theorem exists_dense (S : Set ℂ) : ∃ D : Set ℂ, D.Countable ∧ D ⊆ S ∧ S ⊆ closure D := by
  obtain ⟨D, h1, h2, h3⟩ := (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  exact ⟨D, h2, h1, h3⟩

def dn (S : Set ℂ) : Set ℂ := (exists_dense S).choose
theorem dn_countable (S : Set ℂ) : (dn S).Countable := (exists_dense S).choose_spec.1
theorem dn_sub (S : Set ℂ) : dn S ⊆ S := (exists_dense S).choose_spec.2.1
theorem dn_dense (S : Set ℂ) : S ⊆ closure (dn S) := (exists_dense S).choose_spec.2.2

variable {V : Window}

/-- The admissible codes of a pair. -/
def Adm (j : Idx V) (T : ProtectionCode) : Prop :=
  (∀ z ∈ dn (frontier j.O ∩ {z | 0 ≤ z.im}), T.chart (pt z) ∈ j.A) ∧ (∀ z ∈ dn (j.O' ∩ {z | 0 ≤ z.im}), T.chart (pt z) ∈ j.B) ∧
    Disjoint j.A' (onSphere T.rangeWindow)

theorem image_dn {φ : SphereMap} (hφ : ContinuousOn φ (closure half)) {S : Set ℂ} (hS : S ⊆ {z | 0 ≤ z.im}) {A : Set Sph}
    (h : ∀ z ∈ dn S, φ (pt z) ∈ A) {z : ℂ} (hz : z ∈ S) : φ (pt z) ∈ closure A := by
  have h1 : ContinuousWithinAt (fun z => φ (pt z)) (dn S) z := by
    refine ((hφ _ (N14_1.mem_closure_half_of_im (hS hz))).comp (OnePoint.continuous_coe.continuousWithinAt (s := {z : ℂ | 0 ≤ z.im}))
      fun w hw => N14_1.mem_closure_half_of_im hw).mono ((dn_sub S).trans hS)
  exact closure_mono (image_subset_iff.2 h) (h1.mem_closure_image (dn_dense S hz))

theorem Adm.reg {j : Idx V} {T : ProtectionCode} (h : Adm j T) (hφ : ContinuousOn T.chart (closure half)) :
    Reg2 T.chart V (closure (onSphere T.rangeWindow)) j.O j.O' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fins_open j.hO, fins_open j.hO', j.zero, j.bdd, j.sub, fun z hz hz' => ?_, fun z hz hz' hm => ?_⟩
  · exact j.subB (image_dn hφ inter_subset_right h2 ⟨hz, hz'⟩)
  · have h4 := j.subA (image_dn hφ inter_subset_right h1 ⟨hz, hz'⟩)
    exact disjoint_left.1 (h3.closure_right (fins_open j.hA')) h4 hm

/-- **There is an admissible pair.** -/
theorem exists_adm {T : ProtectionCode} (hA : ChordChart T.chart (onSphere T.domain) T.source T.target)
    (hrV : closure (points T.rangeWindow) ⊆ points V) (htar : T.target ∉ closure (onSphere T.rangeWindow))
    (hsrc : T.source ∈ onSphere T.rangeWindow) {M : ℝ}
    (hM : ∀ z : ℂ, 0 ≤ z.im → ∀ w : ℂ, T.chart (pt z) = pt w → pt w ∈ closure (onSphere T.rangeWindow) → ‖w‖ ≤ M) : ∃ j : Idx V, Adm j T := by
  obtain ⟨⟨hA1, hA2⟩, hA0, hAp⟩ := hA
  set φ := T.chart with hφ
  set Q := closure (onSphere T.rangeWindow) with hQ
  have hcH : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hc : ContinuousOn (fun z => φ (pt z)) {z : ℂ | 0 ≤ z.im} :=
    hA2.comp OnePoint.continuous_coe.continuousOn fun z hz => N14_1.mem_closure_half_of_im hz
  have hVo := onSphere_open V
  have hQV : ∀ w : ℂ, pt w ∈ Q → pt w ∈ onSphere V := fun w hw => by
    have h1 : w ∈ pt ⁻¹' closure (pt '' points T.rangeWindow) := hw
    exact ⟨w, hrV ((OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image _).symm.subset h1), rfl⟩
  -- the part of the closed range which is seen in the chart
  let N : Set Sph := pt '' closedBall (0 : ℂ) M
  have hN : IsClosed N := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  let C : Set ℂ := {z | 0 ≤ z.im} ∩ (fun z => φ (pt z)) ⁻¹' (Q ∩ N)
  have hCc : IsClosed C := hc.preimage_isClosed_of_isClosed hcH (isClosed_closure.inter hN)
  have hCb : IsCompact C := by
    have h1 : ContinuousWithinAt φ (closure half) pole := hA2 _ N1_1.pole_mem_closure_half
    have h2 : ∀ᶠ p in 𝓝[closure half] pole, φ p ∈ Qᶜ := h1.eventually (isClosed_closure.isOpen_compl.mem_nhds (by rw [hAp]; exact htar))
    obtain ⟨W, hW, hWp, hW'⟩ := mem_nhdsWithin.1 h2
    have h3 : IsCompact (pt ⁻¹' W)ᶜ := (OnePoint.isOpen_iff_of_mem hWp).1 hW |>.2
    refine h3.of_isClosed_subset hCc fun z hz hz' => ?_
    exact hW' ⟨hz', N14_1.mem_closure_half_of_im hz.1⟩ hz.2.1
  have h0C : (0 : ℂ) ∈ C := by
    obtain ⟨w, hw, e⟩ := hsrc
    have h1 : φ (pt 0) = pt w := hA0.trans e.symm
    have h2 : pt w ∈ Q := subset_closure ⟨w, hw, rfl⟩
    refine ⟨show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl, show φ (pt 0) ∈ Q ∩ N from ?_⟩
    rw [h1]
    exact ⟨h2, w, by simpa using hM 0 le_rfl w h1 h2, rfl⟩
  obtain ⟨G, hG, hG'⟩ := (_root_.continuousOn_iff'.1 hc) _ hVo
  have hG1 : ∀ z : ℂ, 0 ≤ z.im → (z ∈ G ↔ φ (pt z) ∈ onSphere V) := fun z hz =>
    ⟨fun h => (hG'.symm.subset ⟨h, hz⟩).1, fun h => (hG'.subset ⟨h, hz⟩).1⟩
  have hCG : C ⊆ G := fun z hz => (hG1 z hz.1).2 (by
    obtain ⟨w, -, e⟩ := hz.2.2
    rw [← show pt w = φ (pt z) from e]
    exact hQV w (by rw [show pt w = φ (pt z) from e]; exact hz.2.1))
  obtain ⟨O', hO', h1, h2, h3⟩ := exists_fins_closure hCb hG hCG
  obtain ⟨O, hO, h4, h5, h6⟩ := exists_fins_closure hCb (fins_open hO') h1
  -- the witnesses
  have k1 : IsCompact ((fun z => φ (pt z)) '' (frontier O ∩ {z | 0 ≤ z.im})) :=
    ((h6.of_isClosed_subset isClosed_frontier frontier_subset_closure).inter_right hcH).image_of_continuousOn (hc.mono inter_subset_right)
  have k2 : (fun z => φ (pt z)) '' (frontier O ∩ {z | 0 ≤ z.im}) ⊆ Qᶜ := by
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩ hq
    have a1 : φ (pt z) ∈ onSphere V := (hG1 z hz0).1 (h2 (subset_closure (h5 (frontier_subset_closure hz))))
    obtain ⟨w, -, e⟩ := a1
    have e' : φ (pt z) = pt w := e.symm
    have a2 : z ∈ C := ⟨hz0, hq, w, by simpa using hM z hz0 w e' (by rw [← e']; exact hq), e⟩
    rw [(fins_open hO).frontier_eq] at hz
    exact hz.2 (h4 a2)
  obtain ⟨A', hA', a1, a2⟩ := exists_fins k1 isClosed_closure.isOpen_compl k2
  obtain ⟨A, hA, a3, a4, -⟩ := exists_fins_closure k1 (fins_open hA') a1
  have k3 : IsCompact ((fun z => φ (pt z)) '' (closure O' ∩ {z | 0 ≤ z.im})) :=
    (h3.inter_right hcH).image_of_continuousOn (hc.mono inter_subset_right)
  obtain ⟨B, hB, b1, b2, -⟩ := exists_fins_closure k3 hVo (by
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩; exact (hG1 z hz0).1 (h2 hz))
  refine ⟨⟨O, O', A, A', B, hO, hO', hA, hA', hB, h4 h0C, h6.isBounded.subset subset_closure, h5, a4, b2⟩, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · exact a3 ⟨z, dn_sub _ hz, rfl⟩
  · obtain ⟨h7, h8⟩ := dn_sub _ hz
    exact b1 ⟨z, ⟨subset_closure h7, h8⟩, rfl⟩
  · exact disjoint_left.2 fun p hp hp' => a2 hp (subset_closure hp')

/-! ### Measurability -/

section
attribute [local instance] CurveBorel.sphMetric PathMeasurable.sph_borel

theorem measurable_code : Measurable fun T : ProtectionCode =>
    (T.domain, T.chart, T.source, T.target, T.mean, T.incoming, T.flankWidth, T.rangeWindow, T.targetCutoff, T.innerCollar, T.outerCollar) :=
  comap_measurable _

theorem measurable_chart (p : Sph) : Measurable fun T : ProtectionCode => T.chart p :=
  (measurable_pi_apply p).comp measurable_code.snd.fst
theorem measurable_source : Measurable fun T : ProtectionCode => T.source := measurable_code.snd.snd.fst
theorem measurable_mean : Measurable fun T : ProtectionCode => T.mean := measurable_code.snd.snd.snd.snd.fst
theorem measurable_incoming : Measurable fun T : ProtectionCode => T.incoming := measurable_code.snd.snd.snd.snd.snd.fst
theorem measurable_width (s : Side) : Measurable fun T : ProtectionCode => T.flankWidth s :=
  (measurable_pi_apply s).comp measurable_code.snd.snd.snd.snd.snd.snd.fst
theorem measurable_range : Measurable fun T : ProtectionCode => T.rangeWindow := measurable_code.snd.snd.snd.snd.snd.snd.snd.fst

theorem measurableSet_disjoint {A : Set Sph} (hA : IsOpen A) : MeasurableSet {T : ProtectionCode | Disjoint A (onSphere T.rangeWindow)} := by
  have h1 := (measurable_range (measurableSet_meets (hA.preimage OnePoint.continuous_coe))).compl
  convert h1 using 1
  ext T
  simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, not_nonempty_iff_eq_empty]
  rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem, eq_empty_iff_forall_notMem]
  constructor
  · rintro h z ⟨h1, h2⟩; exact h _ ⟨h1, z, h2, rfl⟩
  · rintro h _ ⟨h1, z, h2, rfl⟩; exact h z ⟨h1, h2⟩

theorem measurableSet_adm (j : Idx V) : MeasurableSet {T | Adm j T} := by
  have h1 : ∀ {S : Set ℂ} {A : Set Sph}, IsOpen A → MeasurableSet {T : ProtectionCode | ∀ z ∈ dn S, T.chart (pt z) ∈ A} := fun {S A} hA => by
    simp only [ofPred_forall]
    exact MeasurableSet.biInter (dn_countable S) fun z _ => measurable_chart _ hA.measurableSet
  exact (h1 (fins_open j.hA)).inter ((h1 (fins_open j.hB)).inter (measurableSet_disjoint (fins_open j.hA')))

theorem measurableSet_source : MeasurableSet {T : ProtectionCode | T.source ∈ onSphere T.rangeWindow} := by
  have e : {T : ProtectionCode | T.source ∈ onSphere T.rangeWindow} =
      ⋃ B ∈ TopologicalSpace.countableBasis ℂ, {T | T.source ∈ pt '' B} ∩ {T | B ⊆ points T.rangeWindow} := by
    ext T
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨z, hz, e⟩
      obtain ⟨B, hB, h1, h2⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open hz T.rangeWindow.isOpen
      exact ⟨B, hB, ⟨z, h1, e⟩, h2⟩
    · rintro ⟨B, -, ⟨z, hz, e⟩, h⟩; exact ⟨z, h hz, e⟩
  rw [e]
  refine MeasurableSet.biUnion (TopologicalSpace.countable_countableBasis ℂ) fun B hB => ?_
  have hBo := (TopologicalSpace.isBasis_countableBasis ℂ).isOpen hB
  exact (measurable_source (OnePoint.isOpenEmbedding_coe.isOpenMap _ hBo).measurableSet).inter (measurable_range (measurableSet_subset hBo))
end

end CriticalFK.P225
