import CriticalFK.P25Contain
import InteractingSLE.Spec.Sec7.Lemma72CLocal

/-! P25: local sets in the half-plane with means tested through the set: containment and equality,
with only the conditional independence of the two sets given the field. -/
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H greenH zeroGFFTestCov)
open LQGMetric (DistOn TestOn IsZeroBoundaryGFF measurable_distOn_apply CondIndepEv)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P25
universe u
variable {Ω : Type u} {𝒢 𝒢' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h gA gB : Ω → DistOn upperHalfPlaneOpens} {A B : Ω → Set ℂ}
  {vA vB : Ω → ℂ → ℝ}

theorem LSet.harmonicDist (hA : LSet 𝒢 P h A gA vA) :
    ∀ᵐ ω ∂P, IsHarmonicDistOn (gA ω) (H \ A ω) := by
  filter_upwards [hA.harm, hA.eq] with ω h1 h2 using ⟨vA ω, h1, h2⟩

theorem LSet.isLocalSet (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P)
    (hA : LSet 𝒢 P h A gA vA) : IsLocalSet A h P :=
  Sec7.Lemma72C.isLocalSet_of_isCondZeroBoundaryGFF hA.le hA.meas hh.measurable hA.gm
    (Eventually.of_forall hA.rel) hA.harmonicDist hA.cond

/-- The record can be replaced by the germs. -/
theorem LSet.toGerm (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P) (hA : LSet 𝒢 P h A gA vA) :
    ∃ g, LSet (germSigma A h) P h A g vA ∧ ∀ ψ, ∀ᵐ ω ∂P, g ω ψ = gA ω ψ := by
  have mA : Measurable[mΩ, hittingSigma] A := hA.meas.mono hA.le le_rfl
  have hl := hA.isLocalSet hh
  obtain ⟨g, hg⟩ := IsLocalSet.exists_isLocalSetMean hh mA hl
  have he := germ_eq hh mA hA.rel hl hA.le hA.meas hA.gm hA.harmonicDist hA.cond hg
  refine ⟨g, ⟨germSigma_le mA hh.measurable,
    measurable_iff_comap_le.2 (comap_le_germSigma A h), hA.rel, hg.1, hg.2.2, hA.harm, ?_,
    hA.cells⟩, he⟩
  have := ae_forall_apply_eq_of_bump (T₁ := g) (T₂ := gA) (O := fun ω => H \ A ω)
    (Eventually.of_forall fun ω => ⟨(hA.rel ω).2, sdiff_subset⟩) hg.2.1 hA.harmonicDist
    fun x δ hδ hB => (he _).mono fun ω h _ => h
  filter_upwards [this, hA.eq] with ω h1 h2 φ hφ
  rw [h1 φ hφ, h2 φ hφ]

/-- The set of the union, with a record which contains the germs of both sets. -/
theorem LSet.union (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P)
    (hA : LSet (germSigma A h) P h A gA vA) (hB : LSet (germSigma B h) P h B gB vB)
    (hci : CondIndepEv (MeasurableSpace.comap h inferInstance)
      (MeasurableSpace.comap A hittingSigma) (MeasurableSpace.comap B hittingSigma) P)
    (hs : ∀ᵐ ω ∂P, ∀ y ∈ H \ (A ω ∪ B ω),
      IsSimplyConnected (connectedComponentIn (H \ (A ω ∪ B ω)) y)) :
    ∃ (𝒥 : MeasurableSpace Ω) (gC : Ω → DistOn upperHalfPlaneOpens) (vC : Ω → ℂ → ℝ),
      @LSet Ω 𝒥 mΩ P h (fun ω => A ω ∪ B ω) gC vC ∧ germSigma A h ≤ 𝒥 ∧ germSigma B h ≤ 𝒥 := by
  have mA : Measurable[mΩ, hittingSigma] A := hA.meas.mono hA.le le_rfl
  have mB : Measurable[mΩ, hittingSigma] B := hB.meas.mono hB.le le_rfl
  have mC := measurable_union_hitting mA mB
  obtain ⟨g, g1, g2, g3⟩ := IsLocalSet.exists_condLaw_union_germs hh mA mB hci (hA.isLocalSet hh)
    (hB.isLocalSet hh)
  classical
  have hv : ∀ ω, ∃ v : ℂ → ℝ, IsHarmonicDistOn (g ω) (H \ (A ω ∪ B ω)) →
      InnerProductSpace.HarmonicOnNhd v (H \ (A ω ∪ B ω)) ∧
      ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ (A ω ∪ B ω) → g ω φ = ∫ x, v x * φ x :=
    fun ω => by
      by_cases h : IsHarmonicDistOn (g ω) (H \ (A ω ∪ B ω))
      · obtain ⟨v, hv⟩ := h; exact ⟨v, fun _ => hv⟩
      · exact ⟨0, fun k => absurd k h⟩
  choose v hv using hv
  refine ⟨_, g, v, ⟨?_, ?_, fun ω => ⟨union_subset (hA.rel ω).1 (hB.rel ω).1, ?_⟩, ?_, g3,
    g2.mono fun ω h => (hv ω h).1, g2.mono fun ω h => (hv ω h).2, hs⟩, ?_, ?_⟩
  · exact sup_le (sup_le (germSigma_le mC hh.measurable) (sup_le mA.comap_le mB.comap_le))
      (sup_le hA.le hB.le)
  · refine measurable_iff_comap_le.2 ?_
    exact (comap_le_germSigma _ h).trans (le_sup_left.trans le_sup_left)
  · have e : H \ (A ω ∪ B ω) = (H \ A ω) ∩ (H \ B ω) := by ext x; simp; tauto
    rw [e]; exact (hA.rel ω).2.inter (hB.rel ω).2
  · exact g1.mono (le_sup_left.trans le_sup_left) le_rfl
  · exact le_sup_left.trans le_sup_right
  · exact le_sup_right.trans le_sup_right

/-- Two harmonic functions which agree on a dense set. -/
theorem eq_of_dense {O : Set ℂ} (hO : IsOpen O) {v w : ℂ → ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v O) (hw : InnerProductSpace.HarmonicOnNhd w O)
    {Z : Set ℂ} (hZ : Dense Z) (h : ∀ z ∈ Z, z ∈ O → v z = w z) : EqOn v w O := by
  have cv : ContinuousOn v O := fun x hx => (hv x hx).1.continuousAt.continuousWithinAt
  have cw : ContinuousOn w O := fun x hx => (hw x hx).1.continuousAt.continuousWithinAt
  have hs : EqOn v w (O ∩ Z) := fun x hx => h x hx.2 hx.1
  exact hs.of_subset_closure cv cw inter_subset_left (hZ.open_subset_closure_inter hO)

/-- **Containment.** -/
theorem subset_of (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P) (hA : LSet 𝒢 P h A gA vA)
    (hB : LSet 𝒢' P h B gB vB)
    (hci : CondIndepEv (MeasurableSpace.comap h inferInstance)
      (MeasurableSpace.comap A hittingSigma) (MeasurableSpace.comap B hittingSigma) P)
    (hs : ∀ᵐ ω ∂P, ∀ y ∈ H \ (A ω ∪ B ω),
      IsSimplyConnected (connectedComponentIn (H \ (A ω ∪ B ω)) y)) {K : ℝ} (hK : 0 < K)
    (kA : ∀ δ (hδ : 0 < δ) z, ∀ᵐ ω ∂P, |pt δ hδ (gA ω) z| ≤ K)
    (kB : ∀ δ (hδ : 0 < δ) z, ∀ᵐ ω ∂P, |pt δ hδ (gB ω) z| ≤ K) {α β : ℝ} (hαβ : α < β)
    (rA : ∀ᵐ ω ∂P, ∀ y ∈ H \ A ω, α ≤ vA ω y ∧ vA ω y ≤ β)
    (rB : ∀ᵐ ω ∂P, ∀ y ∈ H \ B ω, vB ω y = α ∨ vB ω y = β)
    (nA : ∀ᵐ ω ∂P, volume (A ω) = 0) (nB : ∀ᵐ ω ∂P, volume (B ω) = 0) :
    ∀ᵐ ω ∂P, A ω ⊆ B ω := by
  obtain ⟨g, hA', eA⟩ := hA.toGerm hh
  obtain ⟨g', hB', eB⟩ := hB.toGerm hh
  obtain ⟨𝒥, gC, vC, hC, h1, h2⟩ := LSet.union (mΩ := mΩ) hh hA' hB' hci hs
  obtain ⟨Z, -, -, hZ⟩ := contain (mΩ := mΩ) hh hA' hB' hC h1 h2 hK
    (fun δ hδ z => by filter_upwards [kA δ hδ z, eA (bumpTestH δ hδ z)] with ω a b; rwa [pt, b])
    (fun δ hδ z => by filter_upwards [kB δ hδ z, eB (bumpTestH δ hδ z)] with ω a b; rwa [pt, b])
    hαβ rA rB nA nB
  exact hZ.mono fun ω h => h.1

/-- **Uniqueness**: the set and the values. -/
theorem eq_of (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P) (hA : LSet 𝒢 P h A gA vA)
    (hB : LSet 𝒢' P h B gB vB)
    (hci : CondIndepEv (MeasurableSpace.comap h inferInstance)
      (MeasurableSpace.comap A hittingSigma) (MeasurableSpace.comap B hittingSigma) P)
    (hs : ∀ᵐ ω ∂P, ∀ y ∈ H \ (A ω ∪ B ω),
      IsSimplyConnected (connectedComponentIn (H \ (A ω ∪ B ω)) y)) {K : ℝ} (hK : 0 < K)
    (kA : ∀ δ (hδ : 0 < δ) z, ∀ᵐ ω ∂P, |pt δ hδ (gA ω) z| ≤ K)
    (kB : ∀ δ (hδ : 0 < δ) z, ∀ᵐ ω ∂P, |pt δ hδ (gB ω) z| ≤ K) {α β : ℝ} (hαβ : α < β)
    (rA : ∀ᵐ ω ∂P, ∀ y ∈ H \ A ω, vA ω y = α ∨ vA ω y = β)
    (rB : ∀ᵐ ω ∂P, ∀ y ∈ H \ B ω, vB ω y = α ∨ vB ω y = β)
    (nA : ∀ᵐ ω ∂P, volume (A ω) = 0) (nB : ∀ᵐ ω ∂P, volume (B ω) = 0) :
    ∀ᵐ ω ∂P, A ω = B ω ∧ ∀ z ∈ H \ A ω, vA ω z = vB ω z := by
  have weak : ∀ {x : ℝ}, x = α ∨ x = β → α ≤ x ∧ x ≤ β := fun {x} h => by
    rcases h with h | h <;> rw [h] <;> constructor <;> linarith
  have rA' : ∀ᵐ ω ∂P, ∀ y ∈ H \ A ω, α ≤ vA ω y ∧ vA ω y ≤ β := rA.mono fun ω h y hy => weak (h y hy)
  have rB' : ∀ᵐ ω ∂P, ∀ y ∈ H \ B ω, α ≤ vB ω y ∧ vB ω y ≤ β := rB.mono fun ω h y hy => weak (h y hy)
  obtain ⟨g, hA', eA⟩ := hA.toGerm hh
  obtain ⟨g', hB', eB⟩ := hB.toGerm hh
  have kA' : ∀ δ (hδ : 0 < δ) z, ∀ᵐ ω ∂P, |pt δ hδ (g ω) z| ≤ K := fun δ hδ z => by
    filter_upwards [kA δ hδ z, eA (bumpTestH δ hδ z)] with ω a b; rwa [pt, b]
  have kB' : ∀ δ (hδ : 0 < δ) z, ∀ᵐ ω ∂P, |pt δ hδ (g' ω) z| ≤ K := fun δ hδ z => by
    filter_upwards [kB δ hδ z, eB (bumpTestH δ hδ z)] with ω a b; rwa [pt, b]
  have hAh := hA.harm
  have hBh := hB.harm
  have hAr := hA.rel
  obtain ⟨𝒥, gC, vC, hC, h1, h2⟩ := LSet.union (mΩ := mΩ) hh hA' hB' hci hs
  obtain ⟨Z, -, hZd, hZ⟩ := contain (mΩ := mΩ) hh hA' hB' hC h1 h2 hK kA' kB' hαβ
    rA' rB nA nB
  have hC' : @LSet Ω 𝒥 mΩ P h (fun ω => B ω ∪ A ω) gC vC := by simpa only [union_comm] using hC
  obtain ⟨Z', -, hZd', hZ'⟩ := contain (mΩ := mΩ) hh hB' hA' hC' h2 h1 hK kB' kA' hαβ
    rB' rA nB nA
  filter_upwards [hZ, hZ', hAh, hBh, LSet.harm (mΩ := mΩ) hC] with ω a b hvA hvB hvC
  have hAB : A ω = B ω := a.1.antisymm b.1
  refine ⟨hAB, fun z hz => ?_⟩
  have eC : A ω ∪ B ω = A ω := by rw [← hAB, union_self]
  have eC' : B ω ∪ A ω = A ω := by rw [union_comm]; exact eC
  rw [eC] at hvC
  have k1 := eq_of_dense (hAr ω).2 hvC (hAB ▸ hvB) hZd fun x hx hxA => a.2 x hx (by rwa [eC])
  have k2 := eq_of_dense (hAr ω).2 hvC hvA hZd' fun x hx hxA => b.2 x hx (by rwa [eC'])
  rw [← k2 hz, k1 hz]

end CriticalFK.P25
