import CriticalFK.P535Plan

/-! P918: measurability of a capacity of buffered curve families in the forward map. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P918

/-- A decreasing capacity, continuous on increasing families, of a family of sets
whose membership conditions are open in the parameter is upper semicontinuous. -/
theorem capacity_upperSemicontinuous {Y C : Type*} [TopologicalSpace Y]
    [FirstCountableTopology Y] (F : Set C → ℝ≥0∞) (hF : Antitone F)
    (hc : ∀ Γ : ℕ → Set C, Monotone Γ → F (⋃ n, Γ n) = ⨅ n, F (Γ n))
    (G : Y → Set C) (hG : ∀ c, IsOpen {f | c ∈ G f}) :
    UpperSemicontinuous fun f => F (G f) := by
  intro f₀ a ha
  obtain ⟨B, hB⟩ := (𝓝 f₀).exists_antitone_basis
  let Γ : ℕ → Set C := fun n => {c | ∀ f ∈ B n, c ∈ G f}
  have hΓ : Monotone Γ := fun m n hmn c h f hf => h f (hB.antitone hmn hf)
  have hU : ⋃ n, Γ n = G f₀ := by
    ext c
    refine mem_iUnion.trans ⟨fun ⟨n, hn⟩ => hn f₀ (mem_of_mem_nhds (hB.mem n)), fun h => ?_⟩
    obtain ⟨n, hn⟩ := hB.mem_iff.mp ((hG c).mem_nhds h)
    exact ⟨n, fun f hf => hn hf⟩
  have ha' : (⨅ n, F (Γ n)) < a := by rw [← hc Γ hΓ, hU]; exact ha
  obtain ⟨n, hn⟩ := iInf_lt_iff.mp ha'
  filter_upwards [hB.mem n] with f hf
  exact (hF (show Γ n ⊆ G f from fun c h => h f hf)).trans_lt hn

variable {X : Type*} [TopologicalSpace X]

theorem curveRead_continuousOn (γ : S15.Curve X) :
    ContinuousOn (S12.curveRead γ) (Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert γ.continuous using 1
  funext t
  simp [S12.curveRead, t.2]

theorem curveRead_comp (g : C(X, X)) (γ : S15.Curve X) (t : ℝ) :
    S12.curveRead (g.comp γ) t = g (S12.curveRead γ t) := by
  unfold S12.curveRead
  split_ifs <;> rfl

/-- Visits of the raw curve, all containments written as avoidance of `f '' Uᶜ`. -/
def AvoidsAt (t : S12.BufferedTest X) (p : ℝ → X) (visit : Fin t.ports → ℝ)
    (f : C(X, X)) : Prop :=
  StrictMono visit ∧
    (∀ i, visit i ∈ Icc (0 : ℝ) 1 ∧ MapsTo f (t.port i)ᶜ {p (visit i)}ᶜ) ∧
    MapsTo f t.confinementᶜ (p '' Icc 0 1)ᶜ ∧
    ∀ q ∈ t.subpaths, q.1 ≤ q.2.1 ∧
      MapsTo f q.2.2ᶜ (p '' Icc (visit q.1) (visit q.2.1))ᶜ

theorem avoid_iff (e : X ≃ₜ X) (U K : Set X) :
    MapsTo e Uᶜ Kᶜ ↔ e.symm '' K ⊆ U := by
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    by_contra hU
    exact h hU (by simpa using hx)
  · intro h y hy hK
    exact hy (by simpa using h (mem_image_of_mem e.symm hK))

theorem avoidsAt_homeo (t : S12.BufferedTest X) (γ : S15.Curve X)
    (visit : Fin t.ports → ℝ) (e : X ≃ₜ X) :
    AvoidsAt t (S12.curveRead γ) visit ⟨e, e.continuous⟩ ↔
      t.AcceptsAt (S12.curveRead
        ((⟨e.symm, e.symm.continuous⟩ : C(X, X)).comp γ)) visit := by
  have hr : S12.curveRead ((⟨e.symm, e.symm.continuous⟩ : C(X, X)).comp γ) =
      e.symm ∘ S12.curveRead γ := funext fun s => curveRead_comp _ _ _
  rw [hr]
  unfold AvoidsAt S12.BufferedTest.AcceptsAt
  simp only [image_comp]
  simp only [ContinuousMap.coe_mk, avoid_iff, image_singleton, singleton_subset_iff,
    Function.comp_apply]

theorem avoidsAt_open [CompactSpace X] [T2Space X] (t : S12.BufferedTest X)
    (hp : ∀ i, IsOpen (t.port i)) (hc : IsOpen t.confinement)
    (hs : ∀ q ∈ t.subpaths, IsOpen q.2.2) (γ : S15.Curve X)
    (visit : Fin t.ports → ℝ) :
    IsOpen {f : C(X, X) | AvoidsAt t (S12.curveRead γ) visit f} := by
  by_cases hv : ∀ i, visit i ∈ Icc (0 : ℝ) 1
  · have hK {a b : ℝ} (h : Icc a b ⊆ Icc 0 1) :
        IsOpen (S12.curveRead γ '' Icc a b)ᶜ :=
      (isCompact_Icc.image_of_continuousOn
        ((curveRead_continuousOn γ).mono h)).isClosed.isOpen_compl
    have hport : IsOpen {f : C(X, X) | ∀ i, visit i ∈ Icc (0 : ℝ) 1 ∧
        MapsTo f (t.port i)ᶜ {S12.curveRead γ (visit i)}ᶜ} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => (P502.isOpen_const_set _).inter
        (ContinuousMap.isOpen_setOfPred_mapsTo (hp i).isClosed_compl.isCompact
          isOpen_compl_singleton)
    have hsub : IsOpen {f : C(X, X) | ∀ q ∈ t.subpaths, q.1 ≤ q.2.1 ∧
        MapsTo f q.2.2ᶜ (S12.curveRead γ '' Icc (visit q.1) (visit q.2.1))ᶜ} := by
      have he : {f : C(X, X) | ∀ q ∈ t.subpaths, q.1 ≤ q.2.1 ∧
          MapsTo f q.2.2ᶜ (S12.curveRead γ '' Icc (visit q.1) (visit q.2.1))ᶜ} =
          ⋂ q ∈ t.subpaths.toFinset, {f : C(X, X) | q.1 ≤ q.2.1 ∧
            MapsTo f q.2.2ᶜ (S12.curveRead γ '' Icc (visit q.1) (visit q.2.1))ᶜ} := by
        ext f
        simp
      rw [he]
      refine isOpen_biInter_finset fun q hq => (P502.isOpen_const_set _).inter ?_
      exact ContinuousMap.isOpen_setOfPred_mapsTo
        (hs q (by simpa using hq)).isClosed_compl.isCompact
        (hK (Icc_subset_Icc (hv _).1 (hv _).2))
    exact (P502.isOpen_const_set _).inter (hport.inter
      ((ContinuousMap.isOpen_setOfPred_mapsTo hc.isClosed_compl.isCompact
        (hK Subset.rfl)).inter hsub))
  · convert isOpen_empty using 1
    ext f
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => hv fun i => (h.2.1 i).1

theorem Gap4_of : P535.Gap4 := by
  intro F hF hc q r
  let t := I01.tests q r
  let G : C(ST1.Sphere, ST1.Sphere) → Set (S15.Curve ST1.Sphere) :=
    fun f => {γ | ∃ visit, AvoidsAt t (S12.curveRead γ) visit f}
  have ho := P535.bufferedTest_open (I01.testCode q) r
  have hG (γ : S15.Curve ST1.Sphere) : IsOpen {f | γ ∈ G f} := by
    have he : {f | γ ∈ G f} = ⋃ visit, {f | AvoidsAt t (S12.curveRead γ) visit f} := by
      ext f
      simp [G]
    rw [he]
    exact isOpen_iUnion fun visit => avoidsAt_open t ho.1 ho.2.1 ho.2.2 γ visit
  refine ⟨fun f => F (G f), ?_, fun e => ?_⟩
  · let _ : MeasurableSpace C(ST1.Sphere, ST1.Sphere) := borel _
    have : BorelSpace C(ST1.Sphere, ST1.Sphere) := ⟨rfl⟩
    exact (capacity_upperSemicontinuous F hF hc G hG).measurable
  · refine congrArg F (Set.ext fun γ => ?_)
    exact exists_congr fun visit => avoidsAt_homeo t γ visit e

end CriticalFK.P918
