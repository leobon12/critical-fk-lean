import CriticalFK.P62BoundaryDomLimit

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open S32 MoT MoT.Anc MoT.S03A2 MoT.S03A1B

theorem class_subsequence (hE : E1_Existence) {a : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2) (ht : Tendsto a atTop (𝓝[<] 2))
    (H : ∀ᵐ h ∂S01.wholePlaneLaw, ∃ μ, Limit univ a (S03F1.evenFld hWin h) μ)
    {U : Window} {I : Set ℝ} (hI : FlatEdge U I) {P : Measure (Fld U)} [IsFiniteMeasure P]
    (hP : LocGFFEdge U I P) {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Ioo (0 : ℝ) 2)
    (hbt : Tendsto b atTop (𝓝[<] 2)) : ∃ c : ℕ → ℕ, StrictMono c ∧
      ∀ᵐ h ∂P, Limit I (b ∘ c) h (selected I a h) := by
  obtain ⟨z, r, hW, hcover, hd⟩ := hP
  let J := fun i => edgeInterval (z i) (r i)
  let Z := fun i => restrictField (halfBallW (z i) (r i)) (U := U)
  have hZ i : Measurable (Z i) := Lib.N2_3R.measurable_restrictField (hW i)
  have hJI i : FlatEdge (halfBallW (z i) (r i)) (J i) := S03A9A.flat_half (z i) (r i)
  choose F hFc hFt hF using fun i => exists_family (hJI i).1
  haveI (i : ℕ) : Countable (F i) := (hFc i).to_subtype
  let T := Σ i, F i
  have hfg (t : T) : TendstoInMeasure P
      (fun n h => ∫ x, t.2.val x ∂S04.boundaryBelow (b n) (J t.1) (Z t.1 h)) atTop
      (fun h => ∫ x, t.2.val x ∂selected (J t.1) a (Z t.1 h)) := by
    have hf := hFt t.1 t.2.val t.2.property
    have hc := (inProb_iff.mp (dom_probability hE ha ht H (hd t.1) _ hf.1 hf.2.1 hf.2.2)).comp hbt
    exact P62.inMeasure_pullback
      (f := fun n h => ∫ x, t.2.val x ∂S04.boundaryBelow (b n) (J t.1) h)
      (g := fun h => ∫ x, t.2.val x ∂selected (J t.1) a h) (hZ t.1).aemeasurable hc
  obtain ⟨c, hc, hconv⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all hfg
  have hg : ∀ᵐ h ∂P, ∀ n, EdgeEvent (b (c n)) I h := ae_all_iff.2 fun n =>
    (edge_class (hb (c n)) U I P hI ⟨z, r, hW, hcover, hd⟩).mono fun _ hh => hh.self
  have hj : ∀ i, ∀ᵐ h ∂P, ∀ n, EdgeEvent (b (c n)) (J i) (Z i h) := by
    intro i
    exact ae_all_iff.2 fun n => ae_of_ae_map (hZ i).aemeasurable
      (dom_edge (hb (c n)) (hd i))
  have hga := good_class ha (tendsto_nhds_of_tendsto_nhdsWithin ht) H hI ⟨z, r, hW, hcover, hd⟩
  have hja : ∀ i, ∀ᵐ h ∂P, Good (J i) a (Z i h) := fun i =>
    ae_of_ae_map (hZ i).aemeasurable (good_dom ha (tendsto_nhds_of_tendsto_nhdsWithin ht) H (hd i))
  refine ⟨c, hc, ?_⟩
  filter_upwards [hconv, hg, ae_all_iff.2 hj, hga, ae_all_iff.2 hja] with h hl hg hj hga hja
  have hv : ∀ i, Limit (J i) (b ∘ c) (Z i h) (selected (J i) a (Z i h)) := by
    intro i
    have hm := selected_local (J i) a (Z i h)
    exact hF i _ _ (below_locFin _ (fun n => (hb (c n)).2) _) hm.1
      (fun K hKI hK => hm.2 K hK hKI) (fun f hf => hl ⟨i, f, hf⟩)
  have hva := glue_limits hI.1 hW hJI hcover (fun n => (ha n).2) hga.2
    (fun i => (hja i).2) (fun i => (hja i).1)
  have hvb := glue_limits hI.1 hW hJI hcover (fun n => (hb (c n)).2) hg hj hv
  rwa [← hga.1.unique hI.1 hva] at hvb

theorem class_probability (hE : E1_Existence) {a : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2) (ht : Tendsto a atTop (𝓝[<] 2))
    (H : ∀ᵐ h ∂S01.wholePlaneLaw, ∃ μ, Limit univ a (S03F1.evenFld hWin h) μ)
    {U : Window} {I : Set ℝ} (hI : FlatEdge U I) {P : Measure (Fld U)} [IsFiniteMeasure P]
    (hP : LocGFFEdge U I P) :
    S04.LocalMeasureProbability P I (𝓝[<] 2) (fun γ => S04.boundaryBelow γ I) (selected I a) :=
  localWeak_of_subseq (fun γ => measurable_below γ hI)
    (fun b hb hbt => class_subsequence hE ha ht H hI hP hb hbt)

end CriticalFK.P62.Boundary
namespace CriticalFK.P62

theorem S32_R0_ReferenceSelection_of (hE : CriticalFK.S32.E1_Existence) :
    CriticalFK.S32.R0_ReferenceSelection := by
  have hex := Boundary.reference_exists hE
  have hR : S04.BoundaryReferenceSubsequence S04.boundarySubsequence := by
    simpa only [S04.boundarySubsequence, dite_eq_left hex] using hex.choose_spec
  let a : ℕ → ℝ := fun n => S01.nearParameter (S04.boundarySubsequence n)
  have ha n : a n ∈ Ioo (0 : ℝ) 2 := P62.nearParameter_mem _
  have ht : Tendsto a atTop (𝓝[<] 2) := P62.nearParameter_tendsto.comp hR.1.tendsto_atTop
  have he {U : Window} {I : Set ℝ} : S04.boundaryCritical U I = Boundary.selected I a := rfl
  intro U I hI
  rw [he]
  refine ⟨Boundary.selected_measurable hI (fun n => (ha n).2), fun P hP hLaw => ?_⟩
  letI := hP
  exact ⟨ae_of_all _ (Boundary.selected_local I a), Boundary.class_probability hE ha ht hR.2 hI hLaw⟩

end CriticalFK.P62
