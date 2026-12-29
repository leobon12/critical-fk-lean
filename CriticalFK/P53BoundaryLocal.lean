import CriticalFK.P53BoundaryGood
import CriticalFK.P53Weights

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53.Boundary
open MoT.S03A2 MoT.S03A1B P62.Boundary

theorem vg_subseq {I : Set ℝ} {m : ℕ → Measure ℝ} {μ : Measure ℝ}
    (H : Vg I m μ) {ns : ℕ → ℕ} (hn : StrictMono ns) : Vg I (m ∘ ns) μ :=
  ⟨H.1, H.2.1, fun f hf hc hs => (H.2.2 f hf hc hs).comp hn.tendsto_atTop⟩

theorem below_restrict {U V : Window} (hVU : V ≤ U) {I J : Set ℝ}
    (hI : FlatEdge V I) (hIJ : I ⊆ J) {γ : ℝ} {h : Fld U}
    (H : EdgeEvent γ J h) :
    S04.boundaryBelow γ I (restrictField V h) = (S04.boundaryBelow γ J h).restrict I := by
  simp only [S04.boundaryBelow, (edge_loc hVU hI hIJ H).2, Measure.restrict_smul]

theorem flat_sub {U : Window} {I J : Set ℝ} (hI : FlatEdge U I)
    (hJ : IsOpen J) (hs : J ⊆ I) : FlatEdge U J := ⟨hJ, fun x hx => hI.2 x (hs hx)⟩

theorem overlap_good {U : Window} {I : Set ℝ} (hI : FlatEdge U I)
    {z r : ℝ} (hVU : halfBallW z r ≤ U) {a : ℕ → ℝ} {h : Fld U} {ν : Measure ℝ}
    (H : Vg I (fun n => S04.boundaryBelow (a n) I h) ν)
    (he : ∀ n, EdgeEvent (a n) I h)
    (hl : SequenceGood a (S32.edgeInterval z r) (restrictField (halfBallW z r) h)) :
    (∀ x ∈ I ∩ S32.edgeInterval z r, ν {x} = 0) ∧
    ∀ O : Set ℝ, IsOpen O → O.Nonempty → O ⊆ I ∩ S32.edgeInterval z r → 0 < ν O := by
  obtain ⟨hg, μ, hv, hm⟩ := hl
  let J := I ∩ S32.edgeInterval z r
  have hJ : IsOpen J := hI.1.inter isOpen_Ioo
  have hf : FlatEdge (halfBallW z r) J := flat_sub (flat_half z r) hJ inter_subset_right
  have heq (n : ℕ) : (S04.boundaryBelow (a n) (S32.edgeInterval z r)
      (restrictField (halfBallW z r) h)).restrict J =
        (S04.boundaryBelow (a n) I h).restrict J := by
    rw [← below_restrict le_rfl hf inter_subset_right (hg n),
      ← below_restrict hVU hf inter_subset_left (he n)]
    rw [Lib.N21_2.restrictField_self]
  have heq' : μ.restrict J = ν.restrict J := by
    apply ((hv.restrict hJ inter_subset_right).congr _).unique hJ
      (H.restrict hJ inter_subset_left)
    intro K hK hKJ
    exact Eventually.of_forall fun n => by
      have hh := congrArg (fun m : Measure ℝ => m.restrict K) (heq n)
      simpa only [Measure.restrict_restrict hK.measurableSet,
        inter_eq_left.mpr hKJ] using hh
  constructor
  · intro x hx
    have hh := congrArg (fun m : Measure ℝ => m {x}) heq'
    simpa only [Measure.restrict_apply (measurableSet_singleton x),
      inter_eq_left.mpr (singleton_subset_iff.mpr (show x ∈ J from hx)), hm.2.1 x] using hh.symm
  · intro O hO hn hs
    have hh := congrArg (fun m : Measure ℝ => m O) heq'
    simp only [Measure.restrict_apply hO.measurableSet, inter_eq_left.mpr (show O ⊆ J from hs)] at hh
    rw [← hh]
    exact hm.2.2 O hO hn (hs.trans inter_subset_right)

theorem version_good (hN : S32.F1_NoAtoms) (hF : S32.F3_FullSupport)
    (hR : S32.R1_SignedRadius) {U : Window} {I : Set ℝ} (hI : FlatEdge U I)
    {N : Fld U → Measure ℝ}
    (hNspec : S04.LimitSpec I (LocGFFEdge U I) (fun γ => S04.boundaryBelow γ I) N)
    {P : Measure (Fld U)} [IsProbabilityMeasure P] (H : LocGFFEdge U I P) :
    ∀ᵐ h ∂P, (∀ x, N h {x} = 0) ∧
      ∀ O : Set ℝ, IsOpen O → O.Nonempty → O ⊆ I → 0 < N h O := by
  have ht : Tendsto S01.nearParameter atTop (𝓝[<] (2 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨nearParameter_tendsto,
      Eventually.of_forall fun n => (nearParameter_mem n).2⟩
  have hc := (hNspec.2 P inferInstance H)
  have hconv : S04.LocalMeasureProbability P I atTop
      (fun n => S04.boundaryBelow (S01.nearParameter n) I) N :=
    fun f hf hfc hs ε hε => (hc.2 f hf hfc hs ε hε).comp ht
  obtain ⟨ns, hns, hv⟩ := exists_vague_subseq hI.1
    (fun n h => below_local (nearParameter_mem n).2 I h) hc.1 hconv
  have hglobal : ∀ᵐ h ∂P, ∀ n, EdgeEvent (S01.nearParameter (ns n)) I h := by
    apply ae_all_iff.mpr
    intro n
    exact (MoT.S03A9A.edge_good (nearParameter_mem _) hI H).mono
      fun h hh => ⟨hh.lim, hh.bands⟩
  obtain ⟨x, r, hle, hcover, hdom⟩ := H
  have hpatch (i : ℕ) : ∀ᵐ h ∂P,
      (∀ y ∈ I ∩ S32.edgeInterval (x i) (r i), N h {y} = 0) ∧
      ∀ O : Set ℝ, IsOpen O → O.Nonempty →
        O ⊆ I ∩ S32.edgeInterval (x i) (r i) → 0 < N h O := by
    by_cases hr : 0 < r i
    · obtain ⟨ks, hks, hk⟩ := mixed_good_subsequence hN hF hR hr
        (fun n => nearParameter_mem (ns n)) (ht.comp hns.tendsto_atTop) (hdom i)
      have hk' := ae_of_ae_map
        (Lib.N2_3R.measurable_restrictField (hle i)).aemeasurable hk
      filter_upwards [hv, hglobal, hk'] with h hh he hl
      exact overlap_good hI (hle i) (vg_subseq hh hks) (fun n => he (ks n)) hl
    · have hem : S32.edgeInterval (x i) (r i) = ∅ := by
        apply Ioo_eq_empty_of_le
        linarith
      exact ae_of_all _ fun h => by
        constructor
        · simp [hem]
        · intro O hO hn hs
          have hO0 : O = ∅ := subset_empty_iff.mp (by simpa only [hem, inter_empty] using hs)
          exact (hn.ne_empty hO0).elim
  filter_upwards [hc.1, ae_all_iff.mpr hpatch] with h hl hp
  constructor
  · intro y
    by_cases hy : y ∈ I
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hy)
      exact (hp i).1 y ⟨hy, hi⟩
    · exact measure_mono_null (singleton_subset_iff.mpr hy) hl.1
  · intro O hO hn hs
    obtain ⟨y, hy⟩ := hn
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (hs hy))
    exact ((hp i).2 (O ∩ S32.edgeInterval (x i) (r i)) (hO.inter isOpen_Ioo)
      ⟨y, hy, hi⟩ (fun _ hz => ⟨hs hz.1, hz.2⟩)).trans_le
        (measure_mono inter_subset_left)

end Boundary

theorem R2_LocalProperties_of (hN : S32.F1_NoAtoms) (hF : S32.F3_FullSupport)
    (hR : S32.R1_SignedRadius) : S32.R2_LocalProperties := by
  intro U I hI N hspec P hP H
  letI := hP
  exact Boundary.version_good hN hF hR hI hspec H

end CriticalFK.P53
