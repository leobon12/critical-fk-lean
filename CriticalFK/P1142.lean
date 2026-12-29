import CriticalFK.P1142Pt
import CriticalFK.P1142Red
import CriticalFK.P1071Plan
import IGBlueprint.Lib.N4_6Component

/-! P1142: the mean given the union of two local sets, their germ and both records is recorded by
the two records alone. This gives `P1071.Gap2`: its left side is zero. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H zeroGFFTestCov)
open LQGMetric (DistOn TestOn IsZeroBoundaryGFF CondIndepEv measurable_distOn_apply)
open InteractingSLE InteractingSLE.GFF InteractingSLE.LocalSets
namespace CriticalFK.P1142
open P25

variable {Ω : Type}

/-- The integral of a step function with recorded values. -/
theorem meas_step [MeasurableSpace Ω] {Z : ℕ → Ω → ℝ} (hZ : ∀ k, Measurable (Z k)) {s : ℂ → ℕ}
    (hs : Measurable s) (K : Set ℂ) : Measurable fun ω => ∫ y in K, Z (s y) ω := by
  have h1 : Measurable fun p : Ω × ℕ => Z p.2 p.1 := measurable_from_prod_countable_left hZ
  have h2 : Measurable fun p : Ω × ℂ => Z (s p.2) p.1 :=
    h1.comp (measurable_fst.prodMk (hs.comp measurable_snd))
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict K)).measurable

/-- The integral of a random continuous function with compact support, recorded at each point. -/
theorem rec_integral {𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K) (hF : ∀ y, Rec 𝒥 P fun ω => F ω y)
    (hc : ∀ᵐ ω ∂P, Continuous (F ω) ∧ ∀ y ∉ K, F ω y = 0) :
    Rec 𝒥 P fun ω => ∫ y, F ω y := by
  set e : ℕ → ℂ := denseSeq ℂ with he
  choose Z hZ hX using fun k => hF (e k)
  refine Rec.lim (X := fun N ω => ∫ y in K, Z (SimpleFunc.nearestPtInd e N y) ω)
    (fun N => Rec.of_meas (@meas_step Ω 𝒥 Z hZ _ (SimpleFunc.measurable _) K)) ?_
  filter_upwards [hc, ae_all_iff.2 hX] with ω hω hZω
  have hs : HasCompactSupport (F ω) := HasCompactSupport.intro hK hω.2
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hω.1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) hω.2]
  have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have e1 : ∀ N y, Z (SimpleFunc.nearestPtInd e N y) ω = F ω (SimpleFunc.nearestPt e N y) :=
    fun N y => (hZω _).symm
  simp only [e1]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun N => (hω.1.measurable.comp (SimpleFunc.measurable _)).aestronglyMeasurable)
    (integrable_const M) (fun N => Eventually.of_forall fun y => hM _)
    (Eventually.of_forall fun y => ?_)
  exact (hω.1.tendsto y).comp (SimpleFunc.tendsto_nearestPt
    (by rw [he, (denseRange_denseSeq ℂ).closure_range]; exact mem_univ y))

section Main
variable {𝒢 𝒢' 𝒥 ℋ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h gA gB gC : Ω → DistOn upperHalfPlaneOpens} {A B : Ω → Set ℂ}
  {vA vB vC : Ω → ℂ → ℝ}

/-- Tests supported off both sets. -/
theorem rec_inside (hh : Measurable h) (hA : LSet 𝒢 P h A gA vA) (hB : LSet 𝒢' P h B gB vB)
    (hC : LSet ℋ P h (fun ω => A ω ∪ B ω) gC vC) (h1 : 𝒢 ≤ 𝒥) (h2 : 𝒢' ≤ 𝒥) (h3 : 𝒥 ≤ ℋ)
    (ψ : HT) {E : Set Ω} (hE : MeasurableSet[𝒥] E)
    (hs : ∀ ω ∈ E, tsupport ψ ⊆ H \ (A ω ∪ B ω)) :
    Rec 𝒥 P (E.indicator fun ω => gC ω ψ) := by
  classical
  have h0 : Rec 𝒥 P fun ω => ∫ y, E.indicator (fun ω => vC ω y * ψ y) ω := by
    refine rec_integral (K := tsupport ψ) ψ.hasCompactSupport.isCompact (fun y => ?_) ?_
    · by_cases hy : ψ y = 0
      · refine Rec.congr (Rec.of_meas (@measurable_const _ _ _ 𝒥 (0 : ℝ)))
          (Eventually.of_forall fun ω => ?_)
        by_cases hω : ω ∈ E
        · simp only [indicator_of_mem hω, hy, mul_zero]
        · simp only [indicator_of_notMem hω]
      · refine Rec.congr (((rec_point hh hA hB hC h1 h2 h3 y).mul_const (ψ y)).indicator hE)
          (Eventually.of_forall fun ω => ?_)
        by_cases hω : ω ∈ E
        · have hyC : ω ∈ {ω | y ∈ H \ (A ω ∪ B ω)} :=
            hs ω hω (subset_tsupport _ (Function.mem_support.2 hy))
          simp only [indicator_of_mem hω]
          rw [indicator_of_mem hyC]
        · simp only [indicator_of_notMem hω]
    · filter_upwards [hC.harm] with ω hv
      by_cases hω : ω ∈ E
      · simp only [indicator_of_mem hω]
        refine ⟨continuous_iff_continuousAt.2 fun x => ?_, fun y hy => by
          rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]⟩
        by_cases hx : x ∈ tsupport ψ
        · exact (hv x (hs ω hω hx)).1.continuousAt.mul ψ.continuous.continuousAt
        · have : (fun y => vC ω y * ψ y) =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
            rw [hy]; simp
          exact continuousAt_const.congr this.symm
      · simp only [indicator_of_notMem hω]
        exact ⟨continuous_const, fun _ _ => by trivial⟩
  refine h0.congr ?_
  filter_upwards [hC.eq] with ω hω
  by_cases hE' : ω ∈ E
  · simp only [indicator_of_mem hE']; exact hω ψ (hs ω hE')
  · simp only [indicator_of_notMem hE', integral_zero]

/-- Every pairing of the mean of the union is recorded. -/
theorem rec_mean (hh : Measurable h) (hA : LSet 𝒢 P h A gA vA) (hB : LSet 𝒢' P h B gB vB)
    (hC : LSet ℋ P h (fun ω => A ω ∪ B ω) gC vC) (h1 : 𝒢 ≤ 𝒥) (h2 : 𝒢' ≤ 𝒥) (h3 : 𝒥 ≤ ℋ)
    (φ : HT) : Rec 𝒥 P fun ω => gC ω φ := by
  have h0 := reduce hh hA hC h1 h3 (@MeasurableSet.univ Ω 𝒥) φ fun ψ E hE _ _ hψ =>
    reduce hh hB hC h2 h3 hE ψ fun ψ' E' hE' hEE hss hψ' =>
      rec_inside hh hA hB hC h1 h2 h3 ψ' hE' fun ω hω x hx =>
        ⟨(hψ' ω hω hx).1, fun k => k.elim (hψ ω (hEE hω) (hss hx)).2 (hψ' ω hω hx).2⟩
  simpa only [indicator_univ] using h0

end Main

/-- Simply connected components persist under the union of the two closed sets. -/
theorem union_cells {A B : Set ℂ} (hA : IsOpen (H \ A)) (hB : IsOpen (H \ B))
    (sA : ∀ z ∈ H \ A, IsSimplyConnected (connectedComponentIn (H \ A) z))
    (sB : ∀ z ∈ H \ B, IsSimplyConnected (connectedComponentIn (H \ B) z)) :
    ∀ z ∈ H \ (A ∪ B), IsSimplyConnected (connectedComponentIn (H \ (A ∪ B)) z) := by
  intro z hz
  have he : H \ (A ∪ B) = (H \ A) ∩ (H \ B) := by ext x; simp; tauto
  have hz' : z ∈ (H \ A) ∩ (H \ B) := he ▸ hz
  have e2 : connectedComponentIn ((H \ A) ∩ (H \ B)) z = connectedComponentIn
      (connectedComponentIn (H \ A) z ∩ connectedComponentIn (H \ B) z) z := by
    apply Subset.antisymm
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hz') fun x hx =>
          ⟨connectedComponentIn_mono z inter_subset_left hx,
            connectedComponentIn_mono z inter_subset_right hx⟩
    · exact connectedComponentIn_mono z (inter_subset_inter
        (connectedComponentIn_subset _ z) (connectedComponentIn_subset _ z))
  rw [he, e2]
  exact IGBlueprint.Lib.N4_6Component.simplyConnected_inter_component
    hA.connectedComponentIn hB.connectedComponentIn (sA z hz'.1) (sB z hz'.2)
    ((connectedComponentIn_subset _ _).trans sdiff_subset)
    ⟨mem_connectedComponentIn hz'.1, mem_connectedComponentIn hz'.2⟩

/-- Every finite sweep keeps at least the energy of the projection on the common domain. -/
theorem sweepDefect_nonneg {A B : Set ℂ} (hC : IsOpen (H \ (A ∪ B)))
    (φ : TestOn upperHalfPlaneOpens) (n : ℕ) : 0 ≤ P1071.sweepDefect n A B φ := by
  have a1 := IGBlueprint.Lib.N4_5O.KV_mono (V := H \ (A ∪ B)) (W := H \ A)
    (sdiff_subset_sdiff_right subset_union_left)
  have a2 := IGBlueprint.Lib.N4_5O.KV_mono (V := H \ (A ∪ B)) (W := H \ B)
    (sdiff_subset_sdiff_right subset_union_right)
  have p1 := Submodule.starProjection_comp_starProjection_of_le a1
  have p2 := Submodule.starProjection_comp_starProjection_of_le a2
  set c := QuantumZipper.Thm11Asm.covVec H φ
  have hn : ∀ m : ℕ, (IGBlueprint.Lib.N4_5O.KV (H \ (A ∪ B))).starProjection
      ((fun x => (IGBlueprint.Lib.N4_5O.KV (H \ A)).starProjection
        ((IGBlueprint.Lib.N4_5O.KV (H \ B)).starProjection x))^[m] c) =
      (IGBlueprint.Lib.N4_5O.KV (H \ (A ∪ B))).starProjection c := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact (DFunLike.congr_fun p1 _).trans (DFunLike.congr_fun p2 _)
  rw [P1071.sweepDefect, IGBlueprint.Lib.N4_5O.cov_eq_norm_proj hC sdiff_subset φ, ← hn n, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2

/-- The mean given the union and both records has a version measurable for the two records. -/
theorem union_recorded : P1071.UnionMeanRecorded := by
  intro Ω 𝒢 𝒦 mΩ P hP h gA gB g A B vA vB hh hA hB hi hgm hgh hgc φ
  have hAm := hA.meas.mono hA.le le_rfl
  have hBm := hB.meas.mono hB.le le_rfl
  have hCm := measurable_union_hitting hAm hBm
  have hG : germSigma (fun ω => A ω ∪ B ω) h ≤ mΩ := germSigma_le hCm hh.measurable
  have hℋ : germSigma (fun ω => A ω ∪ B ω) h ⊔ (𝒢 ⊔ 𝒦) ≤ mΩ := sup_le hG (sup_le hA.le hB.le)
  have hrel : ∀ ω, A ω ∪ B ω ⊆ H ∧ IsOpen (H \ (A ω ∪ B ω)) := fun ω => by
    refine ⟨union_subset (hA.rel ω).1 (hB.rel ω).1, ?_⟩
    have e : H \ (A ω ∪ B ω) = (H \ A ω) ∩ (H \ B ω) := by ext x; simp; tauto
    rw [e]; exact (hA.rel ω).2.inter (hB.rel ω).2
  -- a harmonic representative and the record of the union
  have hv : ∀ ω, ∃ v : ℂ → ℝ, IsHarmonicDistOn (g ω) (H \ (A ω ∪ B ω)) →
      InnerProductSpace.HarmonicOnNhd v (H \ (A ω ∪ B ω)) ∧
      ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ (A ω ∪ B ω) →
        g ω φ = ∫ x, v x * φ x := fun ω => by
    by_cases k : IsHarmonicDistOn (g ω) (H \ (A ω ∪ B ω))
    · obtain ⟨v, hv⟩ := k; exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun k' => absurd k' k⟩
  choose v hv using hv
  have hC : LSet (germSigma (fun ω => A ω ∪ B ω) h ⊔ (𝒢 ⊔ 𝒦)) P h (fun ω => A ω ∪ B ω) g v := by
    refine ⟨hℋ, ?_, hrel, hgm.mono le_sup_left le_rfl, hgc, hgh.mono fun ω k => (hv ω k).1,
      hgh.mono fun ω k => (hv ω k).2, ?_⟩
    · exact measurable_iff_comap_le.2 ((comap_le_germSigma _ h).trans le_sup_left)
    · filter_upwards [hA.cells, hB.cells] with ω a b
      exact union_cells (hA.rel ω).2 (hB.rel ω).2 a b
  exact rec_mean hh.measurable hA hB hC (𝒥 := 𝒢 ⊔ 𝒦) le_sup_left le_sup_right
    le_sup_right φ

/-- The convergence of alternating projections is not needed for the joined record. -/
theorem P1012Gap1_of : P1012.Gap1 := P1071.Gap1_outline union_recorded

theorem Gap2_of : P1071.Gap2 := by
  intro Ω 𝒢 𝒦 mΩ P hP h gA gB g A B vA vB hh hA hB hi hgm hgh hgc φ n
  have hCm := measurable_union_hitting (hA.meas.mono hA.le le_rfl) (hB.meas.mono hB.le le_rfl)
  have hℋ : germSigma (fun ω => A ω ∪ B ω) h ⊔ (𝒢 ⊔ 𝒦) ≤ mΩ :=
    sup_le (germSigma_le hCm hh.measurable) (sup_le hA.le hB.le)
  have hrel : ∀ ω, IsOpen (H \ (A ω ∪ B ω)) := fun ω => by
    have e : H \ (A ω ∪ B ω) = (H \ A ω) ∩ (H \ B ω) := by ext x; simp; tauto
    rw [e]; exact (hA.rel ω).2.inter (hB.rel ω).2
  obtain ⟨Z, hZ, hgZ⟩ := union_recorded Ω 𝒢 𝒦 P h gA gB g A B vA vB hh hA hB hi hgm hgh hgc φ
  -- the mean is the conditional expectation given the smaller record
  have hX : MemLp (fun ω => h ω φ) 2 P :=
    (hh.process.gaussian.hasGaussianLaw_eval φ).memLp_two
  have hge := Sec5.Aux61OldB.ae_eq_condExp_of_isCondZeroBoundaryGFF hℋ
    (Eventually.of_forall fun ω => ⟨hrel ω, sdiff_subset⟩) hh.measurable
    (hgm.mono le_sup_left le_rfl) hgc φ (hX.integrable one_le_two)
  have hJ : 𝒢 ⊔ 𝒦 ≤ mΩ := sup_le hA.le hB.le
  have hZi : Integrable Z P := integrable_condExp.congr (hge.symm.trans hgZ)
  have e1 : P[fun ω => h ω φ | 𝒢 ⊔ 𝒦] =ᵐ[P] Z := calc
    _ =ᵐ[P] P[P[fun ω => h ω φ | germSigma (fun ω => A ω ∪ B ω) h ⊔ (𝒢 ⊔ 𝒦)] | 𝒢 ⊔ 𝒦] :=
        (condExp_condExp_of_le le_sup_right hℋ).symm
    _ =ᵐ[P] P[Z | 𝒢 ⊔ 𝒦] := condExp_congr_ae (hge.symm.trans hgZ)
    _ = Z := condExp_of_stronglyMeasurable hJ hZ.stronglyMeasurable hZi
  have e0 : ∫ ω, (g ω φ - (P[fun ω => h ω φ | 𝒢 ⊔ 𝒦]) ω) ^ 2 ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [e1, hgZ] with ω a b
    have b' : g ω φ = Z ω := b
    rw [a, b', sub_self]; simp
  rw [e0]
  exact integral_nonneg fun ω => sweepDefect_nonneg (hrel ω) φ n

end CriticalFK.P1142
