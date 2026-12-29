import CriticalFK.P1995Read
import CriticalFK.K13Borel
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! P2068, part 1 (measure theory only). A Borel relation E between q = (r,u) and seeds w, whose values on the finite set K of marks are unique, is contained in the graph of a Borel function F.
If for almost every r the marks F (r,·) are, one by one, non-constant affine functions of the marks u from a countable list, then on a Borel set D (the complement of the singular sets of the laws of
F (r,·)) these marks, with fresh seeds elsewhere, do not charge null sets. No measurable choice of the affine functions is needed. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2068
open I01 P701 P1621 P1622 P598 P1998 P1995

instance seed_prob : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
instance seeds_prob : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance

/-- The marks with numbers in K. -/
def onMarks (K : Finset ℕ) (w : Seeds) : K → ℝ := fun k => w (4,[],k)
theorem onMarks_measurable (K : Finset ℕ) : Measurable (onMarks K) := measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem mix_measurable (K : Set ℕ) : Measurable fun p : Seeds × Seeds => mix K p.1 p.2 := by
  refine measurable_pi_iff.2 fun key => ?_
  unfold mix
  split_ifs <;> fun_prop

/-- Marks v in K, seeds w elsewhere. -/
def glue (K : Finset ℕ) (v : K → ℝ) (w : Seeds) : Seeds := fun key => if h : key.1 = 4 ∧ key.2.1 = [] ∧ key.2.2 ∈ K then v ⟨key.2.2,h.2.2⟩ else w key

theorem glue_measurable (K : Finset ℕ) : Measurable fun p : (K → ℝ) × Seeds => glue K p.1 p.2 := by
  refine measurable_pi_iff.2 fun key => ?_
  unfold glue
  split_ifs <;> fun_prop

theorem mix_glue (K : Finset ℕ) (f w : Seeds) : mix (K : Set ℕ) f w = glue K (onMarks K f) w := by
  funext ⟨n,l,k⟩
  unfold mix glue onMarks
  by_cases h : n = 4 ∧ l = [] ∧ k ∈ K
  · obtain ⟨rfl,rfl,hk⟩ := h; simp [hk]
  · simp only [Finset.mem_coe, h, ite_false, dite_false]

abbrev cubeLaw (K : Finset ℕ) : Measure (K → ℝ) := Measure.pi fun _ => seedLaw

theorem glue_law (K : Finset ℕ) : ((cubeLaw K).prod seedsLaw).map (fun p => glue K p.1 p.2) = seedsLaw := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (glue_measurable K) (.pi s.countable_toSet fun i _ => ht i)]
  let I : K → Set ℝ := fun k => if ((4,[],(k:ℕ)) : SeedKey) ∈ s then t (4,[],k) else univ
  let s' := s.filter fun key : SeedKey => ¬ (key.1 = 4 ∧ key.2.1 = [] ∧ key.2.2 ∈ K)
  have e : (fun p : (K → ℝ) × Seeds => glue K p.1 p.2) ⁻¹' (s : Set SeedKey).pi t = (univ.pi I) ×ˢ ((s' : Set SeedKey).pi t) := by
    ext ⟨v,w⟩
    simp only [mem_preimage, Set.mem_pi, mem_prod, mem_univ, true_implies, Finset.mem_coe]
    constructor
    · refine fun h => ⟨fun k => ?_,fun key hk => ?_⟩
      · by_cases hk : ((4,[],(k:ℕ)) : SeedKey) ∈ s
        · have := h _ hk; simpa [I, hk, glue] using this
        · simp [I, hk]
      · obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hk
        have := h _ h1; rwa [glue, dite_eq_right h2] at this
    · rintro ⟨h1,h2⟩ key hk
      by_cases hc : key.1 = 4 ∧ key.2.1 = [] ∧ key.2.2 ∈ K
      · obtain ⟨n,l,k⟩ := key
        obtain ⟨rfl,rfl,hc⟩ := hc
        have := h1 ⟨k,hc⟩
        simp only [I, hk, ite_true] at this
        simpa [glue, hc] using this
      · rw [glue, dite_eq_right hc]; exact h2 _ (Finset.mem_filter.2 ⟨hk,hc⟩)
  have h1 : ∀ key ∈ s', MeasurableSet (t key) := fun key _ => ht key
  rw [e, Measure.prod_prod, Measure.pi_pi, seedsLaw, Measure.infinitePi_pi _ h1, ← Finset.prod_filter_mul_prod_filter_not s (fun key : SeedKey => key.1 = 4 ∧ key.2.1 = [] ∧ key.2.2 ∈ K)]
  congr 1
  have e2 : ∀ k : K, seedLaw (I k) = if ((4,[],(k:ℕ)) : SeedKey) ∈ s then seedLaw (t (4,[],k)) else 1 := fun k => by
    by_cases hk : ((4,[],(k:ℕ)) : SeedKey) ∈ s <;> simp [I, hk]
  simp only [e2]
  rw [← Finset.prod_filter]
  refine Finset.prod_bij (fun k _ => ((4,[],(k:ℕ)) : SeedKey)) ?_ ?_ ?_ ?_
  · intro k hk; exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk).2,rfl,rfl,k.2⟩
  · intro a _ b _ h; exact Subtype.ext (by simpa using h)
  · rintro ⟨n,l,k⟩ hk
    obtain ⟨h1,rfl,rfl,h2⟩ := Finset.mem_filter.1 hk
    exact ⟨⟨k,h2⟩,by simpa using h1,rfl⟩
  · intro k _; rfl

/-- Coordinatewise affine maps keep null sets of the cube, as long as the values stay in the cube. -/
theorem affine_null (K : Finset ℕ) {S : Set (K → ℝ)} (hS : cubeLaw K S = 0) (α β : K → ℝ) (hα : ∀ k, α k ≠ 0) :
    ∀ᵐ v ∂cubeLaw K, (∀ k, α k * v k + β k ∈ Ioo (0:ℝ) 1) → (fun k => α k * v k + β k) ∉ S := by
  have h0 : cubeLaw K ≪ volume := by
    have e : cubeLaw K = volume.restrict (univ.pi fun _ => Ico 0 1) := by rw [volume_pi, Measure.restrict_pi_pi]; rfl
    rw [e]; exact Measure.restrict_le_self.absolutelyContinuous
  have h1 : (volume : Measure (K → ℝ)) (S ∩ univ.pi fun _ => Ioo 0 1) = 0 := by
    have e : cubeLaw K = volume.restrict (univ.pi fun _ => Ico 0 1) := by rw [volume_pi, Measure.restrict_pi_pi]; rfl
    rw [e, Measure.restrict_apply₀'] at hS
    · exact measure_mono_null (inter_subset_inter_right _ (pi_mono fun _ _ => Ioo_subset_Ico_self)) hS
    · exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet
  have hq : Measure.QuasiMeasurePreserving (fun v : K → ℝ => fun k => α k * v k + β k) volume volume := by
    have q1 : Measure.QuasiMeasurePreserving (fun v : K → ℝ => fun k => α k * v k) volume volume := by
      refine ⟨by fun_prop,?_⟩
      have := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := Matrix.diagonal α) (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun k _ => hα k)
      have e : (fun v : K → ℝ => fun k => α k * v k) = Matrix.toLin' (Matrix.diagonal α) := by funext v k; simp [Matrix.mulVec_diagonal]
      rw [e, this]; exact Measure.smul_absolutelyContinuous
    have q2 : Measure.QuasiMeasurePreserving (fun v : K → ℝ => v + β) volume volume := (measurePreserving_add_right volume β).quasiMeasurePreserving
    exact q2.comp q1
  have h2 := h0.ae_le (hq.ae (measure_eq_zero_iff_ae_notMem.1 h1))
  filter_upwards [h2] with v hv hc hn
  exact hv ⟨hn,fun k _ => hc k⟩

theorem onMarks_law (K : Finset ℕ) : seedsLaw.map (onMarks K) = cubeLaw K := by
  have h := congrArg (Measure.map (onMarks K)) (glue_law K)
  rw [Measure.map_map (onMarks_measurable K) (glue_measurable K)] at h
  have e : onMarks K ∘ (fun p : (K → ℝ) × Seeds => glue K p.1 p.2) = Prod.fst := by funext p k; simp [onMarks, glue]
  rw [e, Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h.symm

/-- Almost all marks: for almost all seeds, with every list of ranks. -/
theorem marks_ae {A : MosaicMarks → Prop} : (∀ᵐ u ∂mosaicMarkLaw, A u) ↔ ∀ l, ∀ᵐ s ∂seedsLaw, A (s,l) := by
  have e : mosaicMarkLaw = Measure.sum fun l : List ℕ => seedsLaw.map fun s => (s,l) := by
    have h1 : (Measure.count : Measure (List ℕ)) = Measure.sum Measure.dirac := rfl
    rw [mosaicMarkLaw, h1, Measure.prod_sum_right]
    exact congrArg _ (funext fun l => Measure.prod_dirac l)
  rw [e, Measure.ae_sum_iff]
  exact forall_congr' fun l => (MeasurableEmbedding.ae_map_iff (measurableEmbedding_prod_mk_right l))

variable {R : Type} [MeasurableSpace R] [StandardBorelSpace R]

/-- Uniqueness for almost every r and almost every u holds almost surely for the pair: the exceptional set is analytic. -/
theorem unique_joint (Γ : Measure R) [IsFiniteMeasure Γ] (K : Finset ℕ) {E : Set ((R × MosaicMarks) × Seeds)} (hE : MeasurableSet E)
    (uniq : ∀ᵐ r ∂Γ, ∀ᵐ u ∂mosaicMarkLaw, ∀ w w', ((r,u),w) ∈ E → ((r,u),w') ∈ E → ∀ k ∈ K, w (4,[],k) = w' (4,[],k)) :
    ∀ᵐ q ∂Γ.prod mosaicMarkLaw, ∀ w w', (q,w) ∈ E → (q,w') ∈ E → ∀ k ∈ K, w (4,[],k) = w' (4,[],k) := by
  have sf := P599.marks_sfinite
  let B : Set ((R × MosaicMarks) × (Seeds × Seeds)) := {p | ((p.1,p.2.1) ∈ E ∧ (p.1,p.2.2) ∈ E) ∧ ∃ k ∈ K, p.2.1 (4,[],k) ≠ p.2.2 (4,[],k)}
  have hB : MeasurableSet B := by
    refine (((measurable_fst.prodMk measurable_snd.fst) hE).inter ((measurable_fst.prodMk measurable_snd.snd) hE)).inter ?_
    have e : {p : (R × MosaicMarks) × (Seeds × Seeds) | ∃ k ∈ K, p.2.1 (4,[],k) ≠ p.2.2 (4,[],k)} = ⋃ k ∈ K, {p | p.2.1 (4,[],k) = p.2.2 (4,[],k)}ᶜ := by ext p; simp
    have h : MeasurableSet {p : (R × MosaicMarks) × (Seeds × Seeds) | ∃ k ∈ K, p.2.1 (4,[],k) ≠ p.2.2 (4,[],k)} := by
      rw [e]; exact K.measurableSet_biUnion fun k _ => (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    exact h
  let := upgradeStandardBorel (R × MosaicMarks)
  have hn : NullMeasurableSet (Prod.fst '' B) (Γ.prod mosaicMarkLaw) := InteractingSLE.analyticSet_nullMeasurableSet_of_sFinite (hB.analyticSet_image measurable_fst) _
  have h0 : (Γ.prod mosaicMarkLaw) (Prod.fst '' B) = 0 := by
    obtain ⟨T,t1,t2,t3⟩ := hn.exists_measurable_subset_ae_eq
    rw [← measure_congr t3, Measure.measure_prod_null t2]
    filter_upwards [uniq] with r hr
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hr] with u hu hT
    obtain ⟨⟨q,w,w'⟩,⟨⟨h1,h2⟩,k,hk,h3⟩,rfl⟩ := t1 hT
    exact h3 (hu w w' h1 h2 k hk)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with q hq w w' h1 h2 k hk
  by_contra h
  exact hq ⟨(q,w,w'),⟨⟨h1,h2⟩,k,hk,h⟩,rfl⟩

/-- **Density from uniqueness and local affineness.** -/
theorem density (Γ : Measure R) [IsFiniteMeasure Γ] (K : Finset ℕ) {E : Set ((R × MosaicMarks) × Seeds)} (hE : MeasurableSet E) (cube : ∀ q w, (q,w) ∈ E → ∀ key, w key ∈ Ioo (0:ℝ) 1)
    (uniq : ∀ᵐ r ∂Γ, ∀ᵐ u ∂mosaicMarkLaw, ∀ w w', ((r,u),w) ∈ E → ((r,u),w') ∈ E → ∀ k ∈ K, w (4,[],k) = w' (4,[],k)) (P : R → MosaicMarks → Prop)
    (aff : ∀ᵐ r ∂Γ, ∃ A : Set (ℝ × ℝ), A.Countable ∧ (∀ c ∈ A, c.1 ≠ 0) ∧ ∀ᵐ u ∂mosaicMarkLaw, P r u → ∀ w, ((r,u),w) ∈ E → ∀ k ∈ K, ∃ c ∈ A, w (4,[],k) = c.1 * u.1 (4,[],k) + c.2) :
    ∃ (F : R × MosaicMarks → Seeds) (D : Set (R × MosaicMarks)), Measurable F ∧ MeasurableSet D ∧
      (∀ᵐ r ∂Γ, ∀ᵐ u ∂mosaicMarkLaw, P r u → ∀ w, ((r,u),w) ∈ E → (r,u) ∈ D ∧ ∀ k ∈ K, F (r,u) (4,[],k) = w (4,[],k)) ∧
      ∀ N : Set Seeds, MeasurableSet N → seedsLaw N = 0 → ∀ r, ∀ᵐ u ∂mosaicMarkLaw, (r,u) ∈ D → ∀ᵐ w ∂seedsLaw, mix (K : Set ℕ) (F (r,u)) w ∉ N := by
  have sf := P599.marks_sfinite
  obtain ⟨T,t1,t2,t3⟩ := exists_measurable_superset_of_null (unique_joint Γ K hE uniq)
  let S : Set (Seeds × (R × MosaicMarks)) := {p | (p.2,p.1) ∈ E ∧ p.2 ∉ T}
  have hS : MeasurableSet S := (measurable_swap hE).inter (measurable_snd t2.compl)
  let cut : Seeds → Seeds := fun w => mix (K : Set ℕ) w 0
  have hcut : Measurable cut := (mix_measurable (K : Set ℕ)).comp (measurable_id.prodMk measurable_const)
  obtain ⟨F,hF,hF'⟩ := K13.borel_reading hS hcut (by
    rintro w w' q ⟨h1,h2⟩ ⟨h3,-⟩
    have h4 : ∀ w w', (q,w) ∈ E → (q,w') ∈ E → ∀ k ∈ K, w (4,[],k) = w' (4,[],k) := by by_contra h; exact h2 (t1 h)
    have h5 := h4 w w' h1 h3
    funext ⟨n,l,k⟩
    simp only [cut, mix]
    split_ifs with hk
    · obtain ⟨rfl,rfl,hk⟩ := hk; exact h5 k hk
    · rfl)
  let g : List ℕ → R × Seeds → (K → ℝ) := fun l p => onMarks K (F (p.1,(p.2,l)))
  have hg : ∀ l, Measurable (g l) := fun l => (onMarks_measurable K).comp (hF.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  -- the law of the marks F (r,·) in K, for each list l of ranks
  let κ : List ℕ → Kernel R (K → ℝ) := fun l => (Kernel.id ×ₖ Kernel.const R seedsLaw).map (g l)
  have hκ : ∀ l r, κ l r = seedsLaw.map fun s => g l (r,s) := fun l r => by
    rw [Kernel.map_apply _ (hg l), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod, Measure.map_map (hg l) measurable_prodMk_left]
    rfl
  have fκ : ∀ l, IsFiniteKernel (κ l) := fun l => by infer_instance
  let η : Kernel R (K → ℝ) := Kernel.const R (cubeLaw K)
  have hgr : ∀ l r, Measurable fun s => g l (r,s) := fun l r => (hg l).comp measurable_prodMk_left
  let D : Set (R × MosaicMarks) := ⋂ l, {q | q.2.2 = l → (q.1,g l (q.1,q.2.1)) ∉ (κ l).mutuallySingularSet η}
  have hD : MeasurableSet D := .iInter fun l => by
    have h1 : MeasurableSet {q : R × MosaicMarks | q.2.2 = l} := (measurable_snd.comp measurable_snd) (measurableSet_singleton l)
    have h2 : MeasurableSet {q : R × MosaicMarks | (q.1,g l (q.1,q.2.1)) ∈ (κ l).mutuallySingularSet η} :=
      (measurable_fst.prodMk ((hg l).comp (measurable_fst.prodMk measurable_snd.fst))) (Kernel.measurableSet_mutuallySingularSet _ _)
    convert (h1.inter h2).compl using 1
    ext q; simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, not_and]
  have memD : ∀ r s l, (r,(s,l)) ∈ D ↔ g l (r,s) ∉ (κ l).mutuallySingularSetSlice η r := fun r s l => by
    simp only [D, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => h l rfl,fun h l' e => by subst e; exact h⟩
  refine ⟨F,D,hF,hD,?_,fun N hN h0 r => ?_⟩
  · filter_upwards [aff,Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 t3)] with r ⟨A,hA,hα,h⟩ hT
    rw [marks_ae]
    intro l
    have h1 := marks_ae.1 h l
    have h2 := marks_ae.1 hT l
    have hS0 : cubeLaw K ((κ l).mutuallySingularSetSlice η r) = 0 := Kernel.measure_mutuallySingularSetSlice (κ l) η r
    have h3 : ∀ᵐ s ∂seedsLaw, ∀ n : K → A, (∀ k, (n k).1.1 * onMarks K s k + (n k).1.2 ∈ Ioo (0:ℝ) 1) →
        (fun k => (n k).1.1 * onMarks K s k + (n k).1.2) ∉ (κ l).mutuallySingularSetSlice η r := by
      have := hA.to_subtype
      refine ae_all_iff.2 fun n => ?_
      have := affine_null K hS0 (fun k => (n k).1.1) (fun k => (n k).1.2) fun k => hα _ (n k).2
      rw [← onMarks_law K] at this
      exact ae_of_ae_map (onMarks_measurable K).aemeasurable this
    filter_upwards [h1,h2,h3] with s h1 h2 h3 hP w hw
    have e1 : ∀ k ∈ K, F (r,(s,l)) (4,[],k) = w (4,[],k) := fun k hk => by
      rw [← hF' w _ ⟨hw,h2⟩]; simp [cut, mix, hk]
    refine ⟨(memD r s l).2 ?_,e1⟩
    choose n0 hn0 hn using fun k : K => h1 hP w hw k k.2
    let n : K → A := fun k => ⟨n0 k,hn0 k⟩
    have e2 : g l (r,s) = fun k => (n k).1.1 * onMarks K s k + (n k).1.2 := by
      funext k; exact (e1 k k.2).trans (hn k)
    rw [e2]
    exact h3 n fun k => by have := cube _ _ hw (4,[],k); rw [hn k] at this; exact this
  · rw [marks_ae]
    intro l
    have h1 : ∀ᵐ v ∂cubeLaw K, ∀ᵐ w ∂seedsLaw, glue K v w ∉ N := by
      have : ∀ᵐ p ∂(cubeLaw K).prod seedsLaw, glue K p.1 p.2 ∉ N :=
        ae_of_ae_map (p := fun s => s ∉ N) (glue_measurable K).aemeasurable (by rw [glue_law]; exact measure_eq_zero_iff_ae_notMem.1 h0)
      exact Measure.ae_ae_of_ae_prod this
    obtain ⟨B,b1,b2,b3⟩ := exists_measurable_superset_of_null h1
    have h2 : κ l r (B ∩ ((κ l).mutuallySingularSetSlice η r)ᶜ) = 0 := by
      have e : η.withDensity ((κ l).rnDeriv η) r (B ∩ ((κ l).mutuallySingularSetSlice η r)ᶜ) + (κ l).singularPart η r (B ∩ ((κ l).mutuallySingularSetSlice η r)ᶜ) =
          κ l r (B ∩ ((κ l).mutuallySingularSetSlice η r)ᶜ) :=
        congrArg (fun k : Kernel R (K → ℝ) => k r (B ∩ ((κ l).mutuallySingularSetSlice η r)ᶜ)) (Kernel.rnDeriv_add_singularPart (κ l) η)
      rw [← e, Kernel.singularPart_of_subset_compl_mutuallySingularSetSlice inter_subset_right, add_zero]
      exact (Kernel.withDensity_absolutelyContinuous (κ := η) ((κ l).rnDeriv η) r) (measure_mono_null inter_subset_left b3)
    rw [hκ, Measure.map_apply (hgr l r) (b2.inter (Kernel.measurableSet_mutuallySingularSetSlice _ _ _).compl)] at h2
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with s hs hd
    have h3 : g l (r,s) ∉ B := fun hB => hs ⟨hB,(memD r s l).1 hd⟩
    have h4 : ∀ᵐ w ∂seedsLaw, glue K (g l (r,s)) w ∉ N := by by_contra h; exact h3 (b1 h)
    filter_upwards [h4] with w hw
    rw [mix_glue]; exact hw

end CriticalFK.P2068
