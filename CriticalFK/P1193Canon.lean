import CriticalFK.P1193Law
import CriticalFK.P1193Joint
import CriticalFK.P564Plan
import CriticalFK.P316

/-! P1193: the limit laws of the entries, independent for different entries, give the canonical kernel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1193
open I01 P564

/-- The data of entry number `i`. -/
def entryOf (i : ℕ) (h : ScaledHeader) : Entry := (h.1.2 i, h.1.1.2 i, h.2 i)

theorem entryOf_continuous (i : ℕ) : Continuous (entryOf i) :=
  ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).prodMk
    (((continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
      ((continuous_apply i).comp continuous_snd))

theorem entryOf_measurable (i : ℕ) : Measurable (entryOf i) :=
  ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
    (((measurable_pi_apply i).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

/-- Law of the canonical tree of entry number `i` of a finite header. -/
def finLaw (i : ℕ) (e : ℝ × Header) : Measure S12.PrimaryInput :=
  (freshDisk (e.2.2 i)).map fun v => canonicalTree e.1 i (v, e.2)

theorem canonical_measurable (i : ℕ) (e : ℝ × Header) :
    Measurable fun v : S08.Filling × Seeds => canonicalTree e.1 i (v, e.2) :=
  (canonicalTree_measurable e.1 i).comp measurable_prodMk_right

theorem finLaw_probability (i : ℕ) (e : ℝ × Header) : IsProbabilityMeasure (finLaw i e) :=
  prob_map (freshDisk_probability _) (canonical_measurable i e)

theorem finLaw_none {i : ℕ} {e : ℝ × Header} (h : e.2.2 i = none) :
    finLaw i e = Measure.dirac S12.emptyPrimary := by
  have h1 : (fun v : S08.Filling × Seeds => canonicalTree e.1 i (v, e.2)) = fun _ => S12.emptyPrimary := by
    funext v; simp [canonicalTree, h]
  have := freshDisk_probability (e.2.2 i)
  rw [finLaw, h1, Measure.map_const, measure_univ, one_smul]

theorem finLaw_some {i n : ℕ} {e : ℝ × Header} (h : e.2.2 i = some n) :
    finLaw i e = entryLaw e.1 n (e.2.1.2 i) := by
  have h1 : (fun v : S08.Filling × Seeds => canonicalTree e.1 i (v, e.2)) =
      fun v => entryTree e.1 v.1 v.2 (e.2.1.2 i) := by
    funext v; simp [canonicalTree, h]
  rw [finLaw, h1, h, entryLaw]

/-- Large `P`, and scaled entry data near `h`. -/
def along (h : ScaledHeader) : Filter (ℝ × Header) :=
  comap Prod.fst atTop ⊓ comap (fun e => scaleHeader e.1 e.2) (𝓝 h)

theorem finLaw_tendsto (hC : ∀ d, Claim d) {h : ScaledHeader} (hh : RegularHeader h) (i : ℕ)
    (g : S12.PrimaryInput →ᵇ ℝ) :
    Tendsto (fun e => ∫ t, g t ∂finLaw i e) (along h) (𝓝 (∫ t, g t ∂lawOf (entryOf i h))) := by
  obtain ⟨_, _, _⟩ := good_scaled
  let _ := pseudoMetrizableSpacePseudoMetric ScaledHeader
  have hx : entryOf i h ∈ regular := hh i
  have : (along h).IsCountablyGenerated := by unfold along; infer_instance
  refine tendsto_of_seq_tendsto fun y hy => ?_
  obtain ⟨hy1, hy2⟩ := tendsto_inf.1 hy
  have hP : Tendsto (fun j => (y j).1) atTop atTop := tendsto_comap_iff.1 hy1
  have hE : Tendsto (fun j => entryOf i (scaleHeader (y j).1 (y j).2)) atTop (𝓝 (entryOf i h)) :=
    ((entryOf_continuous i).tendsto h).comp (tendsto_comap_iff.1 hy2)
  have hs : Tendsto (fun j => scaledSize (y j).1 ((y j).2.2 i)) atTop (𝓝 (entryOf i h).1) :=
    (continuous_fst.tendsto _).comp hE
  cases hx1 : (entryOf i h).1 with
  | inl u =>
    have h1 : ∀ᶠ j in atTop, (y j).2.2 i = none := by
      have := hs.eventually (isOpen_range_inl.mem_nhds (by rw [hx1]; exact mem_range_self u))
      filter_upwards [this] with j hj
      cases hn : (y j).2.2 i with
      | none => rfl
      | some n => rw [hn] at hj; obtain ⟨v, hv⟩ := hj; cases hv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1] with j hj
    change _ = ∫ t, g t ∂finLaw i (y j)
    rw [finLaw_none hj, lawOf_absent hx1]
  | inr r =>
    have h1 : ∀ᶠ j in atTop, (y j).2.2 i = some (((y j).2.2 i).getD 0) := by
      have := hs.eventually (isOpen_range_inr.mem_nhds (by rw [hx1]; exact mem_range_self r))
      filter_upwards [this] with j hj
      cases hn : (y j).2.2 i with
      | none => rw [hn] at hj; obtain ⟨v, hv⟩ := hj; cases hv
      | some n => rfl
    have h2 : Tendsto (fun j => ((((y j).2.2 i).getD 0 : ℕ) : ℝ) / (y j).1) atTop (𝓝 r) := by
      have a := (val_continuous.tendsto _).comp hs
      rw [hx1] at a
      refine Tendsto.congr' ?_ a
      filter_upwards [h1] with j hj
      change val (scaledSize (y j).1 ((y j).2.2 i)) = _
      rw [hj]; rfl
    have near : Near (fun j => (y j).1) (fun j => ((y j).2.2 i).getD 0) (fun j => (y j).2.1.2 i) r
        (entryOf i h).2.1 (entryOf i h).2.2 :=
      ⟨hP, h2, ((continuous_fst.comp continuous_snd).tendsto _).comp hE,
        fun _ => ((continuous_snd.comp continuous_snd).tendsto _).comp hE⟩
    refine ((lawOf_present hC hx hx1).lim _ _ _ near g).congr' ?_
    filter_upwards [h1] with j hj
    change _ = ∫ t, g t ∂finLaw i (y j)
    rw [finLaw_some hj]

/-- Limit laws of the trees of single entries, for all depths, give the canonical kernel. -/
theorem Gap5_of_claims (hC : ∀ d, Claim d) : P564.Gap5 := by
  obtain ⟨K, hK, hKr, hKc⟩ := entry_kernel hC
  obtain ⟨_, _, _⟩ := good_input
  obtain ⟨_, _, _⟩ := good_scaled
  let Θ : Kernel ScaledHeader TreeArray := ⟨fun h => Measure.infinitePi fun i : ℕ => K (entryOf i h),
    P316.measurable_infinitePi _ fun i => K.measurable.comp (entryOf_measurable i)⟩
  have hΘ : IsMarkovKernel Θ := ⟨fun h => by
    change IsProbabilityMeasure (Measure.infinitePi fun i : ℕ => K (entryOf i h))
    infer_instance⟩
  have hl : ∀ (I : Finset ℕ) (f : (ScaledHeader × (I → S12.PrimaryInput)) →ᵇ ℝ) (x : ScaledHeader),
      limitMean Θ I f x = ∫ t, f (x, t) ∂Measure.pi fun i : I => K (entryOf i x) := fun I f x => by
    rw [← Measure.infinitePi_map_restrict (μ := fun i : ℕ => K (entryOf i x)), integral_map
      (Finset.measurable_restrict I).aemeasurable
      (f.continuous.measurable.comp measurable_prodMk_left).aestronglyMeasurable]
    rfl
  have hf : ∀ (I : Finset ℕ) (f : (ScaledHeader × (I → S12.PrimaryInput)) →ᵇ ℝ) (e : ℝ × Header),
      freshMean I f e = ∫ t, f (scaleHeader e.1 e.2, t) ∂Measure.pi fun i : I => finLaw i e := fun I f e => by
    have := fun i => freshDisk_probability (e.2.2 i)
    have := fun i => finLaw_probability i e
    have a := Measure.pi_map_pi (μ := fun i : I => freshDisk (e.2.2 i))
      (f := fun (i : I) v => canonicalTree e.1 i (v, e.2)) (hμ := fun i => by
        have := finLaw_probability i e
        unfold finLaw at this
        infer_instance) (fun i => (canonical_measurable i e).aemeasurable)
    have b : Measurable fun (v : I → S08.Filling × Seeds) (i : I) => canonicalTree e.1 i (v i, e.2) :=
      measurable_pi_iff.2 fun i => (canonical_measurable i e).comp (measurable_pi_apply i)
    unfold finLaw
    rw [← a]
    have c : Measurable fun t : I → S12.PrimaryInput => f (scaleHeader e.1 e.2, t) :=
      f.continuous.measurable.comp measurable_prodMk_left
    exact (integral_map b.aemeasurable c.aestronglyMeasurable).symm
  refine ⟨Θ, hΘ, fun h hh I f => ⟨?_, ?_⟩⟩
  · have a := joint good_scaled good_input (l := 𝓝 h) (x := id) tendsto_id
      (μ := fun x (i : I) => K (entryOf i x)) (ν := fun i : I => K (entryOf i h)) (fun _ _ => inferInstance)
      (fun _ => inferInstance) (fun i g => (hKc g _ (hh i)).tendsto.comp ((entryOf_continuous i).tendsto h)) f
    change Tendsto _ _ (𝓝 (limitMean Θ I f h))
    simp only [funext (hl I f)]
    exact a
  · have a := joint good_scaled good_input (l := along h) (x := fun e => scaleHeader e.1 e.2)
      (tendsto_comap_iff.1 inf_le_right)
      (μ := fun e (i : I) => finLaw i e) (ν := fun i : I => K (entryOf i h)) (fun e i => finLaw_probability i e)
      (fun _ => inferInstance) (fun i g => by rw [hKr _ (hh i)]; exact finLaw_tendsto hC hh i g) f
    rw [funext (hf I f), hl I f h]
    exact a

end CriticalFK.P1193
