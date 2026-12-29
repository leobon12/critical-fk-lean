import CriticalFK.P705Tie
import CriticalFK.P705Sides
import CriticalFK.P1433

/-! P705: two different loops of the critical sphere never have sides of the same area, and no loop halves the area. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open S01 MoT.S03S2 I01 ST3 P54
open P1433 (GoodShape good_shape rescaled chaosOf l22 good_rescaled chaos_rescaled)

theorem h26 : S01.P2_6 := P266.limit_law.1

/-- The cylinder field of a sample, with its height and its position, is a rescaled one. -/
theorem sampler_rescaled (ω : ShapeSample) (b s : ℝ) :
    translateCylinder s (shift (cylinderShape 0 ω) b) =
      rescaled (Real.exp (-s) : ℂ) (ω, b + Real.log (criticalTotal ω).toReal / 2) := by
  have hx : (Real.exp (-s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
  rw [P1433.translate_mul, rescaled, criticalCylinderField, P1433.mul_shift _ _ hx, P1433.mul_shift _ _ hx,
    P1433.shift_shift]
  congr 1
  ring

theorem map_pos {μ : Measure ℂ} (h : GoodChaos deletedPlane μ) {x : ℂ} (hx : x ≠ 0) {V : Set ℂ} (hV : IsOpen V)
    (hn : V.Nonempty) : μ.map (fun z => x * z) V ≠ 0 := by
  have hc : Continuous fun z : ℂ => x * z := by fun_prop
  rw [Measure.map_apply hc.measurable hV.measurableSet]
  obtain ⟨v, hv⟩ := hn
  have hne : ((fun z : ℂ => x * z) ⁻¹' V).Nonempty :=
    ⟨x⁻¹ * v, by change x * (x⁻¹ * v) ∈ V; rwa [mul_inv_cancel_left₀ hx]⟩
  obtain ⟨w, h1, h2⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _ (hV.preimage hc) hne
  exact fun h0 => (h.2.2 _ ((hV.preimage hc).inter deletedPlane.isOpen) inter_subset_right
    ⟨w, h1, (P50.mem_deleted w).2 h2⟩).ne' (measure_mono_null inter_subset_left h0)

theorem fine_rescaled {ω : ShapeSample} (h : GoodShape ω) (hg : GoodChaos deletedPlane (normalizedCylinderArea ω))
    {v : ℂ} (hv : v ≠ 0) (c : ℝ) : Fine (rescaled v (ω, c)) := by
  obtain ⟨h1, h2, -, -⟩ := good_rescaled h hv c
  refine ⟨h1.2, fun U hU hn => ?_, h2⟩
  have e : cylArea (rescaled v (ω, c)) = _ := chaos_rescaled h hv c
  rw [e, Measure.smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    (map_pos hg (inv_ne_zero hv) (TopologicalSpace.isOpen_of_mem_countableBasis hU) hn)

theorem unit_rescaled {ω : ShapeSample} (h : GoodShape ω) {v : ℂ} (hv : v ≠ 0) (c : ℝ) :
    unitArea (rescaled v (ω, c)) = (normalizedCylinderArea ω).map fun z => v⁻¹ * z := by
  have hp := h.2.2
  have hm : Measurable fun z : ℂ => v⁻¹ * z := by fun_prop
  have hpm : IsProbabilityMeasure ((normalizedCylinderArea ω).map fun z => v⁻¹ * z) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hp
  have e : cylArea (rescaled v (ω, c)) = _ := chaos_rescaled h hv c
  rw [unitArea, e, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top, one_smul]

/-- The points of the cylinder at which the dilated sets have the same normalized area. -/
def shapeTie (A B : Set ℂ) (ω : ShapeSample) : Set ℂ :=
  {z | z ≠ 0 ∧ normalizedCylinderArea ω (dil z A) = normalizedCylinderArea ω (dil z B)}

theorem tie_rescaled {ω : ShapeSample} (h : GoodShape ω) {v : ℂ} (hv : v ≠ 0) (c : ℝ) {A B : Set ℂ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    unitArea (rescaled v (ω, c)) (tieSet A B (rescaled v (ω, c))) = normalizedCylinderArea ω (shapeTie A B ω) := by
  have hm : Measurable fun z : ℂ => v⁻¹ * z := by fun_prop
  have mT : MeasurableSet (tieSet A B (rescaled v (ω, c))) :=
    (measurable_const.prodMk measurable_id : Measurable fun z : ℂ => (rescaled v (ω, c), z)) (measurableSet_tie hA hB)
  have md : ∀ (z : ℂ) {S : Set ℂ}, MeasurableSet S → MeasurableSet (dil z S) := fun z S hS =>
    (measurable_const.mul measurable_id : Measurable fun w : ℂ => z⁻¹ * w) hS
  have hd : ∀ (z : ℂ) (S : Set ℂ), (fun w : ℂ => v⁻¹ * w) ⁻¹' dil (v⁻¹ * z) S = dil z S := by
    intro z S
    ext w
    change (v⁻¹ * z)⁻¹ * (v⁻¹ * w) ∈ S ↔ z⁻¹ * w ∈ S
    rw [show (v⁻¹ * z)⁻¹ * (v⁻¹ * w) = z⁻¹ * w by rw [mul_inv, inv_inv]; field_simp]
  conv_lhs => rw [unit_rescaled h hv c]
  rw [Measure.map_apply hm mT]
  congr 1
  ext z
  change (v⁻¹ * z ≠ 0 ∧ _) ↔ _
  rw [unit_rescaled h hv c, Measure.map_apply hm (md _ hA), Measure.map_apply hm (md _ hB), hd, hd]
  simp [shapeTie, hv]

def shapeKernel : Kernel ShapeSample ℂ := ⟨normalizedCylinderArea, P51.measurable_normalizedCylinderArea⟩
instance : IsFiniteKernel shapeKernel := ⟨1, ENNReal.one_lt_top, P51.normalizedCylinderArea_le_one⟩

theorem measurable_shapeDil {S : Set ℂ} (hS : MeasurableSet S) :
    Measurable fun p : ShapeSample × ℂ => normalizedCylinderArea p.1 (dil p.2 S) := measurable_dil_of shapeKernel hS

theorem measurableSet_shapeTie {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet {p : ShapeSample × ℂ | p.2 ∈ shapeTie A B p.1} :=
  ((measurable_snd (measurableSet_singleton 0)).compl).inter
    (measurableSet_eq_fun (measurable_shapeDil hA) (measurable_shapeDil hB))

/-- No ties for the sampled point of the cylinder. -/
theorem shape_tie {A B O : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hO : IsOpen O) (hne : O.Nonempty)
    (hOA : O ⊆ A) (hOB : Disjoint O B) : ∀ᵐ p ∂planeSampleLaw, p.2 ∉ shapeTie A B p.1 := by
  let G := gaussianReal 0 1
  let P := (shapeLaw.prod G).prod G
  let f : (ShapeSample × ℝ) × ℝ → CylinderField := fun s => translateCylinder s.2 (shift (cylinderShape 0 s.1.1) s.1.2)
  have hf : Measurable f := P35.measurable_sampler
  have good : ∀ᵐ s ∂P, GoodShape s.1.1 ∧ GoodChaos deletedPlane (normalizedCylinderArea s.1.1) :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae
      (good_shape.and (normalizedCylinderArea_good_of h26 l22)))
  have hx : ∀ s : ℝ, (Real.exp (-s) : ℂ) ≠ 0 := fun s => Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
  have HF : MostlyFine (S16.maximumSampler G G) := by
    refine fun S mS hS => (ae_map_iff hf.aemeasurable mS).2 ?_
    filter_upwards [good] with s hs
    refine hS _ ?_
    change Fine (translateCylinder s.2 (shift (cylinderShape 0 s.1.1) s.1.2))
    rw [sampler_rescaled]
    exact fine_rescaled hs.1 hs.2 (hx _) _
  have h1 := tie_all P1433.gauss_class P1433.gauss_class HF hA hB hO hne hOA hOB
  have h2 : ∀ᵐ s ∂P, normalizedCylinderArea s.1.1 (shapeTie A B s.1.1) = 0 := by
    filter_upwards [ae_of_ae_map hf.aemeasurable h1, good] with s hs hg
    change unitArea (translateCylinder s.2 (shift (cylinderShape 0 s.1.1) s.1.2))
      (tieSet A B (translateCylinder s.2 (shift (cylinderShape 0 s.1.1) s.1.2))) = 0 at hs
    rwa [sampler_rescaled, tie_rescaled hg.1 (hx _) _ hA hB] at hs
  have h3 : ∀ᵐ ω ∂shapeLaw, normalizedCylinderArea ω (shapeTie A B ω) = 0 := by
    have e : P.map (fun s => s.1.1) = shapeLaw := by
      have e1 : P.map Prod.fst = shapeLaw.prod G := by simp [P]
      have e2 : (shapeLaw.prod G).map Prod.fst = shapeLaw := by simp
      rw [← e2, ← e1, Measure.map_map measurable_fst measurable_fst]; rfl
    rw [← e]
    exact (ae_map_iff measurable_fst.fst.aemeasurable
      ((Kernel.measurable_kernel_prodMk_left (κ := shapeKernel) (measurableSet_shapeTie hA hB))
        (measurableSet_singleton 0))).2 h2
  have hN := measurableSet_shapeTie hA hB
  change planeSampleLaw {p | ¬ p.2 ∉ shapeTie A B p.1} = 0
  simp only [not_not]
  rw [planeSampleLaw, Measure.bind_apply hN measurable_planeSampleKernel.aemeasurable, lintegral_congr_ae
    (g := fun _ => 0) ?_, lintegral_zero]
  filter_upwards [h3] with ω h
  rw [oneKernel, Measure.map_apply measurable_prodMk_left hN]
  exact h

/-- **Two sets of the sphere never have the same critical area**, when some open set lies in the first one and off the
second one. -/
theorem state_tie {A B O : Set ST2.Sphere} (hA : MeasurableSet A) (hB : MeasurableSet B) (hO : IsOpen O)
    (hne : O.Nonempty) (hOA : O ⊆ A) (hOB : Disjoint O B) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), (s.2 : Measure ST2.Sphere) A ≠ (s.2 : Measure ST2.Sphere) B := by
  have hpt := P49.measurable_pt
  have hOn : (pt ⁻¹' O).Nonempty := by
    obtain ⟨x, hx, ⟨z, rfl⟩⟩ := OnePoint.denseRange_coe.inter_open_nonempty O hO hne
    exact ⟨z, hx⟩
  have h1 := shape_tie (hpt hA) (hpt hB) (hO.preimage OnePoint.continuous_coe) hOn (preimage_mono hOA) (hOB.preimage pt)
  have ha : ∀ᵐ ω ∂shapeLaw, ((criticalCylinderState ω).2 : Measure ST2.Sphere) = (normalizedCylinderArea ω).map pt :=
    criticalCylinderState_area_of_limit h26
  have mS : MeasurableSet {s : ST2.State | (s.2 : Measure ST2.Sphere) A ≠ (s.2 : Measure ST2.Sphere) B} :=
    (measurableSet_eq_fun ((Measure.measurable_coe hA).comp P49.state_area_measurable)
      ((Measure.measurable_coe hB).comp P49.state_area_measurable)).compl
  have he := P1433.ends
  have hs : Measurable fun p : ShapeSample × ℂ => (p.1, pt p.2) := measurable_fst.prodMk (hpt.comp measurable_snd)
  have h0 : AEMeasurable endMarkedState (planeSampleLaw.map fun p => (p.1, pt p.2)) := by
    rw [planeSampleLaw_map_sphere]; exact he.2.1
  rw [← he.2.2.2, ← planeSampleLaw_map_sphere, AEMeasurable.map_map_of_aemeasurable h0 hs.aemeasurable]
  refine (ae_map_iff (h0.comp_measurable hs) mS).2 ?_
  filter_upwards [h1, planeSampleLaw_ae_shape h26 ha, planeSampleLaw_nonzero h26 l22] with p h2 h3 h4 h5
  refine h2 ⟨h4, ?_⟩
  have e : ∀ {S : Set ST2.Sphere}, MeasurableSet S → ((endMarkedState (p.1, pt p.2)).2 : Measure ST2.Sphere) S =
      normalizedCylinderArea p.1 (dil p.2 (pt ⁻¹' S)) := by
    intro S hS
    have mn := (ST2.normalizingMap ![pt 0, pt p.2, pole]).symm.continuous.measurable
    rw [endMarkedState, P49.resampledState_area, h3, Measure.map_apply mn hS, Measure.map_apply hpt (mn hS)]
    congr 1
    ext w
    change (ST2.normalizingMap ![pt 0, pt p.2, pole]).symm (pt w) ∈ S ↔ pt (p.2⁻¹ * w) ∈ S
    rw [normalizing_end_inverse_pt h4]
  rw [← e hA, ← e hB]
  exact h5

/-- One side of a loop and a side of a loop with another trace. -/
theorem loops_tie {L L' : Loop} (h : L.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace) (h' : L'.IsSimple)
    (hi' : (OnePoint.infty : ST3.Sphere) ∉ L'.trace) (hd : Disjoint L.trace L'.trace) (b : Bool) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      (s.2 : Measure ST3.Sphere) (S08.sideDomain L false) ≠ (s.2 : Measure ST3.Sphere) (S08.sideDomain L' b) := by
  have T := P495.sideDomains_twoSides h hi
  have o' := fun c => P495.sideDomain_open h' hi' c
  obtain ⟨p, hp⟩ : L.trace.Nonempty := by
    by_contra hc
    have hu := T.union
    rw [not_nonempty_iff_eq_empty.1 hc, compl_empty] at hu
    obtain ⟨x, -, hx⟩ := (isPreconnected_univ (α := ST3.Sphere)) _ _ T.openA T.openB hu.symm.subset
      (by simpa using T.connA.nonempty) (by simpa using T.connB.nonempty)
    exact T.disj.le_bot hx
  have hp' : p ∈ S08.sideDomain L' b ∪ S08.sideDomain L' (!b) := by
    by_contra hc; exact hd.le_bot ⟨hp, P192.sides_cover L' b hc⟩
  rcases hp' with hb | hb
  · refine (state_tie (o' b).measurableSet T.openA.measurableSet ((o' b).inter T.openB) ?_ inter_subset_left
      (T.disj.symm.mono_left inter_subset_right)).mono fun s hs => hs.symm
    exact mem_closure_iff.1 (T.clB hp) _ (o' b) hb
  · refine state_tie T.openA.measurableSet (o' b).measurableSet ((o' (!b)).inter T.openA) ?_ inter_subset_right
      ((P192.sides_disjoint L' b).symm.mono_left inter_subset_left)
    exact mem_closure_iff.1 (T.clA hp) _ (o' (!b)) hb

/-- No loop halves the area. -/
theorem half_tie {L : Loop} (h : L.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      (s.2 : Measure ST3.Sphere) (S08.sideDomain L false) ≠ (s.2 : Measure ST3.Sphere) (S08.sideDomain L true) := by
  have T := P495.sideDomains_twoSides h hi
  exact state_tie T.openA.measurableSet T.openB.measurableSet T.openA T.connA.nonempty Subset.rfl T.disj

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

/-- Two loops of the pair have a common area, or the first one halves the area. -/
def BadPair (s : ST2.State) (q : Loop × Loop) : Prop :=
  (q.1 ≠ q.2 ∧ ∃ b, S08.sideArea (s, q.1, false) = S08.sideArea (s, q.2, b)) ∨
    S08.sideArea (s, q.1, false) = S08.sideArea (s, q.1, true)

theorem measurableSet_bad : MeasurableSet {p : ST2.State × (Loop × Loop) | BadPair p.1 p.2} := by
  have m : ∀ (b : Bool), Measurable fun p : ST2.State × Loop => S08.sideArea (p.1, p.2, b) := fun b =>
    P170.measurable_sideArea.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have m1 : ∀ (b : Bool), Measurable fun p : ST2.State × (Loop × Loop) => S08.sideArea (p.1, p.2.1, b) := fun b =>
    (m b).comp (measurable_fst.prodMk measurable_snd.fst)
  have m2 : ∀ (b : Bool), Measurable fun p : ST2.State × (Loop × Loop) => S08.sideArea (p.1, p.2.2, b) := fun b =>
    (m b).comp (measurable_fst.prodMk measurable_snd.snd)
  have h1 : MeasurableSet {p : ST2.State × (Loop × Loop) | p.2.1 ≠ p.2.2} :=
    (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl
  have h2 : MeasurableSet {p : ST2.State × (Loop × Loop) | ∃ b, S08.sideArea (p.1, p.2.1, false) = S08.sideArea (p.1, p.2.2, b)} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun b => measurableSet_eq_fun (m1 false) (m2 b)
  exact (h1.inter h2).union (measurableSet_eq_fun (m1 false) (m1 true))

theorem sideArea_eq_of {s : ST2.State} {L L' : Loop} {b c : Bool} (h : S08.sideArea (s, L, b) = S08.sideArea (s, L', c)) :
    (s.2 : Measure ST3.Sphere) (S08.sideDomain L b) = (s.2 : Measure ST3.Sphere) (S08.sideDomain L' c) :=
  (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h

/-- No bad pair among the loops of the critical sphere. -/
theorem no_bad (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : ∀ᵐ y ∂S09.sphereSamplingLaw,
    ∀ i j : Occurrence y.1.2, ¬ BadPair y.1.1 (occurrenceLoop i, occurrenceLoop j) := by
  let κ : Kernel (ST2.State × LoopCollection) Loop := P170.countingKernel.comap Prod.snd measurable_snd
  let κ2 : Kernel ((ST2.State × LoopCollection) × Loop) Loop := κ.comap Prod.fst measurable_fst
  let B : Set ((ST2.State × LoopCollection) × Loop) := {p | κ2 p {L' | BadPair p.1.1 (p.2, L')} = 0}ᶜ
  have mB : MeasurableSet B := by
    have m : MeasurableSet {q : ((ST2.State × LoopCollection) × Loop) × Loop | BadPair q.1.1.1 (q.1.2, q.2)} :=
      (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) measurableSet_bad
    exact ((Kernel.measurable_kernel_prodMk_left (κ := κ2) m) (measurableSet_singleton 0)).compl
  let N : Set (ST2.State × LoopCollection) := {a | κ a (Prod.mk a ⁻¹' B) = 0}
  have mN : MeasurableSet N := (Kernel.measurable_kernel_prodMk_left (κ := κ) mB) (measurableSet_singleton 0)
  have hiff : ∀ a, a ∈ N ↔ ∀ i j : Occurrence a.2, ¬ BadPair a.1 (occurrenceLoop i, occurrenceLoop j) := by
    intro a
    refine measure_eq_zero_iff_ae_notMem.trans ((P189.ae_counting (p := fun L => L ∉ Prod.mk a ⁻¹' B)).trans ?_)
    refine forall_congr' fun i => not_not.trans ?_
    exact measure_eq_zero_iff_ae_notMem.trans
      (P189.ae_counting (p := fun L' => L' ∉ {L' | BadPair a.1 (occurrenceLoop i, L')}))
  refine sample_of_base (p := fun a => ∀ i j : Occurrence a.2, ¬ BadPair a.1 (occurrenceLoop i, occurrenceLoop j)) ?_
  have hinf : ∀ᵐ Λ ∂(cle4Law : Measure LoopCollection), ∀ i : Occurrence Λ, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace := by
    have h1 := base_of_sample (p := fun a => ∀ i : Occurrence a.2, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace)
      ((good_sample hC h9).mono fun y hy i => (hy.2 i).2.1)
    obtain ⟨s, hs⟩ := (Measure.ae_ae_of_ae_prod h1).exists
    exact hs
  have hall : ∀ᵐ a ∂baseLaw, a ∈ N := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun a => a ∈ N) mN).2 ?_
    refine (Measure.ae_ae_comm (p := fun s Λ => (s, Λ) ∈ N) mN).2 ?_
    filter_upwards [hinf, hC.2.2.2.1] with Λ hi hs
    have := occurrence_countable Λ
    have h1 : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ∀ i j : Occurrence Λ,
        ¬ BadPair s (occurrenceLoop i, occurrenceLoop j) := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
      by_cases hij : i = j
      · subst hij
        filter_upwards [half_tie (hs.1 i) (hi i)] with s h1 h2
        rcases h2 with h2 | h2
        · exact h2.1 rfl
        · exact h1 (sideArea_eq_of h2)
      · have hl := fun b => loops_tie (hs.1 i) (hi i) (hs.1 j) (hi j) (hs.2 i j hij) b
        filter_upwards [half_tie (hs.1 i) (hi i), hl true, hl false] with s h1 h3 h4 h2
        rcases h2 with ⟨-, b, h2⟩ | h2
        · cases b
          · exact h4 (sideArea_eq_of h2)
          · exact h3 (sideArea_eq_of h2)
        · exact h1 (sideArea_eq_of h2)
    exact h1.mono fun s hs => (hiff (s, Λ)).2 hs
  exact hall.mono fun a ha => (hiff a).1 ha

/-- (D) Different loops of the critical sphere have different side areas. -/
theorem DistinctAreas_of (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : DistinctAreas := by
  filter_upwards [no_bad hC h9] with y hy i j b h
  by_contra hne
  exact hy i j (Or.inl ⟨hne, b, congrArg ENNReal.toReal h⟩)

/-- No loop of the critical sphere halves the area. -/
theorem half_area (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : ∀ᵐ y ∂S09.sphereSamplingLaw, ∀ i : Occurrence y.1.2,
    (y.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) false) ≠
      (y.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) true) := by
  filter_upwards [no_bad hC h9] with y hy i h
  exact hy i i (Or.inr (congrArg ENNReal.toReal h))

#print axioms DistinctAreas_of
end CriticalFK.P705
