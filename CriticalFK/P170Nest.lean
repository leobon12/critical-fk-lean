import CriticalFK.P170Maps
import CriticalFK.P170Loops
import CriticalFK.P170Chain

/-! P170: the interiors of disjoint loops are nested or disjoint; the domain of the next stage depends on the
collection in a measurable way. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P170
open S08 ST3

theorem inner_eq (η : Loop) : loopInterior η = (η.trace ∪ outer η)ᶜ := rfl

theorem sphere_connected : IsPreconnected (univ : Set ST3.Sphere) := by
  have h : IsPreconnected (range (OnePoint.some : ℂ → ST3.Sphere)) := isPreconnected_range OnePoint.continuous_coe
  have := h.closure
  rwa [(OnePoint.denseRange_coe (X := ℂ)).closure_range] at this

theorem trace_connected (η : Loop) : IsPreconnected η.trace :=
  isPreconnected_range (Quot.out η : ParametrizedLoop).continuous

/-- A connected set which misses the trace and meets the interior lies in the interior. -/
theorem subset_inner {η : Loop} {A : Set ST3.Sphere} (hA : IsPreconnected A) (hd : Disjoint A η.trace)
    (hm : (A ∩ loopInterior η).Nonempty) : A ⊆ loopInterior η := by
  have h1 : IsOpen (outer η) := (trace_isClosed η).isOpen_compl.connectedComponentIn
  have hcov : A ⊆ loopInterior η ∪ outer η := fun x hx => by
    by_cases ho : x ∈ outer η
    · exact Or.inr ho
    · exact Or.inl fun h => h.elim (fun h2 => disjoint_left.1 hd hx h2) ho
  exact hA.subset_left_of_subset_union (isOpen_inner η) h1 (disjoint_inner_outer η) hcov hm

/-- The interiors of two loops with disjoint traces are nested or disjoint. -/
theorem nested_or_disjoint {η ζ : Loop} (hd : Disjoint η.trace ζ.trace) :
    loopInterior η ⊆ loopInterior ζ ∨ loopInterior ζ ⊆ loopInterior η ∨ Disjoint (loopInterior η) (loopInterior ζ) := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2, h3⟩ := hn
  -- a trace inside gives nesting
  have key (η ζ : Loop) (h : (η.trace ∩ loopInterior ζ).Nonempty) (hd : Disjoint η.trace ζ.trace) :
      loopInterior η ⊆ loopInterior ζ := by
    have hs : η.trace ⊆ loopInterior ζ := subset_inner (trace_connected η) hd h
    -- the outer side of `ζ` with its trace is connected and misses the trace of `η`
    have hc : IsPreconnected (outer ζ) := isPreconnected_connectedComponentIn
    have hsub : outer ζ ⊆ outer η := by
      by_cases hi : (OnePoint.infty : ST3.Sphere) ∈ ζ.traceᶜ
      · refine hc.subset_connectedComponentIn (mem_connectedComponentIn hi) fun x hx hxt => ?_
        exact disjoint_left.1 (disjoint_inner_outer ζ) (hs hxt) hx
      · rw [outer, connectedComponentIn_eq_empty hi]; exact empty_subset _
    intro x hx hxz
    rcases hxz with hxz | hxz
    · -- a point of the trace of `ζ` inside `η`: the whole trace is inside
      have h4 : ζ.trace ⊆ loopInterior η := subset_inner (trace_connected ζ) hd.symm ⟨x, hxz, hx⟩
      -- then the union of the two interiors is open and closed
      have ho : IsClosed (loopInterior η ∪ loopInterior ζ) := by
        refine isClosed_of_closure_subset ?_
        rw [closure_union]
        have cl (θ : Loop) : closure (loopInterior θ) ⊆ loopInterior θ ∪ θ.trace := by
          have h5 : IsOpen (outer θ) := (trace_isClosed θ).isOpen_compl.connectedComponentIn
          have h6 : closure (loopInterior θ) ⊆ (outer θ)ᶜ :=
            closure_minimal (fun y hy hyo => disjoint_left.1 (disjoint_inner_outer θ) hy hyo) h5.isClosed_compl
          intro y hy
          by_cases hyt : y ∈ θ.trace
          · exact Or.inr hyt
          · exact Or.inl fun h => h.elim hyt (h6 hy)
        refine union_subset ((cl η).trans (union_subset subset_union_left (hs.trans subset_union_right)))
          ((cl ζ).trans (union_subset subset_union_right (h4.trans subset_union_left)))
      have hopen := (isOpen_inner η).union (isOpen_inner ζ)
      have huniv : loopInterior η ∪ loopInterior ζ = univ := by
        have := sphere_connected.subset_of_closure_inter_subset hopen ⟨x, mem_univ x, Or.inl hx⟩
          (by rw [ho.closure_eq]; exact inter_subset_left)
        exact univ_subset_iff.1 this
      have hinf : (OnePoint.infty : ST3.Sphere) ∈ loopInterior η ∪ loopInterior ζ := huniv ▸ mem_univ _
      exact hinf.elim (inner_ne_infty η) (inner_ne_infty ζ)
    · exact disjoint_left.1 (disjoint_inner_outer η) hx (hsub hxz)
  -- no trace inside: the intersection is open and closed
  have t1 : Disjoint η.trace (loopInterior ζ) := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h => h1 (key η ζ h hd))
  have t2 : Disjoint ζ.trace (loopInterior η) := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h => h2 (key ζ η h hd.symm))
  obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.1 h3
  have cl (θ : Loop) : closure (loopInterior θ) ⊆ loopInterior θ ∪ θ.trace := by
    have h5 : IsOpen (outer θ) := (trace_isClosed θ).isOpen_compl.connectedComponentIn
    have h6 : closure (loopInterior θ) ⊆ (outer θ)ᶜ :=
      closure_minimal (fun y hy hyo => disjoint_left.1 (disjoint_inner_outer θ) hy hyo) h5.isClosed_compl
    intro y hy
    by_cases hyt : y ∈ θ.trace
    · exact Or.inr hyt
    · exact Or.inl fun h => h.elim hyt (h6 hy)
  have hclosed : closure (loopInterior η ∩ loopInterior ζ) ⊆ loopInterior η ∩ loopInterior ζ := by
    intro y hy
    have y1 := cl η (closure_mono inter_subset_left hy)
    have y2 := cl ζ (closure_mono inter_subset_right hy)
    rcases y1 with y1 | y1 <;> rcases y2 with y2 | y2
    · exact ⟨y1, y2⟩
    · exact absurd y1 (disjoint_left.1 t2 y2)
    · exact absurd y2 (disjoint_left.1 t1 y1)
    · exact absurd y2 (disjoint_left.1 hd y1)
  have := sphere_connected.subset_of_closure_inter_subset ((isOpen_inner η).inter (isOpen_inner ζ)) ⟨x, mem_univ x, hx1, hx2⟩
    (inter_subset_left.trans hclosed)
  exact inner_ne_infty η (this (mem_univ OnePoint.infty)).1

/-- The union of the interiors of the loops of a collection. -/
def dom (Γ : LoopCollection) : Set ST3.Sphere := {z | ∃ i : Occurrence Γ, z ∈ loopInterior (occurrenceLoop i)}

theorem isOpen_dom (Γ : LoopCollection) : IsOpen (dom Γ) := by
  have : dom Γ = ⋃ i : Occurrence Γ, loopInterior (occurrenceLoop i) := by ext z; simp [dom]
  rw [this]; exact isOpen_iUnion fun i => isOpen_inner _

/-- A connected compact set inside the union of the interiors is inside one of them. -/
theorem subset_one {Γ : LoopCollection} (hΓ : Γ.IsSimpleDisjoint) {K : Set ST3.Sphere} (hK : IsCompact K)
    (hKc : IsPreconnected K) (hne : K.Nonempty) (hs : K ⊆ dom Γ) :
    ∃ i : Occurrence Γ, K ⊆ loopInterior (occurrenceLoop i) := by
  obtain ⟨x, hx⟩ := hne
  let I : Occurrence Γ → Set ST3.Sphere := fun i => loopInterior (occurrenceLoop i)
  let S : Set (Occurrence Γ) := {i | x ∈ I i}
  have hnest (i j : Occurrence Γ) : I i ⊆ I j ∨ I j ⊆ I i ∨ Disjoint (I i) (I j) := by
    rcases eq_or_ne i j with rfl | hij
    · exact Or.inl subset_rfl
    · exact nested_or_disjoint (hΓ.2 i j hij)
  let W : Set ST3.Sphere := ⋃ i : S, I i
  let W' : Set ST3.Sphere := ⋃ j : {j : Occurrence Γ // Disjoint (I j) W}, I j
  have hW : IsOpen W := isOpen_iUnion fun i => isOpen_inner _
  have hW' : IsOpen W' := isOpen_iUnion fun i => isOpen_inner _
  obtain ⟨i₀, hi₀⟩ := hs hx
  have hcov : K ⊆ W ∪ W' := fun y hy => by
    obtain ⟨j, hj⟩ := hs hy
    by_cases hd : Disjoint (I j) W
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hd⟩, hj⟩)
    · obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.1 hd
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz2
      rcases hnest j i with h | h | h
      · exact Or.inl (mem_iUnion.2 ⟨i, h hj⟩)
      · exact Or.inl (mem_iUnion.2 ⟨⟨j, h i.2⟩, hj⟩)
      · exact absurd hi (disjoint_left.1 h hz1)
  have hdis : Disjoint W W' := by
    refine disjoint_iUnion_right.2 fun j => j.2.symm
  have hKW : K ⊆ W := hKc.subset_left_of_subset_union hW hW' hdis hcov ⟨x, hx, mem_iUnion.2 ⟨⟨i₀, hi₀⟩, hi₀⟩⟩
  have : Nonempty S := ⟨⟨i₀, hi₀⟩⟩
  obtain ⟨i, hi⟩ := hK.elim_directed_cover (fun i : S => I i) (fun i => isOpen_inner _) hKW (fun i j => by
    rcases hnest i j with h | h | h
    · exact ⟨j, h, subset_rfl⟩
    · exact ⟨i, subset_rfl, h⟩
    · exact absurd j.2 (disjoint_left.1 h i.2))
  exact ⟨i, hi⟩

/-- Pairs of loops, the second inside the first. -/
def insidePairs : Set (Loop × Loop) := {p | p.2.trace ⊆ loopInterior p.1}

theorem measurableSet_inside {K : Set ST3.Sphere} (hK : IsCompact K) : MeasurableSet {η : Loop | K ⊆ loopInterior η} := by
  have e : {η : Loop | K ⊆ loopInterior η} = {η | Disjoint η.trace K} ∩ {η | ∃ x ∈ K, x ∈ outer η}ᶜ := by
    ext η
    constructor
    · intro h
      exact ⟨disjoint_right.2 fun x hx hxt => h hx (Or.inl hxt), fun ⟨x, hx, hxo⟩ => h hx (Or.inr hxo)⟩
    · rintro ⟨h1, h2⟩ x hx hxo
      rcases hxo with h | h
      · exact disjoint_left.1 h1 h hx
      · exact h2 ⟨x, hx, h⟩
  have ho : IsOpen {η : Loop | ∃ x ∈ K, x ∈ outer η} := by
    have : {η : Loop | ∃ x ∈ K, x ∈ outer η} = ⋃ x ∈ K, {η | x ∈ outer η} := by ext η; simp
    rw [this]
    exact isOpen_biUnion fun x _ => isOpen_outer.preimage (by fun_prop : Continuous fun η : Loop => (η, x))
  rw [e]
  exact (isOpen_miss hK).measurableSet.inter ho.measurableSet.compl

theorem measurableSet_insidePairs : MeasurableSet insidePairs := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ST3.Sphere
  let B : ℕ × ℕ → Set ST3.Sphere := fun k => ball (d k.1) (1 / ((k.2 : ℝ) + 1))
  let C : ℕ × ℕ → Set ST3.Sphere := fun k => closedBall (d k.1) (1 / ((k.2 : ℝ) + 1))
  have e : insidePairs = ⋃ F : Finset (ℕ × ℕ), {η : Loop | (⋃ k ∈ F, C k) ⊆ loopInterior η} ×ˢ {a : Loop | a.trace ⊆ ⋃ k ∈ F, B k} := by
    ext ⟨η, a⟩
    simp only [insidePairs, mem_ofPred_eq, mem_iUnion, mem_prod]
    constructor
    · intro h
      have hx : ∀ x ∈ a.trace, ∃ k : ℕ × ℕ, x ∈ B k ∧ C k ⊆ loopInterior η := fun x hx => by
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_inner η) x (h hx)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
        have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨m, hm⟩ := Metric.denseRange_iff.1 hd x _ hp
        refine ⟨(m, n), hm, fun y hy => hb ?_⟩
        have h1 : dist y (d m) ≤ 1 / ((n : ℝ) + 1) := hy
        have h2 := dist_triangle y (d m) x
        rw [dist_comm (d m) x] at h2
        rw [mem_ball]; linarith
      choose! k hk1 hk2 using hx
      obtain ⟨t, ht1, ht2⟩ := (trace_isCompact a).elim_nhds_subcover (fun x => B (k x))
        fun x hx => isOpen_ball.mem_nhds (hk1 x hx)
      refine ⟨t.image k, ?_, fun y hy => ?_⟩
      · intro y hy
        simp only [mem_iUnion, Finset.mem_image] at hy
        obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := hy
        exact hk2 x (ht1 x hx) hy
      · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht2 hy)
        exact mem_iUnion₂.2 ⟨k x, Finset.mem_image_of_mem k hx, hy⟩
    · rintro ⟨F, h1, h2⟩
      exact h2.trans ((iUnion₂_mono fun k _ => ball_subset_closedBall).trans h1)
  rw [e]
  refine MeasurableSet.iUnion fun F => MeasurableSet.prod ?_ ?_
  · exact measurableSet_inside (F.isCompact_biUnion fun k _ => (isClosed_closedBall).isCompact)
  · have ho : IsOpen (⋃ k ∈ F, B k) := isOpen_biUnion fun k _ => isOpen_ball
    have e2 : {a : Loop | a.trace ⊆ ⋃ k ∈ F, B k} = {a : Loop | Disjoint a.trace (⋃ k ∈ F, B k)ᶜ} := by
      ext a; exact disjoint_compl_right_iff_subset.symm
    rw [e2]; exact (isOpen_miss ho.isClosed_compl.isCompact).measurableSet

/-- The loops which lie in the interior of a loop of the collection. -/
def domPairs : Set (LoopCollection × Loop) :=
  {p | 0 < ∫⁻ η, insidePairs.indicator 1 (η, p.2) ∂countingKernel p.1}

theorem measurableSet_domPairs : MeasurableSet domPairs := by
  have h : Measurable fun q : (LoopCollection × Loop) × Loop => insidePairs.indicator (1 : Loop × Loop → ℝ≥0∞) (q.2, q.1.2) :=
    (measurable_one.indicator measurableSet_insidePairs).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h2 := Measurable.lintegral_kernel_prod_right' (κ := countingKernel.comap (Prod.fst : LoopCollection × Loop → _) measurable_fst) h
  exact measurableSet_lt measurable_const h2

theorem mem_domPairs {Γ : LoopCollection} (hΓ : Γ.IsSimpleDisjoint) (a : Loop) :
    (Γ, a) ∈ domPairs ↔ a.trace ⊆ dom Γ := by
  have m1 : Measurable fun η => insidePairs.indicator (1 : Loop × Loop → ℝ≥0∞) (η, a) :=
    (measurable_one.indicator measurableSet_insidePairs).comp (measurable_id.prodMk measurable_const)
  have e : ∫⁻ η, insidePairs.indicator (1 : Loop × Loop → ℝ≥0∞) (η, a) ∂countingKernel Γ =
      ∑' i : Occurrence Γ, insidePairs.indicator (1 : Loop × Loop → ℝ≥0∞) (occurrenceLoop i, a) := count_sum m1
  change (0 : ℝ≥0∞) < ∫⁻ η, insidePairs.indicator (1 : Loop × Loop → ℝ≥0∞) (η, a) ∂countingKernel Γ ↔ _
  rw [e, pos_iff_ne_zero, ne_eq, ENNReal.tsum_eq_zero, not_forall]
  constructor
  · rintro ⟨i, hi⟩ z hz
    have : (occurrenceLoop i, a) ∈ insidePairs := by
      by_contra hn; exact hi (indicator_of_notMem hn _)
    exact ⟨i, this hz⟩
  · intro h
    obtain ⟨i, hi⟩ := subset_one hΓ (trace_isCompact a) (trace_connected a) (trace_nonempty a) h
    refine ⟨i, ?_⟩
    rw [indicator_of_mem (show (occurrenceLoop i, a) ∈ insidePairs from hi)]
    simp

end CriticalFK.P170
