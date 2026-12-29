import CriticalFK.P1911Colour
import CriticalFK.P1911Load
import CriticalFK.P1911Nice
import CriticalFK.P1911Half
import CriticalFK.P618Shift

/-! P1911: **two nested loops, and both colours**. A collection with a law which does not see dilations has almost surely not exactly one loop around 0 (its conformal
radius would have a law on ℝ which does not see shifts); the same at every rational point; so some loop lies inside another one, and two loops next to each other have two colours. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop loopInterior mapCollection)
open S08 S09 I01

theorem counting_tsum (Γ : LoopCollection) {T : Set Loop} (hT : MeasurableSet T) :
    loopCounting Γ T = ∑' k : Occurrence Γ, if occurrenceLoop k ∈ T then 1 else 0 := by
  rw [loopCounting, Measure.sum_apply _ hT]
  refine tsum_congr fun k => ?_
  rw [Measure.dirac_apply' _ hT, indicator_apply]; rfl

theorem counting_moved (f : ST3.Sphere ≃ₜ ST3.Sphere) (Γ : LoopCollection) {T : Set Loop} (hT : MeasurableSet T) :
    loopCounting (mapCollection f Γ) T = ∑' k : Occurrence Γ, if (occurrenceLoop k).map f ∈ T then 1 else 0 := by
  obtain ⟨e, he⟩ := ST3.mapCollection_spec f Γ
  rw [counting_tsum _ hT, ← e.tsum_eq]
  exact tsum_congr fun k => by rw [he]

theorem collection_measurable (f : ST3.Sphere ≃ₜ ST3.Sphere) : Measurable (mapCollection f) :=
  (ST3.mapCollection_continuous f).measurable

/-- Loops around 0. -/
def Zero : Set Loop := {L | surroundsZero L}
/-- Loops around 0 of a given size. -/
def Ring (n : ℤ) : Set Loop := {L | surroundsZero L ∧ (n : ℝ) ≤ logRadius L ∧ logRadius L < n + 1}

theorem zero_measurable : MeasurableSet Zero := P783.measurableSet_zero
theorem ring_measurable (n : ℤ) : MeasurableSet (Ring n) :=
  zero_measurable.inter ((measurableSet_le measurable_const P170.measurable_logRadius).inter (measurableSet_lt P170.measurable_logRadius measurable_const))

/-- One loop around 0, and it has the size n. -/
def Single (n : ℤ) : Set LoopCollection := {Γ | loopCounting Γ Zero = 1 ∧ loopCounting Γ (Ring n) = 1}

theorem single_measurable (n : ℤ) : MeasurableSet (Single n) :=
  (((Measure.measurable_coe zero_measurable).comp P13.counting_measurable) (measurableSet_singleton 1)).inter
    (((Measure.measurable_coe (ring_measurable n)).comp P13.counting_measurable) (measurableSet_singleton 1))

/-- A count of one has one loop. -/
theorem count_one {Γ : LoopCollection} {T : Set Loop} (hT : MeasurableSet T) (h : loopCounting Γ T = 1) : ∃ k : Occurrence Γ, occurrenceLoop k ∈ T := by
  by_contra hc
  push Not at hc
  rw [counting_tsum _ hT] at h
  simp [hc] at h

theorem count_ge {Γ : LoopCollection} {T : Set Loop} (hT : MeasurableSet T) {k : Occurrence Γ} (hk : occurrenceLoop k ∈ T) : 1 ≤ loopCounting Γ T := by
  rw [counting_tsum _ hT]
  exact (le_of_eq (by simp [hk])).trans (ENNReal.le_tsum k)

theorem count_unique {Γ : LoopCollection} {T : Set Loop} (hT : MeasurableSet T) {k : Occurrence Γ} (hk : occurrenceLoop k ∈ T)
    (h : ∀ l : Occurrence Γ, occurrenceLoop l ∈ T → l = k) : loopCounting Γ T = 1 := by
  rw [counting_tsum _ hT, tsum_eq_single k fun l hl => ite_eq_right fun hm => hl (h l hm)]
  simp [hk]

theorem rings_disjoint {m n : ℤ} (h : m ≠ n) : Disjoint (Single m) (Single n) := by
  refine disjoint_left.2 fun Γ h1 h2 => ?_
  obtain ⟨k, k1, k2, k3⟩ := count_one (ring_measurable m) h1.2
  obtain ⟨l, l1, l2, l3⟩ := count_one (ring_measurable n) h2.2
  have hkl : k = l := by
    by_contra hkl
    have h3 : ({k, l} : Finset (Occurrence Γ)).sum (fun k => if occurrenceLoop k ∈ Zero then (1 : ℝ≥0∞) else 0) ≤ 1 := by
      have := ENNReal.sum_le_tsum (f := fun k : Occurrence Γ => if occurrenceLoop k ∈ Zero then (1 : ℝ≥0∞) else 0) {k, l}
      rw [← counting_tsum Γ zero_measurable] at this
      exact this.trans h1.1.le
    rw [Finset.sum_pair hkl, ite_eq_left (show occurrenceLoop k ∈ Zero from k1), ite_eq_left (show occurrenceLoop l ∈ Zero from l1)] at h3
    norm_num at h3
  subst hkl
  refine h (le_antisymm ?_ ?_)
  · have : (m : ℝ) < n + 1 := k2.trans_lt l3
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  · have : (n : ℝ) < m + 1 := l2.trans_lt k3
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)

theorem affine_mobius (a b : ℂ) (ha : a ≠ 0) : ST2.IsMobius (P65.affineMap a b ha) := P65.affineMap_mobius a b ha

/-- The facts on the loops of almost every collection. -/
theorem loops_ae (h9 : S08.P5_9) (hC : S02.CLE4SphereLaw) : ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection),
    Γ.IsSimpleDisjoint ∧ ∀ i : Occurrence Γ, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace := by
  refine hC.2.2.2.1.and ?_
  have mP : MeasurableSet {L : Loop | (OnePoint.infty : ST3.Sphere) ∈ L.trace} := P191.trace_open_plane.isClosed_compl.measurableSet.congr (by ext; simp)
  have m : MeasurableSet {Γ : LoopCollection | loopCounting Γ {L : Loop | (OnePoint.infty : ST3.Sphere) ∈ L.trace} = 0} :=
    ((Measure.measurable_coe mP).comp P13.counting_measurable) (measurableSet_singleton 0)
  have e : ∀ Γ : LoopCollection, loopCounting Γ {L : Loop | (OnePoint.infty : ST3.Sphere) ∈ L.trace} = 0 ↔
      ∀ i : Occurrence Γ, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace := fun Γ => by
    rw [counting_tsum _ mP, ENNReal.tsum_eq_zero]
    exact forall_congr' fun i => by simp
  have h : ∀ᵐ T ∂P701.sphereLoops, loopCounting T.2 {L : Loop | (OnePoint.infty : ST3.Sphere) ∈ L.trace} = 0 :=
    (P705.base_of_sample (p := fun T => ∀ i : Occurrence T.2, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace)
      ((P192.loops_two_sided h9).mono fun y hy i => (P192.two_sided_facts (hy i)).1)).mono fun T hT => (e T.2).2 hT
  have h2 : ∀ᵐ Γ ∂(P701.sphereLoops.map Prod.snd), loopCounting Γ {L : Loop | (OnePoint.infty : ST3.Sphere) ∈ L.trace} = 0 :=
    (ae_map_iff measurable_snd.aemeasurable m).2 h
  have e2 : P701.sphereLoops.map Prod.snd = (ST3.cle4Law : Measure LoopCollection) := by
    unfold P701.sphereLoops
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [e2] at h2
  exact h2.mono fun Γ hΓ => (e Γ).1 hΓ

/-- **Not exactly one loop around 0.** -/
theorem not_one (h9 : S08.P5_9) (hC : S02.CLE4SphereLaw) : ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection), loopCounting Γ Zero ≠ 1 := by
  set μ : Measure LoopCollection := (ST3.cle4Law : Measure LoopCollection) with hμ
  have hl := loops_ae h9 hC
  have hinv : μ.map (mapCollection (P618.dil 1)) = μ := hC.2.2.1 _ (affine_mobius _ _ _)
  have mm : Measurable (mapCollection (P618.dil 1)) := collection_measurable _
  have step : ∀ n : ℤ, μ (Single (n + 1)) = μ (Single n) := fun n => by
    conv_lhs => rw [← hinv]
    rw [Measure.map_apply mm (single_measurable _)]
    refine measure_congr ?_
    filter_upwards [hl] with Γ ⟨h1, h2⟩
    refine propext ?_
    change (loopCounting (mapCollection (P618.dil 1) Γ) Zero = 1 ∧ loopCounting (mapCollection (P618.dil 1) Γ) (Ring (n + 1)) = 1) ↔
      (loopCounting Γ Zero = 1 ∧ loopCounting Γ (Ring n) = 1)
    rw [counting_moved _ _ zero_measurable, counting_moved _ _ (ring_measurable _), counting_tsum _ zero_measurable, counting_tsum _ (ring_measurable _)]
    have k1 : ∀ k : Occurrence Γ, ((occurrenceLoop k).map (P618.dil 1) ∈ Zero) ↔ occurrenceLoop k ∈ Zero := fun k => P618.around_map 1 _
    have k2 : ∀ k : Occurrence Γ, ((occurrenceLoop k).map (P618.dil 1) ∈ Ring (n + 1)) ↔ occurrenceLoop k ∈ Ring n := fun k => by
      refine (and_congr_left' (P618.around_map 1 _)).trans (and_congr_right fun h3 => ?_)
      rw [P618.Nice.logr ⟨h1.1 k, h2 k, h3⟩ 1]
      push_cast
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    simp only [k1, k2]
  have all : ∀ n : ℤ, μ (Single n) = μ (Single 0) := fun n => by
    induction n using Int.induction_on with
    | zero => rfl
    | succ i hi => rw [step, hi]
    | pred i hi => rw [← hi, ← step (-(i : ℤ) - 1)]; congr 2; ring
  have h0 : μ (Single 0) = 0 := by
    by_contra hc
    have h1 : ∑' n : ℤ, μ (Single n) ≤ 1 := by
      rw [← measure_iUnion (fun m n h => rings_disjoint h) single_measurable]
      exact prob_le_one
    simp only [all] at h1
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hc] at h1
    exact absurd h1 (by simp)
  have hU : μ (⋃ n : ℤ, Single n) = 0 := measure_iUnion_null fun n => (all n).trans h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hU] with Γ h1 h2
  refine h1 (mem_iUnion.2 ?_)
  obtain ⟨k, hk⟩ := count_one zero_measurable h2
  refine ⟨⌊logRadius (occurrenceLoop k)⌋, h2, le_antisymm ?_ (count_ge (ring_measurable _) ⟨hk, Int.floor_le _, Int.lt_floor_add_one _⟩)⟩
  rw [← h2]
  exact measure_mono fun L hL => hL.1

/-- Not exactly one loop around the point w. -/
theorem not_one_at (h9 : S08.P5_9) (hC : S02.CLE4SphereLaw) (w : ℂ) : ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection),
    ∀ k : Occurrence Γ, (OnePoint.some w : ST3.Sphere) ∈ loopInterior (occurrenceLoop k) →
      ∃ l : Occurrence Γ, l ≠ k ∧ (OnePoint.some w : ST3.Sphere) ∈ loopInterior (occurrenceLoop l) := by
  let f := P65.affineMap 1 (-w) one_ne_zero
  have hf0 : f (OnePoint.some w) = OnePoint.some (0 : ℂ) := (P65.affineMap_pt 1 (-w) one_ne_zero w).trans (by rw [one_mul, add_neg_cancel]; rfl)
  have hinv : (ST3.cle4Law : Measure LoopCollection).map (mapCollection f) = (ST3.cle4Law : Measure LoopCollection) := hC.2.2.1 _ (affine_mobius _ _ _)
  have h := not_one h9 hC
  rw [← hinv] at h
  filter_upwards [ae_of_ae_map (collection_measurable f).aemeasurable h] with Γ h1 k hk
  by_contra hc
  push Not at hc
  have e : ∀ l : Occurrence Γ, (occurrenceLoop l).map f ∈ Zero ↔ (OnePoint.some w : ST3.Sphere) ∈ loopInterior (occurrenceLoop l) := fun l => by
    change OnePoint.some (0 : ℂ) ∈ loopInterior ((occurrenceLoop l).map f) ↔ _
    rw [P170.inner_map (P65.affineMap_pole _ _ _), ← hf0]
    exact f.injective.mem_set_image
  refine h1 ?_
  rw [counting_moved _ _ zero_measurable]
  simp only [e]
  rw [tsum_eq_single k fun l hl => ite_eq_right fun hm => hc l hl hm]
  simp [hk]

/-- **Some loop lies inside another one.** -/
theorem nested_pair (h9 : S08.P5_9) (hC : S02.CLE4SphereLaw) : ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection),
    ∃ a b : Occurrence Γ, a ≠ b ∧ (occurrenceLoop b).trace ⊆ loopInterior (occurrenceLoop a) := by
  have hr : ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection), ∀ n : ℕ, ∀ k : Occurrence Γ, (OnePoint.some (TopologicalSpace.denseSeq ℂ n) : ST3.Sphere) ∈ loopInterior (occurrenceLoop k) →
      ∃ l : Occurrence Γ, l ≠ k ∧ (OnePoint.some (TopologicalSpace.denseSeq ℂ n) : ST3.Sphere) ∈ loopInterior (occurrenceLoop l) :=
    ae_all_iff.2 fun n => not_one_at h9 hC _
  filter_upwards [loops_ae h9 hC, P539.nonempty_loops hC, hr] with Γ ⟨h1, h2⟩ ⟨i⟩ h3
  have T := fun k : Occurrence Γ => P495.sideDomains_twoSides (h1.1 k) (h2 k)
  obtain ⟨n, hn⟩ : ∃ n, (OnePoint.some (TopologicalSpace.denseSeq ℂ n) : ST3.Sphere) ∈ loopInterior (occurrenceLoop i) := by
    have hO : IsOpen {w : ℂ | (OnePoint.some w : ST3.Sphere) ∈ loopInterior (occurrenceLoop i)} := (T i).openA.preimage OnePoint.continuous_coe
    have hne : {w : ℂ | (OnePoint.some w : ST3.Sphere) ∈ loopInterior (occurrenceLoop i)}.Nonempty := by
      obtain ⟨q, hq⟩ := (T i).connA.nonempty
      induction q using OnePoint.rec with
      | infty => exact (hq (Or.inr (mem_connectedComponentIn (h2 i)))).elim
      | coe w => exact ⟨w, hq⟩
    exact (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open hO hne
  obtain ⟨j, hji, hj⟩ := h3 n i hn
  have key : ∀ a b : Occurrence Γ, a ≠ b → loopInterior (occurrenceLoop b) ⊆ loopInterior (occurrenceLoop a) →
      (occurrenceLoop b).trace ⊆ loopInterior (occurrenceLoop a) := fun a b hab hs => by
    obtain ⟨q, hq⟩ := P170.trace_nonempty (occurrenceLoop b)
    refine P170.subset_inner (P170.trace_connected _) (h1.2 b a hab.symm) ?_
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    have hd := h1.2 b a hab.symm
    have hq2 : q ∈ sideDomain (occurrenceLoop a) true := by
      have : q ∈ sideDomain (occurrenceLoop a) false ∪ sideDomain (occurrenceLoop a) true := by rw [(T a).union]; exact disjoint_left.1 hd hq
      refine this.resolve_left fun h4 => ?_
      have : q ∈ (occurrenceLoop b).trace ∩ loopInterior (occurrenceLoop a) := ⟨hq, h4⟩
      rw [hc] at this; exact this
    obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 ((T b).clA hq) _ (T a).openB hq2
    exact disjoint_left.1 (T a).disj (hs hu2) hu1
  rcases P170.nested_or_disjoint (h1.2 i j hji.symm) with h4 | h4 | h4
  · exact ⟨j, i, hji, key j i hji h4⟩
  · exact ⟨i, j, hji.symm, key i j hji.symm h4⟩
  · exact (disjoint_left.1 h4 hn hj).elim

/-- **Two loops with different colours.** -/
theorem two_colours {Γ : LoopCollection} (hD : Γ.IsSimpleDisjoint) (h2 : ∀ i : Occurrence Γ, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace)
    {a b : Occurrence Γ} (hab : a ≠ b) (h : (occurrenceLoop b).trace ⊆ loopInterior (occurrenceLoop a)) :
    ∃ i j : Occurrence Γ, ¬ Same Γ (occurrenceLoop i) (occurrenceLoop j) := by
  -- `Around m k` : k lies inside m
  let Around (m k : Occurrence Γ) : Prop := ¬ Out (occurrenceLoop m) (occurrenceLoop k)
  have ar : ∀ m k, Around m k ↔ (occurrenceLoop k).trace ⊆ loopInterior (occurrenceLoop m) := fun m k => not_not
  have pt : ∀ {m k : Occurrence Γ}, m ≠ k → ∀ {P}, P ∈ (occurrenceLoop k).trace → (P ∈ loopInterior (occurrenceLoop m) ↔ Around m k) := fun {m k} hmk {P} hP =>
    out_false (hD.2 k m hmk.symm) hP
  have T := fun k : Occurrence Γ => P495.sideDomains_twoSides (hD.1 k) (h2 k)
  have inn : ∀ {m k : Occurrence Γ}, m ≠ k → Around m k → loopInterior (occurrenceLoop k) ⊆ loopInterior (occurrenceLoop m) := fun {m k} hmk hA => by
    have hA := (ar m k).1 hA
    -- the outer side of m with its trace is connected and contains ∞
    have ho : sideDomain (occurrenceLoop m) true ⊆ sideDomain (occurrenceLoop k) true := by
      refine (T m).connB.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn (h2 m)) fun q hq hq' => ?_
      exact disjoint_left.1 (T m).disj (hA hq') hq
    intro q hq hc
    rcases hc with hc | hc
    · -- a point of the trace of m inside k: then points of the outer side of m inside k
      obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 ((T m).clB hc) _ (T k).openA hq
      exact disjoint_left.1 (T k).disj hu1 (ho hu2)
    · exact disjoint_left.1 (T k).disj hq (ho hc)
  have trans : ∀ {l m k : Occurrence Γ}, l ≠ m → Around l m → Around m k → Around l k := fun {l m k} h1 h3 h4 =>
    (ar _ _).2 (((ar _ _).1 h4).trans (inn h1 h3))
  have asym : ∀ {m k : Occurrence Γ}, m ≠ k → Around m k → ¬ Around k m := fun {m k} h1 h3 h4 => by
    obtain ⟨P, hP⟩ := P170.trace_nonempty (occurrenceLoop k)
    have h5 : (occurrenceLoop k).trace ⊆ loopInterior (occurrenceLoop k) := (ar k k).1 (trans h1.symm h4 h3)
    exact h5 hP (Or.inl hP)
  have ms : ∀ i j k : Occurrence Γ, k ∈ sep i j ↔ k ≠ i ∧ k ≠ j ∧ ¬ (Around k i ↔ Around k j) := fun i j k => by
    change (occurrenceLoop k ≠ occurrenceLoop i ∧ occurrenceLoop k ≠ occurrenceLoop j ∧ _) ↔ _
    rw [ne_eq, ne_eq, loop_inj hD, loop_inj hD]
    exact and_congr_right fun _ => and_congr_right fun _ => not_congr not_iff_not.symm
  -- in a nested pair the loops between lie around b and inside a
  have sp : ∀ a b k : Occurrence Γ, a ≠ b → Around a b → (k ∈ sep a b ↔ k ≠ a ∧ k ≠ b ∧ Around k b ∧ ¬ Around k a) := fun a b k h1 h3 => by
    rw [ms]
    refine and_congr_right fun k1 => and_congr_right fun k2 => ?_
    have := fun h4 : Around k a => trans k1 h4 h3
    tauto
  have main : ∀ N : ℕ, ∀ a : Occurrence Γ, a ≠ b → Around a b → (sep a b).ncard = N → ∃ i j : Occurrence Γ, ¬ Same Γ (occurrenceLoop i) (occurrenceLoop j) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a hab h hN
      by_cases he : (sep a b) = ∅
      · refine ⟨a, b, fun hs => ?_⟩
        rw [same_parity hD, he, ncard_empty] at hs
        have h5 := hs.1 Even.zero
        have h6 : ¬ Out (occurrenceLoop a) (occurrenceLoop b) := h
        have h7 : Out (occurrenceLoop b) (occurrenceLoop a) := not_not.1 (asym hab h)
        exact h6 (h5.2 h7)
      · obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.2 he
        obtain ⟨k1, k2, k3, k4⟩ := (sp a b k hab h).1 hk
        have hak : Around a k := by
          obtain ⟨P, hP⟩ := P170.trace_nonempty (occurrenceLoop b)
          have p1 := (ar a b).1 h hP
          have p2 := (ar k b).1 k3 hP
          obtain ⟨Q, hQ⟩ := P170.trace_nonempty (occurrenceLoop k)
          obtain ⟨R, hR⟩ := P170.trace_nonempty (occurrenceLoop a)
          rcases P170.nested_or_disjoint (hD.2 a k k1.symm) with h4 | h4 | h4
          · exfalso
            obtain ⟨u, hu1, hu2⟩ : ∃ u, u ∈ loopInterior (occurrenceLoop a) ∧ u ∈ sideDomain (occurrenceLoop k) true := by
              have hRk : R ∈ sideDomain (occurrenceLoop k) true := by
                have : R ∈ sideDomain (occurrenceLoop k) false ∪ sideDomain (occurrenceLoop k) true := by
                  rw [(T k).union]; exact disjoint_left.1 (hD.2 a k k1.symm) hR
                exact this.resolve_left fun h6 => k4 ((pt k1 hR).1 h6)
              obtain ⟨u, u1, u2⟩ := mem_closure_iff.1 ((T a).clA hR) _ (T k).openB hRk
              exact ⟨u, u2, u1⟩
            exact disjoint_left.1 (T k).disj (h4 hu1) hu2
          · refine by_contra fun h5 : ¬ Around a k => ?_
            have hQa : Q ∈ sideDomain (occurrenceLoop a) true := by
              have : Q ∈ sideDomain (occurrenceLoop a) false ∪ sideDomain (occurrenceLoop a) true := by
                rw [(T a).union]; exact disjoint_left.1 (hD.2 k a k1) hQ
              exact this.resolve_left fun h6 => h5 ((pt k1.symm hQ).1 h6)
            obtain ⟨u, u1, u2⟩ := mem_closure_iff.1 ((T k).clA hQ) _ (T a).openB hQa
            exact disjoint_left.1 (T a).disj (h4 u2) u1
          · exact (disjoint_left.1 h4 p1 p2).elim
        refine ih _ ?_ k k2 k3 rfl
        rw [← hN]
        refine ncard_lt_ncard ⟨fun m hm => ?_, fun hs => ?_⟩ (sep_finite hD a b)
        · obtain ⟨m1, m2, m3, m4⟩ := (sp k b m k2 k3).1 hm
          refine (sp a b m hab h).2 ⟨?_, m2, m3, fun h5 => ?_⟩
          · rintro rfl; exact m4 hak
          · by_cases hma : m = a
            · subst hma; exact m4 hak
            · exact m4 (trans hma h5 hak)
        · exact ((sp k b k k2 k3).1 (hs hk)).1 rfl
  exact main _ a hab ((ar a b).2 h) rfl

/-- **Both colours occur.** -/
theorem both_colours (h9 : S08.P5_9) (hC : S02.CLE4SphereLaw) {ℓ : ST2.State × Loop → ℝ} (hℓ : P1758.IsLength ℓ)
    (hp : ∀ᵐ T ∂P701.sphereLoops, ∀ i : Occurrence T.2, 0 < ℓ (T.1, occurrenceLoop i)) : BothColours ℓ := by
  have h1 : ∀ᵐ T ∂P701.sphereLoops, ∀ b, mass ℓ T b ≠ 0 := by
    filter_upwards [hp, Measure.quasiMeasurePreserving_snd.ae (loops_ae h9 hC), Measure.quasiMeasurePreserving_snd.ae (nested_pair h9 hC)]
      with T a1 ⟨a2, a3⟩ ⟨a, b, a4, a5⟩
    have pT : IsProbabilityMeasure (T.1.2 : Measure ST3.Sphere) := T.1.2.2
    have hw : ∀ k : Occurrence T.2, weight ℓ T.1 (occurrenceLoop k) ≠ 0 := fun k => by
      refine (ENNReal.div_pos (ENNReal.ofReal_pos.2 ?_).ne' (measure_ne_top _ _)).ne'
      have := a1 k
      simp only [P1758.Shape.weight, P1816.shape]
      positivity
    have hm : ∀ k : Occurrence T.2, mass ℓ T (colour T.2 (occurrenceLoop k)) ≠ 0 := fun k h0 => by
      have := mass_ge hℓ.borel T (colour T.2 (occurrenceLoop k)) {k}
      rw [h0, Finset.filter_singleton, ite_eq_left rfl, Finset.sum_singleton] at this
      exact hw k (le_antisymm this bot_le)
    obtain ⟨i, j, hij⟩ := two_colours a2 a3 a4 a5
    rw [← colour_iff a2] at hij
    intro b
    have : b = colour T.2 (occurrenceLoop i) ∨ b = colour T.2 (occurrenceLoop j) := by
      revert hij; cases b <;> cases colour T.2 (occurrenceLoop i) <;> cases colour T.2 (occurrenceLoop j) <;> simp
    rcases this with h | h <;> rw [h] <;> exact hm _
  exact P705.sample_of_base (p := fun T => ∀ b, mass ℓ T b ≠ 0) h1

end CriticalFK.P1911
#print axioms CriticalFK.P1911.both_colours
