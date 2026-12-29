import CriticalFK.P191Sides
import Mathlib.Topology.MetricSpace.Thickening

/-! **Closeness side by side gives closeness.** -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P191
open S09

theorem single_matching {I J : Type*} {P : I → J → Prop} {a : I} {b : J} (h : P a b) :
    ∃ e : ({a} : Set I) ≃ ({b} : Set J), ∀ i, P i.val (e i).val := by
  refine ⟨Equiv.ofUnique _ _, fun i => ?_⟩
  have h1 := mem_singleton_iff.1 i.2
  have h2 := mem_singleton_iff.1 (Equiv.ofUnique ({a} : Set I) ({b} : Set J) i).2
  rw [h1, h2]; exact h

theorem near_of_sides {y : SphereMarked} (hy : RegularLoop y) (hdis : y.1.1.2.IsSimpleDisjoint)
    (hj : ∃ j : ST3.Occurrence y.1.1.2, ST3.occurrenceLoop j = y.2.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : FiniteMarked, SidesNear δ x y → Near ε x y := by
  obtain ⟨hs, hi, hT0⟩ := hy
  obtain ⟨J, hJ⟩ := hj
  have hc : 0 < ε / 8 := by linarith
  obtain ⟨δ₀, hδ₀, hglue⟩ := exists_glue hs hi hc
  refine ⟨min δ₀ (ε / 8), lt_min hδ₀ hc, fun x hx => ?_⟩
  obtain ⟨H, H', η, η', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hx
  replace a7 := a7.mono (min_le_right δ₀ (ε / 8))
  replace a8 := a8.mono (min_le_right δ₀ (ε / 8))
  obtain ⟨K, kO, kI, kM, kH⟩ := hglue (Source x.1) H H' a4 a5
    fun u hu => (a6 u hu).trans_le (min_le_left _ _)
  have hTI {z : ST3.Sphere} (hz : z ∈ y.2.1.trace) : z ∉ ST3.loopInterior y.2.1 := fun h => h (Or.inl hz)
  -- which side a point lies on, for the three placements
  have kS (u) (hu : K u ∈ ST3.loopInterior y.2.1 ∪ y.2.1.trace) :
      H u ∈ ST3.loopInterior y.2.1 ∪ y.2.1.trace := by
    rcases hu with hu | hu
    · exact Or.inl ((kM u).1 hu)
    · have h := mt (kM u).2 (hTI hu)
      exact Or.inr (kO u h ▸ hu)
  have hS' (u) : H u ∈ ST3.loopInterior y.2.1 ∪ y.2.1.trace ↔
      H' u ∈ ST3.loopInterior y.2.1 ∪ y.2.1.trace := or_congr (a5 u) (a4 u)
  -- the tours of the glued placement
  let θ : SourceLoop x.1 → ST3.ParametrizedLoop := fun i =>
    ⟨fun t => K (H.symm (η i t)), K.continuous.comp (H.symm.continuous.comp (η i).continuous)⟩
  have hηr (i) : range (η i) = H '' sourceTrace x.1 i := (a1.2 i).2
  have hsymm (i) : range (fun t => H.symm (η i t)) = sourceTrace x.1 i := by
    rw [show (fun t => H.symm (η i t)) = H.symm ∘ η i from rfl, range_comp, hηr, ← image_comp]
    simp
  have hθi (i) : Function.Injective (θ i) := K.injective.comp (H.symm.injective.comp (a1.2 i).1)
  have hθr (i) : range (θ i) = K '' sourceTrace x.1 i := by
    rw [← hsymm i, ← range_comp]; rfl
  have hθout (i) (h : H '' sourceTrace x.1 i ⊆ (ST3.loopInterior y.2.1)ᶜ) : θ i = η i := by
    ext t
    have h1 : η i t ∉ ST3.loopInterior y.2.1 := h (hηr i ▸ mem_range_self t)
    change K (H.symm (η i t)) = η i t
    rw [kO _ (by rwa [H.apply_symm_apply]), H.apply_symm_apply]
  have hθin (i) (h : H '' sourceTrace x.1 i ⊆ ST3.loopInterior y.2.1 ∪ y.2.1.trace) :
      ST3.dLoop (ST3.loopOf (θ i)) (ST3.loopOf (η' i)) ≤ ε / 8 := by
    let ζ : ST3.ParametrizedLoop :=
      ⟨fun t => H' (H.symm (η i t)), H'.continuous.comp (H.symm.continuous.comp (η i).continuous)⟩
    have hζ : ST3.loopOf (η' i) = ST3.loopOf ζ := by
      refine P192.loopOf_eq_of_range (a2.2 i).1 (H'.injective.comp (H.symm.injective.comp (a1.2 i).1)) ?_
      rw [(a2.2 i).2]
      change H' '' sourceTrace x.1 i = range (H' ∘ fun t => H.symm (η i t))
      rw [range_comp, hsymm]
    rw [hζ, ST3.dLoop_loopOf]
    refine (P12.frechet_le_dist _ _).trans ((ContinuousMap.dist_le hc.le).2 fun t => ?_)
    refine (kI _ ?_).le
    rw [H.apply_symm_apply]
    exact h (hηr i ▸ mem_range_self t)
  -- the marked loop
  have hm : ST3.loopOf (θ x.2.1) = y.2.1 := by
    refine P192.simple_eq_of_trace ⟨_, rfl, hθi _⟩ hs ?_
    have h : H '' sourceTrace x.1 x.2.1 ⊆ (ST3.loopInterior y.2.1)ᶜ := by
      rw [a3]; exact fun z hz => hTI hz
    rw [ST3.trace_loopOf, hθout _ h, hηr, a3]
  -- an interface other than the marked one misses the loop
  have hne (i) : (H '' sourceTrace x.1 i).Nonempty := hηr i ▸ range_nonempty _
  have hmiss (i) (h : i ≠ x.2.1) : Disjoint (H '' sourceTrace x.1 i) y.2.1.trace := by
    rw [← a3, Set.disjoint_image_iff H.injective, Set.disjoint_left]
    exact fun u h1 h2 => h (interface_eq _ h1 h2)
  have hnot (i) (h : i ≠ x.2.1) (h1 : H '' sourceTrace x.1 i ⊆ (ST3.loopInterior y.2.1)ᶜ)
      (h2 : H '' sourceTrace x.1 i ⊆ ST3.loopInterior y.2.1 ∪ y.2.1.trace) : False := by
    obtain ⟨z, hz⟩ := hne i
    exact Set.disjoint_left.1 (hmiss i h) hz ((h2 hz).resolve_left (h1 hz))
  have hJne (j : ST3.Occurrence y.1.1.2) (h : j ≠ J) : ST3.occurrenceLoop j ≠ y.2.1 := fun e => by
    obtain ⟨z, hz⟩ := P170.trace_nonempty (ST3.occurrenceLoop j)
    exact Set.disjoint_left.1 (hdis.2 j J h) hz (by rw [hJ, ← e]; exact hz)
  have hJmiss (j : ST3.Occurrence y.1.1.2) (h : ST3.occurrenceLoop j ≠ y.2.1) :
      Disjoint (ST3.occurrenceLoop j).trace y.2.1.trace := by
    rw [← hJ]; exact hdis.2 j J fun e => h (e ▸ hJ)
  have himage (i) : H '' sourceTrace x.1 i ⊆ ST3.loopInterior y.2.1 ∪ y.2.1.trace ↔
      H' '' sourceTrace x.1 i ⊆ ST3.loopInterior y.2.1 ∪ y.2.1.trace := by
    rw [image_subset_iff, image_subset_iff]
    exact forall₂_congr fun u _ => hS' u
  obtain ⟨b1, b2, ⟨A, B, b3, b4, b5, b6, b7⟩, b8⟩ := a7
  obtain ⟨c1, c2, ⟨A', B', c3, c4, c5, c6, c7⟩, c8⟩ := a8
  refine ⟨K, θ, ⟨?_, fun i => ⟨hθi i, hθr i⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨f, hf, hh⟩ := a1.1
    exact ⟨f, hf, hh.trans kH⟩
  · -- flags
    intro t p q
    have hcon : PreconnectedSpace ST1.Triangle := by
      refine Subtype.preconnectedSpace (Convex.isPreconnected ?_)
      rintro a ⟨a1, a2, a3⟩ b ⟨b1, b2, b3⟩ s t hs ht hst
      refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      · positivity
      · positivity
      · nlinarith
    refine (crossing hs hi (f := fun p => K (ST1.flagInclusion _ t p)) (a := 3 * (ε / 8))
      (K.continuous.comp (P84.inclusion_continuous _ t)) (by linarith) (fun p q hp hq => ?_)
      (fun p q hp hq => ?_) p q).trans_le (by linarith)
    · have hp' := mt (kM _).2 hp
      have hq' := mt (kM _).2 hq
      rw [kO _ hp', kO _ hq']
      linarith [b1 t p q hp' hq']
    · have hp' := kS _ hp
      have hq' := kS _ hq
      have e1 := kI _ hp'
      have e2 := kI _ hq'
      have e3 := c1 t p q ((hS' _).1 hp') ((hS' _).1 hq')
      have e4 := dist_triangle4 (K (ST1.flagInclusion (ST1.representative x.1.2.1).1.val t p))
        (H' (ST1.flagInclusion _ t p)) (H' (ST1.flagInclusion _ t q)) (K (ST1.flagInclusion _ t q))
      rw [dist_comm (H' _) (K _)] at e4
      linarith
  · -- areas
    intro F hF
    have ap (G : Source x.1 ≃ₜ ST3.Sphere) (S : Set ST3.Sphere) :
        placedArea x.1 G S = ST1.area (ST1.representative x.1.2.1).1.val (G ⁻¹' S) :=
      G.measurableEmbedding.map_apply _ _
    have hI : MeasurableSet (ST3.loopInterior y.2.1) :=
      (P192.isOpen_jordan_inner.preimage ((continuous_const
        (y := (⟨y.2.1, hs, hi⟩ : P192.JordanLoop))).prodMk continuous_id)).measurableSet
    set F' := Metric.cthickening (ε / 8) F with hF'
    set W := Metric.thickening (ε / 8 + ε / 8) F with hW
    have hsub : K ⁻¹' F ⊆ H ⁻¹' (F ∩ (ST3.loopInterior y.2.1)ᶜ) ∪
        H' ⁻¹' (F' ∩ (ST3.loopInterior y.2.1 ∪ y.2.1.trace)) := by
      intro u hu
      by_cases h : H u ∈ ST3.loopInterior y.2.1
      · refine Or.inr ⟨?_, (hS' u).1 (Or.inl h)⟩
        refine Metric.mem_cthickening_of_dist_le _ (K u) _ _ hu ?_
        rw [dist_comm]; exact (kI u (Or.inl h)).le
      · exact Or.inl ⟨by rw [mem_preimage, kO u h] at hu; exact hu, h⟩
    have e1 := b2 F hF
    have e2 := c2 F' Metric.isClosed_cthickening
    rw [ap] at e1 e2 ⊢
    have w1 : Metric.thickening (ε / 8) F ⊆ W := Metric.thickening_mono (by linarith) F
    have w2 : Metric.thickening (ε / 8) F' ⊆ W := Metric.thickening_cthickening_subset _ hc.le F
    set ν : Measure ST3.Sphere := (y.1.1.1.2 : Measure ST3.Sphere) with hν
    have e3 : ν (W ∩ (ST3.loopInterior y.2.1)ᶜ) +
        ν (W ∩ (ST3.loopInterior y.2.1 ∪ y.2.1.trace)) ≤ ν W := by
      rw [← measure_inter_add_sdiff W hI, add_comm]
      refine add_le_add ?_ le_rfl
      rw [inter_union_distrib_left]
      refine (measure_union_le _ _).trans ?_
      rw [measure_mono_null inter_subset_right hT0, add_zero]
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add e1 e2
      _ ≤ (ν (W ∩ (ST3.loopInterior y.2.1)ᶜ) + ENNReal.ofReal (ε / 8)) +
          (ν (W ∩ (ST3.loopInterior y.2.1 ∪ y.2.1.trace)) + ENNReal.ofReal (ε / 8)) := by gcongr
      _ = (ν (W ∩ (ST3.loopInterior y.2.1)ᶜ) + ν (W ∩ (ST3.loopInterior y.2.1 ∪ y.2.1.trace))) +
          ENNReal.ofReal (ε / 8 + ε / 8) := by rw [ENNReal.ofReal_add hc.le hc.le]; ring
      _ ≤ _ := add_le_add (e3.trans (measure_mono (Metric.thickening_mono (by linarith) F)))
          (ENNReal.ofReal_le_ofReal (by linarith))
  · -- all loops
    have hAA : Disjoint A A' := Set.disjoint_left.2 fun i h1 h2 =>
      hnot i (b3 i h1).1 (b3 i h1).2 ((himage i).2 (c3 i h2).2)
    have hBB : Disjoint B B' := Set.disjoint_left.2 fun j h1 h2 => by
      obtain ⟨z, hz⟩ := P170.trace_nonempty (ST3.occurrenceLoop j)
      exact Set.disjoint_left.1 (hJmiss j (b4 j h1).1) hz
        (((c4 j h2).2 hz).resolve_left ((b4 j h1).2 hz))
    have hA0 : Disjoint {x.2.1} (A ∪ A') := Set.disjoint_singleton_left.2 fun h =>
      h.elim (fun h => (b3 _ h).1 rfl) fun h => (c3 _ h).1 rfl
    have hB0 : Disjoint {J} (B ∪ B') := Set.disjoint_singleton_left.2 fun h =>
      h.elim (fun h => (b4 _ h).1 hJ) fun h => (c4 _ h).1 hJ
    have hle : min δ₀ (ε / 8) ≤ ε := (min_le_right _ _).trans (by linarith)
    let P : SourceLoop x.1 → ST3.Occurrence y.1.1.2 → Prop := fun (i : SourceLoop x.1) (j : ST3.Occurrence y.1.1.2) =>
      ST3.dLoop (ST3.loopOf (θ i)) (ST3.occurrenceLoop j) < ε ∧
      |(S03.bluePerimeter (ST1.representative x.1.2.1) i : ℝ) /
        S03.B x.1.1 - intrinsicLength y.1.1.1 (ST3.occurrenceLoop j)| < ε ∧
      |(S03.redPerimeter (ST1.representative x.1.2.1) i : ℝ) /
        S03.B x.1.1 - intrinsicLength y.1.1.1 (ST3.occurrenceLoop j)| < ε
    have m0 : P x.2.1 J := by
      change ST3.dLoop (ST3.loopOf (θ x.2.1)) (ST3.occurrenceLoop J) < ε ∧ _
      rw [hJ, hm, ST3.dLoop_properties.1]
      exact ⟨hε, a10.trans_le hle, a11.trans_le hle⟩
    have m1 := union_matching (P := P) hAA hBB
      (by
        obtain ⟨e, he⟩ := b5
        refine ⟨e, fun i => ⟨?_, (he i).2.1.trans (by linarith), (he i).2.2.trans (by linarith)⟩⟩
        rw [hθout _ (b3 _ i.2).2]; exact (he i).1.trans (by linarith))
      (by
        obtain ⟨e, he⟩ := c5
        refine ⟨e, fun i => ⟨?_, (he i).2.1.trans (by linarith), (he i).2.2.trans (by linarith)⟩⟩
        have t1 := hθin _ ((himage _).2 (c3 _ i.2).2)
        have t2 := ST3.dLoop_properties.2.2.1 (ST3.loopOf (θ i.val)) (ST3.loopOf (η' i.val))
          (ST3.occurrenceLoop (e i).val)
        linarith [(he i).1])
    obtain ⟨e, he⟩ := union_matching hA0 hB0
      (single_matching m0) m1
    refine ⟨{x.2.1} ∪ (A ∪ A'), {J} ∪ (B ∪ B'), e, he, fun i hi' => ?_, fun j hj' => ?_⟩
    · simp only [mem_union, mem_singleton_iff, not_or] at hi'
      have hcon : IsPreconnected (H '' sourceTrace x.1 i) := hηr i ▸
        isPreconnected_range (η i).continuous
      rcases one_side hs hi hcon (hmiss i hi'.1) with h | h
      · have h' := h.trans (subset_union_left (t := y.2.1.trace))
        have t1 := c6 i hi'.1 ((himage i).1 h') hi'.2.2
        have t2 := abs_le.1 (ST3.diameter_lipschitz (ST3.loopOf (θ i)) (ST3.loopOf (η' i)))
        linarith [hθin i h', t2.2]
      · have h' := h.trans (compl_subset_compl.2 (subset_union_left (t := y.2.1.trace)))
        rw [hθout i h']
        exact (b6 i hi'.1 h' hi'.2.1).trans (by linarith)
    · simp only [mem_union, mem_singleton_iff, not_or] at hj'
      have h0 := hJne j hj'.1
      have hcon : IsPreconnected (ST3.occurrenceLoop j).trace :=
        isPreconnected_range (Quot.out (ST3.occurrenceLoop j) : ST3.ParametrizedLoop).continuous
      rcases one_side hs hi hcon (hJmiss j h0) with h | h
      · exact (c7 j h0 (h.trans subset_union_left) hj'.2.2).trans (by linarith)
      · exact (b7 j h0 (h.trans (compl_subset_compl.2 subset_union_left)) hj'.2.1).trans (by linarith)
  · rw [hm, ST3.dLoop_properties.1]; exact hε
  · -- marks
    intro i
    by_cases h : H (x.1.2.2.val i) ∈ ST3.loopInterior y.2.1
    · have e1 := kI _ (Or.inl h)
      have e2 := c8 i ((hS' _).1 (Or.inl h))
      linarith [dist_triangle (K (x.1.2.2.val i)) (H' (x.1.2.2.val i)) (y.1.2 i)]
    · rw [kO _ h]
      linarith [b8 i h]
  · intro f
    exact (a9 f).trans_le ((min_le_right _ _).trans (by linarith))
  · have h : min δ₀ (ε / 8) ≤ ε := (min_le_right _ _).trans (by linarith)
    unfold markedDegree
    split_ifs
    · exact a11.trans_le h
    · exact a10.trans_le h

#print axioms near_of_sides
end CriticalFK.P191
