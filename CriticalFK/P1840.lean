import CriticalFK.P1840Mean

/-! P1840: `P1830.Gap7`. If bare maps converge to a good label, the mean of a test of the history converges. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1840
open ST3 P1830 I01 P704

section Sequence
variable {P : ℕ → ℝ} {b : ℕ → Bare} {v : Label} {q : Label × Loop → ℝ} {c : Label × Loop → Bool} {m : Kernel (Label × Loop) ST1.Sphere}

/-- For fixed coins and pool the history of loops which converge to l converges. -/
theorem history_tendsto (hv : GoodLabel v) (ha : Approach P b v) (hb : BlueTo b v c) (o : Occurrence v.1.1.2) {i : ∀ j, Loops (b j)}
    (hi : Tendsto (fun j => ringAt (b j) (i j)) atTop (𝓝 (occurrenceLoop o))) {σ : ℕ → Bool} {τ : ℕ → ℕ → Bool}
    (hτ : ∀ s, Tendsto (fun j => signedAt (b j) (τ j) s) atTop (𝓝 (thin v.1.1.2 σ s))) (p : Pool) :
    Tendsto (fun j => loopHistory (P j) (b j) (i j) (τ j) p) atTop
      (𝓝 (limitHistory v (occurrenceLoop o) (c (v,occurrenceLoop o)) σ p)) := by
  have h1 := side_restrict ha.area (fun j => ⟨_,rfl,P266.ring_injective _ _ (b j).2.2 (i j)⟩) (hv.disjoint.1 o) (hv.planar o) (hv.null o) hi
    (c (v,occurrenceLoop o))
  have h2 := ((ha.area.prodMk_nhds h1).prodMk_nhds (hi.prodMk_nhds ((hτ true).prodMk_nhds (hτ false)))).prodMk_nhds
    (ha.size.prodMk_nhds (tendsto_const_nhds (x := p)))
  refine h2.congr' ?_
  filter_upwards [hb o id strictMono_id i hi] with j hj
  have hj' : blueAt (b j) (i j) = S08.sideDomain (ringAt (b j) (i j)) (c (v,occurrenceLoop o)) := hj
  rw [loopHistory_eq, hj']
  rfl

/-- The mean of a test, if the loop i j is central, converges. -/
theorem mean_tendsto (hv : GoodLabel v) (ha : Approach P b v) (hb : BlueTo b v c) (hl : LinksTo b v q m)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hε0 : Tendsto ε atTop (𝓝 0))
    (M : ∀ j, Match (ringLoopAt (b j)) (fun i : Occurrence v.1.1.2 => i.val.1) (ε j))
    {G : P1831.History → ℝ} (hG : P1831.IsTest G) (o : Occurrence v.1.1.2) (ho : 0 < q (v,occurrenceLoop o)) {i : ∀ j, Loops (b j)}
    (hi : Tendsto (fun j => ringAt (b j) (i j)) atTop (𝓝 (occurrenceLoop o))) :
    Tendsto (fun j => ∫ p, linkMean (b j) (i j) (fun w => G (loopHistory (P j) (b j) (i j) p.1 p.2,w)) ∂coins.prod poolLaw) atTop
      (𝓝 (∫ p, ∫ w, G (limitHistory v (occurrenceLoop o) (c (v,occurrenceLoop o)) p.1 p.2,w) ∂m (v,occurrenceLoop o) ∂coins.prod poolLaw)) := by
  have := coins_probability
  have : IsProbabilityMeasure poolLaw := by unfold poolLaw; infer_instance
  choose π hπ using fun j => signed_near (hε j).le (M j)
  have e (j) := coins_change (π j) fun p => linkMean (b j) (i j) (fun w => G (loopHistory (P j) (b j) (i j) p.1 p.2,w))
  simp only [e]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun j => ?_) (integrable_const 1) (fun j => .of_forall fun p => ?_)
    (.of_forall fun p => ?_)
  · have h1 : Measurable fun p : (ℕ → Bool) × Pool => ((p.1 ∘ π j,p.2) : (ℕ → Bool) × Pool) :=
      (measurable_pi_iff.2 fun n => (measurable_pi_apply (π j n)).comp measurable_fst).prodMk measurable_snd
    exact ((linkMean_measurable (b j) (i j) fun w => test_measurable hG (P j) (b j) (i j) w).comp h1).aestronglyMeasurable
  · have h2 := linkMean_bounds (b j) (i j) fun w => hG.2 (loopHistory (P j) (b j) (i j) (p.1 ∘ π j) p.2,w)
    rw [Real.norm_eq_abs, abs_of_nonneg h2.1]; exact h2.2
  · have h3 : Tendsto (fun j => loopHistory (P j) (b j) (i j) (p.1 ∘ π j) p.2) atTop
        (𝓝 (limitHistory v (occurrenceLoop o) (c (v,occurrenceLoop o)) p.1 p.2)) :=
      history_tendsto hv ha hb o hi (fun s => tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ => dist_nonneg) (fun j => hπ j p.1 s) hε0)) p.2
    exact linkMean_tendsto hG.1 h3 (hl o ho id strictMono_id i hi _ (hG.1.comp (continuous_const.prodMk continuous_id)))

end Sequence

/-- The limit as a sum over the loops of the label. -/
theorem limitSampler_eq (G : P1831.History → ℝ) (q : Label × Loop → ℝ) (c : Label × Loop → Bool) (m : Kernel (Label × Loop) ST1.Sphere)
    (v : Label) : limitSampler G q c m v = ∑' o : Occurrence v.1.1.2, q (v,occurrenceLoop o) *
      ∫ p, ∫ w, G (limitHistory v (occurrenceLoop o) (c (v,occurrenceLoop o)) p.1 p.2,w) ∂m (v,occurrenceLoop o) ∂coins.prod poolLaw := by
  unfold limitSampler
  rw [← (P493.occurrenceIndex_injective v.1.1.2).tsum_eq (f := limitTerm G q c m v)]
  · refine tsum_congr fun o => ?_
    unfold limitTerm
    rw [ite_eq_left (by rw [P493.occurrenceIndex_spec]; exact Option.some_ne_none _), P493.enumLoop_occurrenceIndex]
  · intro n hn
    by_cases h : S07.loopEnumerator v.1.1.2 n ≠ none
    · exact ⟨P493.slotOccurrence _ n h, P493.index_slotOccurrence _ n h⟩
    · exact absurd (ite_eq_right h) hn

theorem Gap7_of : CriticalFK.P1830.Gap7 := by
  intro P b v q c m hm hv ha h0 hq hq1 hc hb hl G hG
  have := coins_probability
  have hpool : IsProbabilityMeasure poolLaw := by unfold poolLaw; infer_instance
  obtain ⟨ε, hε, hε0, hM⟩ := (matching_converges_iff_tolerances _ _).1 ((collection_tendsto_iff _ _).1 ha.loops)
  let M (j) := (match_of (lists_loops (b j)) (lists_self v.1.1.2) (hM j)).some
  let d (j) : Loops (b j) := Classical.choice (loops_nonempty (h0 j))
  let e (j) (o : Occurrence v.1.1.2) : Loops (b j) := if h : o ∈ (M j).target then ((M j).equiv.symm ⟨o,h⟩).1 else d j
  have he {j o} (h : o ∈ (M j).target) : e j o = ((M j).equiv.symm ⟨o,h⟩).1 := dite_eq_left h
  have ht (o : Occurrence v.1.1.2) : ∀ᶠ j in atTop, o ∈ (M j).target := by
    filter_upwards [hε0.eventually (gt_mem_nhds o.val.1.2)] with j hj
    by_contra h
    exact absurd ((M j).small' o h) (not_le.2 hj)
  have hi (o : Occurrence v.1.1.2) : Tendsto (fun j => ringAt (b j) (e j o)) atTop (𝓝 (occurrenceLoop o)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hε0)
    filter_upwards [ht o] with j hj
    have h := (M j).near ((M j).equiv.symm ⟨o,hj⟩)
    rw [Equiv.apply_symm_apply] at h
    rw [he hj]
    exact h
  have hinj (F : Finset (Occurrence v.1.1.2)) : ∀ᶠ j in atTop, InjOn (e j) F := by
    filter_upwards [(Finset.eventually_all F).2 fun o _ => ht o] with j hj o ho o' ho' h
    rw [he (hj o ho), he (hj o' ho')] at h
    exact congrArg Subtype.val ((M j).equiv.symm.injective (Subtype.ext h))
  have hs (j) := sampler_loops (P j) (b j) fun i w => test_integrable hG (P j) (b j) i w
  simp only [hs]
  rw [limitSampler_eq]
  have prob01 {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
      0 ≤ ∫ x, f x ∂μ ∧ ∫ x, f x ∂μ ≤ 1 := by
    refine ⟨integral_nonneg fun x => (hf x).1, (le_abs_self _).trans ?_⟩
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := 1) (f := f) (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]; exact (hf x).2)
  exact sum_limit (fun j i => chance_nonneg _ _ i) (fun j => chance_sum (h0 j)) (fun j i => prob01 _ fun p => linkMean_bounds _ _ fun w => hG.2 _)
    (fun o => hq _) hq1 (fun o => prob01 _ fun p => prob01 _ fun w => hG.2 _) e hinj
    (fun o => hc o id strictMono_id (fun j => e j o) (hi o)) (fun o ho => mean_tendsto hv ha hb hl hε hε0 M hG o ho (hi o))

end CriticalFK.P1840

#print axioms CriticalFK.P1840.Gap7_of
