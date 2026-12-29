import CriticalFK.S09DefsPlacements
import CriticalFK.P365Hull

/-! P1436: deterministic part. A tour with a definite area on both sides is not small;
two distinct large tours stay apart; coordinates keep points apart. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1436
open ST3 (Sphere)

/-- Closed neighbourhoods with connected complement form a basis on the sphere. -/
theorem exists_coconnected (z : Sphere) {U : Set Sphere} (hU : U ∈ 𝓝 z) :
    ∃ W ⊆ U, IsClosed W ∧ W ∈ 𝓝 z ∧ IsPreconnected Wᶜ := by
  induction z using OnePoint.rec with
  | infty =>
    have hc := (OnePoint.isOpenEmbedding_coe (X := ℂ)).continuous
    obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.mp hU
    have hK : IsCompact ((↑) ⁻¹' V : Set ℂ)ᶜ := ((OnePoint.isOpen_iff_of_mem hzV).mp hVo).2
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
    have ho : IsOpen ((↑) '' Metric.ball (0 : ℂ) R : Set Sphere) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    refine ⟨((↑) '' Metric.ball (0 : ℂ) R : Set Sphere)ᶜ, ?_, ho.isClosed_compl, ?_, ?_⟩
    · intro y hy
      induction y using OnePoint.rec with
      | infty => exact hVU hzV
      | coe y =>
        by_contra h
        exact hy ⟨y, hR (fun h' => h (hVU h')), rfl⟩
    · have hk : IsCompact ((↑) '' Metric.closedBall (0 : ℂ) R : Set Sphere) :=
        (isCompact_closedBall _ _).image hc
      refine mem_of_superset (hk.isClosed.isOpen_compl.mem_nhds ?_)
        (compl_subset_compl.mpr (image_mono Metric.ball_subset_closedBall))
      rintro ⟨y, -, hy⟩
      exact OnePoint.coe_ne_infty y hy
    · rw [compl_compl]
      exact (convex_ball _ _).isPreconnected.image _ hc.continuousOn
  | coe c =>
    have he := OnePoint.isOpenEmbedding_coe (X := ℂ)
    have hc := he.continuous
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hc.continuousAt.preimage_mem_nhds hU)
    refine ⟨(↑) '' Metric.closedBall c r, image_subset_iff.mpr hrU,
      ((isCompact_closedBall _ _).image hc).isClosed,
      he.isOpenMap.image_mem_nhds (Metric.closedBall_mem_nhds c hr), ?_⟩
    have h1 : IsPreconnected ((↑) '' (Metric.closedBall c r)ᶜ : Set Sphere) :=
      (P365.compl_closedBall c hr.le).image _ hc.continuousOn
    refine h1.subset_closure ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩ ⟨w, hw, h⟩
      exact hy (OnePoint.coe_injective h ▸ hw)
    · intro y hy
      induction y using OnePoint.rec with
      | coe y => exact subset_closure ⟨y, fun h => hy ⟨y, h, rfl⟩, rfl⟩
      | infty =>
        rw [mem_closure_iff]
        intro V hVo hV
        have hK : IsCompact ((↑) ⁻¹' V : Set ℂ)ᶜ := ((OnePoint.isOpen_iff_of_mem hV).mp hVo).2
        by_contra h
        have hs : (univ : Set ℂ) ⊆ ((↑) ⁻¹' V : Set ℂ)ᶜ ∪ Metric.closedBall c r := by
          intro w _
          by_contra hw
          simp only [mem_union, not_or, mem_compl_iff, not_not] at hw
          exact h ⟨w, hw.1, w, hw.2, rfl⟩
        exact noncompact_univ ℂ
          ((hK.union (isCompact_closedBall _ _)).of_isClosed_subset isClosed_univ hs)

/-- For a weak limit without atoms, small sets lie in co-connected sets of small mass, uniformly. -/
theorem small_sets {μ : ℕ → Measure Sphere} {ν : Measure Sphere}
    (h : S09.FiniteWeakly μ ν) (hν : ∀ x, ν {x} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ s : Set Sphere, s.Nonempty → Metric.diam s < δ →
      ∃ W : Set Sphere, s ⊆ W ∧ IsPreconnected Wᶜ ∧ (μ n W).toReal < ε := by
  have := h.2.1
  have key (z : Sphere) : ∃ W : Set Sphere, W ∈ 𝓝 z ∧ IsPreconnected Wᶜ ∧
      ∀ᶠ n in atTop, (μ n W).toReal < ε := by
    obtain ⟨U, hzU, hUo, hU⟩ := ({z} : Set Sphere).exists_isOpen_lt_of_lt (ENNReal.ofReal ε)
      (by rw [hν z]; exact ENNReal.ofReal_pos.mpr hε)
    obtain ⟨W, hWU, hWc, hWz, hWp⟩ := exists_coconnected z (hUo.mem_nhds (hzU rfl))
    refine ⟨W, hWz, hWp, ?_⟩
    obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed hUo.isClosed_compl hWc
      (disjoint_left.mpr fun x hx hxW => hx (hWU hxW))
    have hb : Bornology.IsBounded (range f) :=
      (Metric.isBounded_Icc (0 : ℝ) 1).subset (range_subset_iff.mpr hf)
    have hi (ρ : Measure Sphere) [IsFiniteMeasure ρ] : Integrable f ρ :=
      Integrable.of_bound f.continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]; exact (hf x).2)
    have hlim : ∫ x, f x ∂ν < ε := by
      calc ∫ x, f x ∂ν ≤ ∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂ν := by
            apply integral_mono (hi ν) ((integrable_const _).indicator hUo.measurableSet)
            intro x
            by_cases hx : x ∈ U
            · simpa [hx] using (hf x).2
            · simpa [hx] using (hf0 hx).le
        _ = (ν U).toReal := by
            rw [integral_indicator hUo.measurableSet]; simp [Measure.real]
        _ < ε := by
            rw [← ENNReal.toReal_ofReal hε.le]
            exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hU
    filter_upwards [(h.2.2 f f.continuous hb).eventually (gt_mem_nhds hlim)] with n hn
    have := h.1 n
    refine lt_of_le_of_lt ?_ hn
    calc (μ n W).toReal = ∫ x, W.indicator (fun _ => (1 : ℝ)) x ∂μ n := by
          rw [integral_indicator hWc.measurableSet]; simp [Measure.real]
      _ ≤ ∫ x, f x ∂μ n := by
          apply integral_mono ((integrable_const _).indicator hWc.measurableSet) (hi _)
          intro x
          by_cases hx : x ∈ W
          · simpa [hx] using (hf1 hx).ge
          · simpa [hx] using (hf x).1
  choose W hW hWp hWn using key
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun z => interior (W z))
    (fun z _ => interior_mem_nhds.mpr (hW z))
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set Sphere))
    (c := fun z : T => interior (W z)) isCompact_univ (fun _ => isOpen_interior)
    (fun x hx => by
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hT hx)
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, hxz⟩)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [(eventually_all_finset T).mpr fun z _ => hWn z] with n hn s hs hd
  obtain ⟨x, hx⟩ := hs
  obtain ⟨z, hz⟩ := hL x (mem_univ x)
  refine ⟨W z, fun y hy => interior_subset (hz ?_), hWp z, hn z z.2⟩
  exact (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ s)) hy hx).trans_lt hd

/-- If the loops of the limit are disjoint, two distinct large tours stay apart. -/
theorem large_tours_apart {x : ℕ → S09.FiniteSample} {y : S09.SphereSample}
    {H : ∀ n, S09.Source (x n) ≃ₜ Sphere} (h : S09.FullLoopComparison x y H)
    (hy : y.1.2.IsSimpleDisjoint) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d > 0, ∀ᶠ n in atTop, ∀ i j : S09.SourceLoop (x n), i ≠ j →
      let tr := ST1.interfaceTrace (ST1.representative (x n).2.1).1.val
        (ST1.representative (x n).2.1).2
      δ ≤ Metric.diam (H n '' tr i) → δ ≤ Metric.diam (H n '' tr j) →
      ∀ p ∈ H n '' tr i, ∀ q ∈ H n '' tr j, d ≤ dist p q := by
  obtain ⟨η, hη, hm⟩ := h
  have hcpt (I : ST3.Occurrence y.1.2) : IsCompact (ST3.occurrenceLoop I).trace :=
    isCompact_range (ContinuousMap.continuous _)
  have hF := ST3.finite_large_occurrences y.1.2 (δ / 4) (by positivity)
  have hsep (I J : ST3.Occurrence y.1.2) : ∃ d > 0, I ≠ J →
      ∀ p ∈ (ST3.occurrenceLoop I).trace, ∀ q ∈ (ST3.occurrenceLoop J).trace, d ≤ dist p q := by
    by_cases hIJ : I = J
    · exact ⟨1, one_pos, fun h => (h hIJ).elim⟩
    · obtain ⟨r, hr, hd⟩ := Metric.exists_pos_forall_lt_edist (hcpt I) (hcpt J).isClosed (hy.2 I J hIJ)
      refine ⟨r, hr, fun _ p hp q hq => ?_⟩
      have := hd p hp q hq
      rw [edist_nndist, ENNReal.coe_lt_coe] at this
      exact_mod_cast this.le
  choose g hg hgs using hsep
  obtain ⟨d, hd, hdg⟩ : ∃ d > 0, ∀ I ∈ hF.toFinset, ∀ J ∈ hF.toFinset, d ≤ g I J := by
    have hfin : ∀ S : Finset (ST3.Occurrence y.1.2 × ST3.Occurrence y.1.2),
        ∃ d > 0, ∀ P ∈ S, d ≤ g P.1 P.2 := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert P S _ ih =>
        obtain ⟨d, hd, hS⟩ := ih
        refine ⟨min d (g P.1 P.2), lt_min hd (hg _ _), fun Q hQ => ?_⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hS Q hQ)
    obtain ⟨d, hd, h⟩ := hfin (hF.toFinset ×ˢ hF.toFinset)
    exact ⟨d, hd, fun I hI J hJ => h (I, J) (Finset.mk_mem_product hI hJ)⟩
  refine ⟨d / 2, by positivity, ?_⟩
  filter_upwards [hm (min (δ / 4) (d / 4)) (by positivity)] with n hn i j hij tr hi hj p hp q hq
  obtain ⟨A, B, e, hA, hout, -⟩ := hn
  have large (i : S09.SourceLoop (x n))
      (hi : δ ≤ Metric.diam (H n '' ST1.interfaceTrace (ST1.representative (x n).2.1).1.val
        (ST1.representative (x n).2.1).2 i)) :
      ∃ hiA : i ∈ A, (e ⟨i, hiA⟩).val ∈ hF.toFinset ∧
        ∀ p ∈ H n '' ST1.interfaceTrace (ST1.representative (x n).2.1).1.val
          (ST1.representative (x n).2.1).2 i,
          ∃ p' ∈ (ST3.occurrenceLoop (e ⟨i, hiA⟩).val).trace, dist p p' < d / 4 := by
    have hdi : (ST3.loopOf (η n i)).diameter = Metric.diam (H n ''
        ST1.interfaceTrace (ST1.representative (x n).2.1).1.val
          (ST1.representative (x n).2.1).2 i) := by
      rw [ST3.Loop.diameter, ST3.trace_loopOf, (hη n i).2]
    have hiA : i ∈ A := by
      by_contra hiA
      have := (hout i hiA).trans (min_le_left _ _)
      linarith
    have hclose := (hA ⟨i, hiA⟩).1
    refine ⟨hiA, ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      have h1 := (abs_le.mp (ST3.diameter_lipschitz (ST3.loopOf (η n i))
        (ST3.occurrenceLoop (e ⟨i, hiA⟩).val))).2
      have h2 := hclose.trans_le (min_le_left _ _)
      change δ / 4 < _
      linarith
    · intro p hp
      rw [← (hη n i).2] at hp
      obtain ⟨t, rfl⟩ := hp
      rw [← Quot.out_eq (ST3.occurrenceLoop (e ⟨i, hiA⟩).val)] at hclose
      change ST3.dLoop _ (ST3.loopOf _) < _ at hclose
      rw [ST3.dLoop_loopOf] at hclose
      obtain ⟨k, hk⟩ := P12.frechet_exists_lt (hclose.trans_le (min_le_right _ _))
      exact ⟨_, ⟨k t, rfl⟩, (ContinuousMap.dist_apply_le_dist t).trans_lt hk⟩
  obtain ⟨hiA, hiF, hin⟩ := large i hi
  obtain ⟨hjA, hjF, hjn⟩ := large j hj
  have hne : (e ⟨i, hiA⟩).val ≠ (e ⟨j, hjA⟩).val := fun h =>
    hij (congrArg Subtype.val (e.injective (Subtype.ext h)))
  obtain ⟨p', hp', hpp⟩ := hin p hp
  obtain ⟨q', hq', hqq⟩ := hjn q hq
  have h1 := (hdg _ hiF _ hjF).trans (hgs _ _ hne p' hp' q' hq')
  have h2 := dist_triangle4 p' p q q'
  rw [dist_comm p' p] at h2
  linarith

/-- Uniform convergence of the inverses keeps separated points separated. -/
theorem coordinates_apart {f : ℕ → Sphere ≃ₜ Sphere} {m : Sphere ≃ₜ Sphere}
    (h : TendstoUniformly (fun n => (f n).symm) m.symm atTop) {d : ℝ} (hd : 0 < d) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ p q, d ≤ dist p q → c ≤ dist (f n p) (f n q) := by
  obtain ⟨c, hc, hm⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous m.symm.continuous) (d / 3) (by positivity)
  refine ⟨c, hc, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp h (d / 3) (by positivity)] with n hn p q hpq
  by_contra hlt
  have h1 := hm (not_le.mp hlt)
  have h2 := hn (f n p)
  have h3 := hn (f n q)
  simp only [Homeomorph.symm_apply_apply] at h2 h3
  have h4 := dist_triangle4 p (m.symm (f n p)) (m.symm (f n q)) q
  rw [dist_comm p (m.symm (f n p))] at h4
  linarith

end CriticalFK.P1436
