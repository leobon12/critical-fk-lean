import CriticalFK.P1911Settle

/-! P1911: **the load at a point near ∞** (`load_limit`): in the limit at most the mass of the colour of the marked loop. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop ParametrizedLoop loopOf)
open S08 S09 I01 P539
open P1828 (Map Loops Tours Chosen)

section finite
variable {n : ℕ+} (M : ST1.Decorated n)

/-- What one loop gives to the load. -/
def loopLoad (w : ST1.Flag n → ℝ≥0∞) (δ : ℝ≥0∞) (p : ST1.FlagSphere M.1.val) (L : ST1.Interface M.1.val M.2) : ℝ≥0∞ :=
  if Big M δ L ∧ p ∈ redSide M L then (∑ d, if loopAt M d = L then w d else 0) / redArea M L else 0

theorem load_loops (w : ST1.Flag n → ℝ≥0∞) (δ : ℝ≥0∞) (p : ST1.FlagSphere M.1.val) : load M w δ p = ∑ L, loopLoad M w δ p L := by
  unfold load
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun d => loopAt M d)]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.sum_filter]
  unfold loopLoad
  by_cases h : Big M δ L ∧ p ∈ redSide M L
  · rw [ite_eq_left h, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases e : loopAt M d = L
    · rw [ite_eq_left e, ite_eq_left e]
      unfold share
      rw [e, ite_eq_left h.1, indicator_of_mem h.2, div_eq_mul_inv]
    · rw [ite_eq_right e, ite_eq_right e, zero_mul]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases e : loopAt M d = L
    · rw [ite_eq_left e]
      unfold share
      rw [e]
      by_cases h1 : Big M δ L
      · rw [ite_eq_left h1, indicator_of_notMem fun h2 => h ⟨h1, h2⟩]
      · rw [ite_eq_right h1]
    · rw [ite_eq_right e]
end finite

variable {ℓ : ST2.State × Loop → ℝ} {z : ℕ → PalmSample} {S : SphereMarked} {H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere}

/-- The red side is the other side. -/
theorem red_other {y : PalmSample} {K : Source (markOf y).1 ≃ₜ ST3.Sphere} {L : Loops y} {ζ : ParametrizedLoop} (h : Tours y K L ζ)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ (loopOf ζ).trace) (hb : K '' S03.blueSide (Map y) L = sideDomain (loopOf ζ) false) :
    K '' redSide (Map y) L = sideDomain (loopOf ζ) true := by
  refine (image_compl_eq K.bijective).trans ?_
  refine (congrArg compl ((image_union _ _ _).trans (congrArg₂ _ hb h.trace.symm))).trans ?_
  have hz := P495.sideDomains_twoSides ⟨ζ, rfl, h.1⟩ hi
  ext q
  constructor
  · intro a
    have h6 : q ∈ sideDomain (loopOf ζ) false ∪ sideDomain (loopOf ζ) true := by
      rw [hz.union]; exact fun hc => a (Or.inr hc)
    exact h6.resolve_left fun hc => a (Or.inl hc)
  · intro a hc
    rcases hc with hc | hc
    · exact disjoint_left.1 hz.disj hc a
    · have : q ∈ (loopOf ζ).traceᶜ := by rw [← hz.union]; exact Or.inr a
      exact this hc

/-- Loops with two large sides are large. -/
theorem big_large (hP : Picture ℓ z S H) {η : ∀ j, Loops (z j) → ParametrizedLoop} {c : ∀ j, Occurrence S.1.1.2 → Loops (z j)} (h : Chosen z S H η c)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) : ∃ ε > 0, ∀ᶠ j in atTop, ∀ L : Loops (z j), Big (Map (z j)) δ L → ε < (loopOf (η j L)).diameter := by
  have pS : IsProbabilityMeasure (S.1.1.1.2 : Measure ST3.Sphere) := S.1.1.1.2.2
  set t : ℝ := (min δ 1).toReal / 2 with ht
  have m0 : min δ 1 ≠ 0 := (lt_min (pos_iff_ne_zero.2 hδ) one_pos).ne'
  have m1 : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have t0 : 0 < t := half_pos (ENNReal.toReal_pos m0 m1)
  obtain ⟨r, hr, -, h1⟩ := P180.UniformSmallBalls_of ST3.Sphere _ _ hP.area hP.atoms t t0
  obtain ⟨ε, hε, h2⟩ := P705.small_component hr
  refine ⟨ε, hε, h1.mono fun j h4 L hL => ?_⟩
  by_contra hc
  have pj : IsProbabilityMeasure (placedArea (markOf (z j)).1 (H j)) := P191.placed_probability _ _
  obtain ⟨x, hx⟩ := (h.tour j L).component
  obtain ⟨q, hq⟩ := h2 _ (not_lt.1 hc) x
  rw [← hx] at hq
  have key : ∀ A : Set (Source (markOf (z j)).1), H j '' A ⊆ Metric.closedBall q r → δ ≤ ST1.area (Map (z j)).1.val A → False := fun A hA hle => by
    have e1 : ST1.area (Map (z j)).1.val A ≤ placedArea (markOf (z j)).1 (H j) (Metric.closedBall q r) :=
      (P191.placed_apply _ (H j) A).symm.le.trans (measure_mono hA)
    have e2 := h4 q
    have e3 : min δ 1 ≤ placedArea (markOf (z j)).1 (H j) (Metric.closedBall q r) := (min_le_left _ _).trans (hle.trans e1)
    have e4 := (ENNReal.toReal_le_toReal m1 (measure_ne_top _ _)).2 e3
    have e5 : (placedArea (markOf (z j)).1 (H j) (Metric.closedBall q r)).toReal < t := by
      have e6 := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 e2
      rwa [ENNReal.toReal_ofReal t0.le] at e6
    linarith
  rcases hq with hq | hq
  · exact key _ hq hL.1
  · refine key _ (Subset.trans ?_ hq) hL.2
    exact Subset.trans (image_mono (compl_subset_compl.2 subset_union_left)) (image_compl_eq (H j).bijective).le

/-- The scale of the perimeters. -/
theorem per_scale (hP : Picture ℓ z S H) {b : ℕ → ℕ} {s : ℝ} (h : Tendsto (fun j => (b j : ℝ) / S03.B (ST4.size (z j).1)) atTop (𝓝 s)) :
    Tendsto (fun j => (b j : ℝ) / unitScale (z j).1) atTop (𝓝 s) := by
  refine h.congr' ?_
  have h1 := (P70.B_tendsto.comp (tendsto_add_atTop_nat 1)).comp hP.size
  filter_upwards [h1.eventually_ge_atTop 2] with j hj
  have : unitScale (z j).1 = S03.B (ST4.size (z j).1) := max_eq_right hj
  rw [this]

/-- The mass as a sum over the loops. -/
theorem mass_ge (hℓ : Measurable ℓ) (T : ST2.State × LoopCollection) (b : Bool) (F : Finset (Occurrence T.2)) :
    ∑ k ∈ F.filter (fun k => colour T.2 (occurrenceLoop k) = b), weight ℓ T.1 (occurrenceLoop k) ≤ mass ℓ T b := by
  have mc : Measurable fun l : Loop => colour T.2 l := colour_comp measurable_const measurable_id
  have mw : Measurable fun l : Loop => weight ℓ T.1 l := weight_comp hℓ measurable_const measurable_id
  have m : Measurable fun l : Loop => (if colour T.2 l = b then weight ℓ T.1 l else 0 : ℝ≥0∞) := Measurable.ite (mc (measurableSet_singleton b)) mw measurable_const
  unfold mass loopCounting
  rw [lintegral_sum_measure, Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (ENNReal.sum_le_tsum F)
  rw [lintegral_dirac' _ m]

/-- **The load near ∞.** -/
theorem load_limit (hℓ : Measurable ℓ) (hP : Picture ℓ z S H) {v : ∀ j, Source (markOf (z j)).1}
    (hv : Tendsto (fun j => H j (v j)) atTop (𝓝 (OnePoint.infty : ST3.Sphere))) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    limsup (fun j => load (Map (z j)) (flagWeight (unitScale (z j).1) (z j).1 (z j).2.1.1.1) δ (v j) / unitWeight (z j).1) atTop ≤
      mass ℓ S.1.1 (markColour S) := by
  have hD := hP.disjoint
  have pS : IsProbabilityMeasure (S.1.1.1.2 : Measure ST3.Sphere) := S.1.1.1.2.2
  have pj : ∀ j, IsProbabilityMeasure (placedArea (markOf (z j)).1 (H j)) := fun j => P191.placed_probability _ _
  obtain ⟨η, c, h, hper⟩ := partners hP
  obtain ⟨i, hi⟩ := hP.marked
  obtain ⟨ε, hε, hbig⟩ := big_large hP h hδ
  let F := (ST3.finite_large_occurrences S.1.1.2 (ε / 2) (half_pos hε)).toFinset
  let F' := F.filter fun k => colour S.1.1.2 (occurrenceLoop k) = markColour S
  have col : ∀ k : Occurrence S.1.1.2, colour S.1.1.2 (occurrenceLoop k) = markColour S ↔ Same S.1.1.2 (occurrenceLoop i) (occurrenceLoop k) := fun k => by
    unfold markColour
    rw [← hi, eq_comm, colour_iff hD]
  choose b hb hset using settled hP h hi
  -- the weights of the partners
  have wt : ∀ k, ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 (P1816.shape.weight (ℓ (S.1.1.1, occurrenceLoop k)))) ∧
      ∀ j, loopSum (z j).1 (unitScale (z j).1) (z j).2.1.1.1 (c j k) / unitWeight (z j).1 ≤ ENNReal.ofReal (u j) := fun k => by
    obtain ⟨l0, l1⟩ := hP.length k
    have hk := hper k
    rw [← l1] at hk
    obtain ⟨u, hu, hle⟩ := ratio_limit hP.size l0 (per_scale hP hk.1) (per_scale hP hk.2)
    refine ⟨u, hu, fun j => ?_⟩
    rw [loop_units]
    exact ENNReal.ofReal_le_ofReal (hle j)
  choose u hu hle using wt
  let W : ℕ → ℝ≥0∞ := fun j => ∑ k ∈ F', ENNReal.ofReal (u k j) / redArea (Map (z j)) (c j k)
  have hW : Tendsto W atTop (𝓝 (∑ k ∈ F', weight ℓ S.1.1.1 (occurrenceLoop k))) := by
    refine tendsto_finsetSum _ fun k hk => ?_
    have hbk : b k = false := (hb k).2 ((col k).1 (Finset.mem_filter.1 hk).2)
    have hset' := hset k
    rw [hbk] at hset'
    have h1 : Tendsto (fun j => redArea (Map (z j)) (c j k)) atTop (𝓝 ((S.1.1.1.2 : Measure ST3.Sphere) (sideDomain (occurrenceLoop k) true))) := by
      have h2 := P191.side_areas hP.area (fun j => (⟨η j (c j k), rfl, (h.tour j _).1⟩ : (loopOf (η j (c j k))).IsSimple)) (h.simple k) (h.plane k) (hP.null k) (h.conv k) true
      have h3 := (ENNReal.tendsto_toReal_iff (fun j => measure_ne_top _ _) (measure_ne_top _ _)).1 h2
      refine h3.congr' ?_
      filter_upwards [hset', h.finite_plane k] with j h4 h5
      rw [← red_other (h.tour j _) h5 h4]
      exact P191.placed_apply _ (H j) _
    exact ENNReal.Tendsto.div (ENNReal.tendsto_ofReal (hu k)) (Or.inr (hP.sides k true).ne') h1 (Or.inl (measure_ne_top _ _))
  -- the points lie on the red side of the partners with the right colour only
  have red : ∀ᶠ j in atTop, ∀ k ∈ F, v j ∈ redSide (Map (z j)) (c j k) → k ∈ F' :=
    (Finset.eventually_all _).2 fun k hk => by
      have hinf : (OnePoint.infty : ST3.Sphere) ∈ sideDomain (occurrenceLoop k) true := mem_connectedComponentIn (h.plane k)
      filter_upwards [h.point k hv hinf, hset k] with j h1 h2 h3
      refine Finset.mem_filter.2 ⟨hk, (col k).2 ((hb k).1 ?_)⟩
      by_contra hc
      have hc : b k = true := by simpa using hc
      rw [hc] at h2
      rw [← h2] at h1
      exact h3 (Or.inl ((P1828.moved (H j) (c j k) (v j)).1 h1))
  have inj : ∀ᶠ j in atTop, ∀ k ∈ F', ∀ l ∈ F', k ≠ l → c j k ≠ c j l :=
    (Finset.eventually_all _).2 fun k _ => (Finset.eventually_all _).2 fun l _ => by
      by_cases hkl : k = l
      · exact Eventually.of_forall fun _ h => (h hkl).elim
      · exact (h.ne hkl).mono fun _ h _ => h
  have bound : ∀ᶠ j in atTop, load (Map (z j)) (flagWeight (unitScale (z j).1) (z j).1 (z j).2.1.1.1) δ (v j) / unitWeight (z j).1 ≤ W j := by
    filter_upwards [red, inj, hbig, h.large ε hε] with j h1 h2 h3 h4
    set w := flagWeight (unitScale (z j).1) (z j).1 (z j).2.1.1.1
    have e1 : load (Map (z j)) w δ (v j) ≤ ∑ k ∈ F', loopLoad (Map (z j)) w δ (v j) (c j k) := by
      have e0 : load (Map (z j)) w δ (v j) = ∑ L : Loops (z j), loopLoad (Map (z j)) w δ (v j) L := load_loops (Map (z j)) w δ (v j)
      have e3 : ∑ L ∈ F'.image (c j), loopLoad (Map (z j)) w δ (v j) L = ∑ k ∈ F', loopLoad (Map (z j)) w δ (v j) (c j k) :=
        Finset.sum_image fun k hk l hl e => by_contra fun hn => h2 k hk l hl hn e
      rw [e0, ← e3]
      refine (Finset.sum_subset (Finset.subset_univ _) fun L _ hL => ?_).ge
      unfold loopLoad
      refine ite_eq_right fun h5 => hL ?_
      obtain ⟨k, hk, rfl⟩ := h4 L (h3 L h5.1)
      exact Finset.mem_image_of_mem _ (h1 k ((ST3.finite_large_occurrences S.1.1.2 (ε / 2) (half_pos hε)).mem_toFinset.2 hk) h5.2)
    refine (ENNReal.div_le_div_right e1 _).trans ?_
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have e2 : loopLoad (Map (z j)) w δ (v j) (c j k) ≤ loopSum (z j).1 (unitScale (z j).1) (z j).2.1.1.1 (c j k) / redArea (Map (z j)) (c j k) := by
      unfold loopLoad
      split_ifs
      · exact le_rfl
      · exact bot_le
    refine (mul_le_mul' e2 le_rfl).trans ?_
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact ENNReal.div_le_div_right (hle k j) _
  calc _ ≤ limsup W atTop := limsup_le_limsup bound
    _ = _ := hW.limsup_eq
    _ ≤ _ := mass_ge hℓ S.1.1 (markColour S) F

end CriticalFK.P1911
