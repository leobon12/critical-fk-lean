import CriticalFK.P472Box

/-! P472, part 24: **the two lengths of a loop agree**: off the earlier curve the length of the state after the loop, on the side of the loop, and the
length of the disk inside the loop are the same measure on the parent disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 S07 S04
open P114 (Same kf stq pp arc tgt tch Aff)
open P112 (Marks)
open P106 (Gen)

variable {h : HField} {d : MarkedD} {g : Geometry}

/-! ### Boxes in the disk -/

/-- A box in the coordinates of the disk. -/
def dbox (p q u v : ℝ) : Set ℂ := {w | w ≠ 1 ∧ uncayley w ∈ box p q u v}

theorem box_open (p q u v : ℝ) : IsOpen (box p q u v) := by
  have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : ContinuousOn (fun z : ℂ => z.re / z.im) {z | 0 < z.im} :=
    Complex.continuous_re.continuousOn.div Complex.continuous_im.continuousOn fun z hz => (show 0 < z.im from hz).ne'
  have h3 := h2.isOpen_inter_preimage h1 (isOpen_Ioo (a := u) (b := v))
  convert h3.inter ((isOpen_Ioo (a := p) (b := q)).preimage Complex.continuous_normSq) using 1
  ext z
  simp only [box, mem_ofPred_eq, mem_inter_iff, mem_preimage]
  tauto

theorem dbox_open (p q u v : ℝ) : IsOpen (dbox p q u v) := by
  have h1 : IsOpen {w : ℂ | w ≠ 1} := isOpen_ne
  have h2 : ContinuousOn uncayley {w : ℂ | w ≠ 1} := fun w hw => (P114.cont_uncayley hw).continuousWithinAt
  exact h2.isOpen_inter_preimage h1 (box_open p q u v)

theorem dbox_ball {p q u v : ℝ} : dbox p q u v ⊆ Metric.ball 0 1 := by
  rintro w ⟨h1, h2⟩
  have h3 : S04.cayley (uncayley w) ∈ points dWin := P88.conf_cayley.maps (show uncayley w ∈ points hWin from h2.1)
  rwa [P88.cayley_uncayley h1, P114.ball_disk] at h3

theorem dbox_inter (p q u v p' q' u' v' : ℝ) : dbox p q u v ∩ dbox p' q' u' v' = dbox (max p p') (min q q') (max u u') (min v v') := by
  ext w
  simp only [dbox, box, mem_inter_iff, mem_ofPred_eq, mem_Ioo, max_lt_iff, lt_min_iff]
  tauto

/-- Small boxes about a point of the disk. -/
theorem small_box {w : ℂ} (hw : ‖w‖ < 1) {V : Set ℂ} (hV : IsOpen V) (hwV : w ∈ V) :
    ∃ p q u v : ℚ, (0 : ℝ) < p ∧ (u : ℝ) < v ∧ w ∈ dbox p q u v ∧ dbox p q u v ⊆ V := by
  have w1 : w ≠ 1 := fun k => by rw [k, norm_one] at hw; exact lt_irrefl _ hw
  have hz : 0 < (uncayley w).im := P88.conf_uncayley.maps (show w ∈ points dWin by rw [P114.ball_disk]; exact mem_ball_zero_iff.2 hw)
  set z := uncayley w with hzd
  -- the point from its coordinates
  let κ : ℝ × ℝ → ℂ := fun c => S04.cayley (((Real.sqrt (c.1 / (1 + c.2 ^ 2)) * c.2 : ℝ) : ℂ) + ((Real.sqrt (c.1 / (1 + c.2 ^ 2)) : ℝ) : ℂ) * Complex.I)
  have back : ∀ y : ℂ, 0 < y.im → κ (Complex.normSq y, y.re / y.im) = S04.cayley y := fun y hy => by
    have e1 : Complex.normSq y / (1 + (y.re / y.im) ^ 2) = y.im ^ 2 := by
      rw [Complex.normSq_apply]; field_simp; ring
    have e2 : Real.sqrt (Complex.normSq y / (1 + (y.re / y.im) ^ 2)) = y.im := by rw [e1, Real.sqrt_sq hy.le]
    show S04.cayley _ = _
    dsimp only
    rw [e2, mul_div_cancel₀ _ hy.ne', Complex.re_add_im]
  have r0 : 0 < Complex.normSq z := Complex.normSq_pos.2 fun k => by rw [k] at hz; exact lt_irrefl _ hz
  have hκ : ContinuousAt κ (Complex.normSq z, z.re / z.im) := by
    have c1 : ContinuousAt (fun c : ℝ × ℝ => (((Real.sqrt (c.1 / (1 + c.2 ^ 2)) * c.2 : ℝ) : ℂ) + ((Real.sqrt (c.1 / (1 + c.2 ^ 2)) : ℝ) : ℂ) * Complex.I))
        (Complex.normSq z, z.re / z.im) := by
      have c2 : Continuous fun c : ℝ × ℝ => Real.sqrt (c.1 / (1 + c.2 ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_fst.div (by fun_prop) fun c => by positivity)
      exact ((Complex.continuous_ofReal.comp (c2.mul continuous_snd)).add ((Complex.continuous_ofReal.comp c2).mul continuous_const)).continuousAt
    refine ContinuousAt.comp (g := S04.cayley) ?_ c1
    have e1 : Complex.normSq z / (1 + (z.re / z.im) ^ 2) = z.im ^ 2 := by rw [Complex.normSq_apply]; field_simp; ring
    have e2 : Real.sqrt (Complex.normSq z / (1 + (z.re / z.im) ^ 2)) = z.im := by rw [e1, Real.sqrt_sq hz.le]
    dsimp only
    rw [e2, mul_div_cancel₀ _ hz.ne', Complex.re_add_im]
    exact ((P88.conf_cayley.diff z hz).continuousWithinAt.continuousAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz))
  have hκw : κ (Complex.normSq z, z.re / z.im) = w := by rw [back z hz, hzd, P88.cayley_uncayley w1]
  have hN : κ ⁻¹' V ∈ 𝓝 (Complex.normSq z, z.re / z.im) := hκ (by rw [hκw]; exact hV.mem_nhds hwV)
  rw [nhds_prod_eq] at hN
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hN
  obtain ⟨p₁, q₁, h1, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hA (lt_mem_nhds r0))
  obtain ⟨u₁, v₁, h3, h4⟩ := mem_nhds_iff_exists_Ioo_subset.1 hB
  obtain ⟨p, p1, p2⟩ := exists_rat_btwn (max_lt h1.1 r0)
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn h1.2
  obtain ⟨u, u1, u2⟩ := exists_rat_btwn h3.1
  obtain ⟨v, v1, v2⟩ := exists_rat_btwn h3.2
  refine ⟨p, q, u, v, (le_max_right _ _).trans_lt p1, u2.trans v1, ⟨w1, hz, ⟨p2, q1⟩, ⟨u2, v1⟩⟩, ?_⟩
  rintro w' ⟨a1, a2, a3, a4⟩
  have h5 := back _ a2
  rw [P88.cayley_uncayley a1] at h5
  rw [← h5]
  exact hAB ⟨(h2 ⟨(le_max_left _ _).trans_lt (p1.trans a3.1), a3.2.trans q2⟩).1, h4 ⟨u1.trans a4.1, a4.2.trans v2⟩⟩

/-- **Two finite measures which agree on the boxes that miss a compact set agree off this set.** -/
theorem box_ext {M₁ M₂ : Measure ℂ} [IsFiniteMeasure M₁] [IsFiniteMeasure M₂] {K : Set ℂ} (hK : IsClosed K)
    (h : ∀ p q u v : ℚ, (0 : ℝ) < p → (u : ℝ) < v → Disjoint (dbox p q u v) K → M₁ (dbox p q u v) = M₂ (dbox p q u v))
    {E : Set ℂ} (hE : MeasurableSet E) (hEK : E ⊆ Metric.ball 0 1 \ K) : M₁ E = M₂ E := by
  set O : Set ℂ := Metric.ball 0 1 \ K with hOd
  have hO : IsOpen O := Metric.isOpen_ball.sdiff hK
  let ι : Set (ℚ × ℚ × ℚ × ℚ) := {c | (0 : ℝ) < c.1 ∧ (c.2.2.1 : ℝ) < c.2.2.2 ∧ Disjoint (dbox c.1 c.2.1 c.2.2.1 c.2.2.2) K}
  let S : Set (Set O) := range fun c : ι => Subtype.val ⁻¹' dbox c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2
  have hS : TopologicalSpace.IsTopologicalBasis S := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨c, rfl⟩; exact (dbox_open _ _ _ _).preimage continuous_subtype_val
    · rintro ⟨w, hw⟩ V hwV hV
      obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
      obtain ⟨p, q, u, v, a1, a2, a3, a4⟩ := small_box (mem_ball_zero_iff.1 hw.1) (hV'.inter hO) ⟨hwV, hw⟩
      refine ⟨_, ⟨⟨(p, q, u, v), a1, a2, Set.disjoint_left.2 fun y hy hk => (a4 hy).2.2 hk⟩, rfl⟩, a3, fun y hy => (a4 hy).1⟩
  have hc : S.Countable := countable_range _
  have ho : MeasurableEmbedding (Subtype.val : O → ℂ) := MeasurableEmbedding.subtype_coe hO.measurableSet
  have hb : (inferInstance : MeasurableSpace O) = MeasurableSpace.generateFrom (S ∪ {∅}) := by
    have e1 : (inferInstance : MeasurableSpace O) = MeasurableSpace.generateFrom S :=
      (BorelSpace.measurable_eq (α := O)).trans hS.borel_eq_generateFrom
    rw [e1]
    refine le_antisymm (MeasurableSpace.generateFrom_mono subset_union_left) (MeasurableSpace.generateFrom_le ?_)
    rintro s (hs | hs)
    · exact MeasurableSpace.measurableSet_generateFrom hs
    · rw [mem_singleton_iff.1 hs]; exact MeasurableSpace.measurableSet_empty _
  have hcov : ⋃₀ S = univ := hS.sUnion_eq
  have key : M₁.comap (Subtype.val : O → ℂ) = M₂.comap Subtype.val := by
    refine Measure.ext_of_generateFrom_of_cover_subset (S := S ∪ {∅}) (T := S) hb ?_ subset_union_left hc hcov ?_ ?_
    · rintro s (⟨c, rfl⟩ | hs) t (⟨c', rfl⟩ | ht) hst
      · left
        obtain ⟨y, hy1, hy2⟩ := hst
        refine ⟨⟨(max c.1.1 c'.1.1, min c.1.2.1 c'.1.2.1, max c.1.2.2.1 c'.1.2.2.1, min c.1.2.2.2 c'.1.2.2.2), ?_, ?_, ?_⟩, ?_⟩
        · push_cast; exact lt_max_of_lt_left c.2.1
        · push_cast
          have a1 := hy1.2.2.2; have a2 := hy2.2.2.2
          exact max_lt (lt_min (a1.1.trans a1.2) (a1.1.trans a2.2)) (lt_min (a2.1.trans a1.2) (a2.1.trans a2.2))
        · push_cast; rw [← dbox_inter]; exact c.2.2.2.mono_left inter_subset_left
        · push_cast; rw [← dbox_inter, preimage_inter]
      · rw [mem_singleton_iff.1 ht, inter_empty] at hst; exact absurd hst Set.not_nonempty_empty
      · rw [mem_singleton_iff.1 hs, empty_inter] at hst; exact absurd hst Set.not_nonempty_empty
      · rw [mem_singleton_iff.1 hs, empty_inter] at hst; exact absurd hst Set.not_nonempty_empty
    · rintro s ⟨c, rfl⟩
      rw [ho.comap_apply]; exact measure_ne_top _ _
    · rintro s (⟨c, rfl⟩ | hs)
      · rw [ho.comap_apply, ho.comap_apply, Subtype.image_preimage_coe]
        have : O ∩ dbox c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 = dbox c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 :=
          inter_eq_right.2 fun y hy => ⟨dbox_ball hy, fun k => Set.disjoint_left.1 c.2.2.2 hy k⟩
        rw [this]; exact h _ _ _ _ c.2.1 c.2.2.1 c.2.2.2
      · rw [mem_singleton_iff.1 hs, measure_empty, measure_empty]
  have h1 := congrArg (fun M : Measure O => M (Subtype.val ⁻¹' E)) key
  rw [ho.comap_apply, ho.comap_apply, Subtype.image_preimage_coe, inter_eq_right.2 hEK] at h1
  exact h1

end CriticalFK.P472
