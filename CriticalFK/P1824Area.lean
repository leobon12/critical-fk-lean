import CriticalFK.P1473Side
import CriticalFK.P1822Side
import CriticalFK.P495SidesTopology

/-! P1824: the limit cell of a positive node is the closed side of a loop, and the node has the area of this side
(`nodeHasSide`). The side is the one of `P1473.core_open`. Its area: the flags in the finite cells give one inequality, the flags
outside of them the other one. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1824
open I01 S03 S08 ST3 P84 P1587 P1761
open P1822 (Node limitCell)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The core of a positive node is the closure of a side of a loop (proof of `P1473.core_open`, with the side kept). -/
theorem core_side (H : Sound x ω) {a : S12.Address} (ha : Node (x.primary.limit ω).tree a) :
    ∃ (o : Occurrence (x.sphere ω).1.1.2) (b : Bool), rawCore (surfaceInput x ω) a = closure (sideDomain (occurrenceLoop o) b) := by
  obtain ⟨h1, h2, v, hv, hv2⟩ := ha
  obtain ⟨-, -, -, ⟨η, hη1, hη2'⟩, -⟩ := H.spatial
  have hη2 := fun ε (hε : ε > 0) => (hη2' ε hε).mono fun j ⟨A', B', e, h3, h4, _⟩ =>
    (⟨A', B', e, fun i => (h3 i).1, h4⟩ : ∃ (A : Set (S09.SourceLoop (x.finiteMarked j ω).1))
      (B : Set (Occurrence (x.sphere ω).1.1.2)) (e : A ≃ B),
      (∀ i : A, dLoop (loopOf (η j i.val)) (occurrenceLoop (e i).val) < ε) ∧ ∀ i, i ∉ A → (loopOf (η j i)).diameter ≤ ε)
  obtain ⟨i, -, B, -⟩ := ring_barrier H hη1 hη2 h1 h2 hv hv2 fun j => (markedLoop (x.primary.finite j ω)).loop
  have hKc : IsClosed (rawCore (surfaceInput x ω) a) := isClosed_iInter fun _ => isClosed_closure
  have hmass := core_mass H.fine H.spatial H.upper (fun a => isClosed_iInter fun _ => isClosed_closure) a
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  rcases loop_limits (y := (x.sphere ω).1) (η := η) hη2 i V hV with h | ⟨o, ho⟩
  · refine absurd h (barrier_big B hV fun hsub => hmass.ne' ?_)
    rcases hsub.eq_empty_or_singleton with e | ⟨z, e⟩
    · rw [e]; exact measure_empty
    · rw [e]; exact H.sphere.no_atoms z
  · obtain ⟨⟨hs, hi⟩, h0⟩ := H.sphere.loops o
    obtain ⟨b, hb⟩ := barrier_side B hV hs hi ho hKc (fun hsub => hmass.ne' (measure_mono_null hsub h0))
      (fun y hy => far_of_upper (H.upper a) hy) (fun y ε hε => by
        filter_upwards [H.fine.full a] with j ⟨c, hc, _⟩
        obtain ⟨q, rfl⟩ := (x.primary.placement ω j).surjective y
        obtain ⟨t, ht⟩ := flags_cover _ q
        refine ⟨_, ?_, by rwa [dist_self]⟩
        by_cases h : range (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t) ⊆ c.disk.cell
        · left
          show _ ∈ finitePrimaryCell x.primary ω j a
          unfold finitePrimaryCell; rw [hc]
          exact mem_image_of_mem _ (h ht)
        · right
          exact mem_image_of_mem _ (mem_iUnion₂.2 ⟨t, ⟨c, hc, h⟩, ht⟩))
    exact ⟨o, b, hb⟩

/-- Sets which contain at least the share r of the flags leave a limit of area at least r. -/
theorem mass_flags (hsp : x.SpatialComparison ω) {K : Set ST3.Sphere} (hK : IsClosed K) {W : ℕ → Set ST3.Sphere}
    (hWK : spatialUpperLimit W ⊆ K) {L : ∀ j, Finset (ST1.Flag (ST4.size (x.primary.finite j ω).1))}
    (hL : ∀ᶠ j in atTop, ∀ t ∈ L j, ∀ p, x.primary.placement ω j
      (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t p) ∈ W j) {r : ℝ}
    (hr : Tendsto (fun j => ((L j).card : ℝ) / (4 * (((x.primary.finite j ω).1 : ℝ) + 1))) atTop (𝓝 r)) :
    ENNReal.ofReal r ≤ ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) K := by
  obtain ⟨-, -, hw, -⟩ := hsp
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', hc1, hc2⟩ := exists_between hc
  refine hc1.trans_le (mass_stays hw (fun j => ?_) (by simp) hK hWK ?_)
  · show ((ST1.area (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val).map (x.primary.placement ω j)) univ = 1
    rw [Measure.map_apply (x.primary.placement ω j).continuous.measurable MeasurableSet.univ, preimage_univ]
    exact measure_univ
  filter_upwards [hL, ((ENNReal.continuous_ofReal.tendsto r).comp hr).eventually (lt_mem_nhds hc2)] with j h1 h2
  let S : Set ST1.Sphere := ⋃ t ∈ L j, x.primary.placement ω j ''
    range (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t)
  have hmeas : MeasurableSet S := (L j).measurableSet_biUnion fun t _ =>
    (((flag_closed _ t).isCompact).image (x.primary.placement ω j).continuous).isClosed.measurableSet
  have hSW : S ⊆ W j := by
    refine iUnion₂_subset fun t ht => ?_
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact h1 t ht p
  have h5 : (4 * ((ST4.size (x.primary.finite j ω).1 : ℕ+) : ℝ≥0∞))⁻¹ * (L j).card ≤
      S09.placedArea (x.finiteMarked j ω).1 (x.primary.placement ω j) (W j) := by
    refine le_trans ?_ (measure_mono hSW)
    show _ ≤ ((ST1.area (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val).map (x.primary.placement ω j)) S
    rw [Measure.map_apply (x.primary.placement ω j).continuous.measurable hmeas]
    exact P1702.area_many _ ((x.primary.placement ω j).continuous.measurable hmeas) _ fun t ht p =>
      mem_iUnion₂.2 ⟨t, ht, mem_image_of_mem _ ⟨p, rfl⟩⟩
  refine h2.le.trans (le_trans (le_of_eq ?_) h5)
  simp only [Function.comp_apply]
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  congr 2
  rw [ENNReal.ofReal_mul (by norm_num)]
  congr 1
  · simp
  · rw [show (((x.primary.finite j ω).1 : ℝ) + 1) = (((x.primary.finite j ω).1 + 1 : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast]
    rfl

/-- The share of the flags of a caller tends to its area over the total area. -/
theorem share (H : Sound x ω) (a : S12.Address) :
    Tendsto (fun j => ((P1160.flags (x.primary.finite j ω) a).card : ℝ) / (4 * (((x.primary.finite j ω).1 : ℝ) + 1))) atTop
      (𝓝 ((P1160.area (x.primary.limit ω) a).toReal / Real.exp (2 * x.height ω))) := by
  obtain ⟨-, -, -, -, -, -, -, hunit⟩ := H.spatial
  have h1 := (ENNReal.tendsto_toReal (H.fine.good a).area_top).comp (P1160.area_tendsto H.fine.base H.fine.good a)
  refine (h1.div hunit (Real.exp_pos _).ne').congr' ?_
  filter_upwards [hunit.eventually (lt_mem_nhds (Real.exp_pos _))] with j h2
  have hu := P594.pairAreaUnit_nonneg (x.primary.scale j)
  have hu0 : pairAreaUnit (x.primary.scale j) ≠ 0 := fun h => by rw [h, zero_mul] at h2; exact lt_irrefl _ h2
  rw [P1160.flags_card, Pi.div_apply, Function.comp_apply]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have h3 : ((x.primary.finite j ω).1 : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **The area of the side is the area of the node.** -/
theorem side_area (H : Sound x ω) {a : S12.Address} (ha : Node (x.primary.limit ω).tree a) {o : Occurrence (x.sphere ω).1.1.2}
    {b : Bool} (hb : rawCore (surfaceInput x ω) a = closure (sideDomain (occurrenceLoop o) b)) :
    ENNReal.ofReal (Real.exp (2 * x.height ω)) * ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) (sideDomain (occurrenceLoop o) b) =
      P1822.nodeArea (x.primary.limit ω).tree a := by
  obtain ⟨h1, h2, v, hv, hv2⟩ := ha
  obtain ⟨⟨hs, hi⟩, h0⟩ := H.sphere.loops o
  have hopen := P495.sideDomain_open hs hi b
  set μ := ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere)
  set U := sideDomain (occurrenceLoop o) b
  set A := P1160.area (x.primary.limit ω) a with hA
  have hAt : A ≠ ⊤ := (H.fine.good a).area_top
  have hE := Real.exp_pos (2 * x.height ω)
  set E := Real.exp (2 * x.height ω)
  have eA : P1822.nodeArea (x.primary.limit ω).tree a = A := by
    rw [hA]; unfold P1160.area P1160.val P1822.nodeArea; rw [hv]; rfl
  have hsh := share H a
  have low : ENNReal.ofReal (A.toReal / E) ≤ μ U := by
    have hcl : IsClosed (rawCore (surfaceInput x ω) a) := isClosed_iInter fun _ => isClosed_closure
    refine (mass_flags H.spatial hcl (H.upper a) ?_ hsh).trans ?_
    · filter_upwards [H.fine.full a] with j ⟨d, hd, _⟩ t ht p
      unfold finitePrimaryCell; rw [hd]
      exact mem_image_of_mem _ (P1702.flag_cell hd ht p)
    · rw [hb, P495.sideDomain_closure hs hi b]
      exact (measure_union_le _ _).trans (by rw [h0, add_zero])
  have up : ENNReal.ofReal (1 - A.toReal / E) ≤ μ Uᶜ := by
    refine mass_flags H.spatial hopen.isClosed_compl
      (W := fun j => x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a)
      (L := fun j => (P1160.flags (x.primary.finite j ω) a)ᶜ) ?_ ?_ ?_
    · have h3 := outside_at H.fine H.bit H.fill H.labels H.spatial H.sphere H.central h1 h2 hv hv2
      intro z hz hzU
      refine disjoint_left.1 h3 (interior_mono ?_ (hopen.interior_eq.symm ▸ hzU)) hz
      rw [hb]; exact subset_closure
    · filter_upwards [H.fine.full a] with j ⟨d, hd, _⟩ t ht p
      refine mem_image_of_mem _ (mem_iUnion₂.2 ⟨t, ⟨d, hd, fun h => Finset.mem_compl.1 ht ?_⟩, mem_range_self p⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, d, hd,
        (P872.exact_caller (x.primary.finite j ω) a hd).good.centre_iff (h (mem_range_self _))⟩
    · refine (tendsto_const_nhds.sub hsh).congr fun j => ?_
      have hN : (Fintype.card (ST1.Flag (ST4.size (x.primary.finite j ω).1)) : ℝ) = 4 * (((x.primary.finite j ω).1 : ℝ) + 1) := by
        rw [P84.flag_card]; simp [ST4.size]
      have hne : (4 * (((x.primary.finite j ω).1 : ℝ) + 1)) ≠ 0 := by positivity
      rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), hN, sub_div, div_self hne]
  have hU : μ U = ENNReal.ofReal (A.toReal / E) := by
    refine le_antisymm ?_ low
    have h4 : μ U + μ Uᶜ = 1 := by
      rw [measure_add_measure_compl hopen.measurableSet]; exact measure_univ
    have hq : 0 ≤ A.toReal / E := by positivity
    have h5 : μ U + ENNReal.ofReal (1 - A.toReal / E) ≤ 1 := (add_le_add_right up _).trans h4.le
    have h6 : 1 ≤ ENNReal.ofReal (A.toReal / E) + ENNReal.ofReal (1 - A.toReal / E) := by
      refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
      rw [add_sub_cancel, ENNReal.ofReal_one]
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (h5.trans h6)
  rw [hU, ← ENNReal.ofReal_mul hE.le, mul_div_cancel₀ _ hE.ne', ENNReal.ofReal_toReal hAt, eA]

/-- **`P1822.NodeHasSide`**, which is `P1822.Gap4`. -/
theorem nodeHasSide (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1)
    (h9 : CriticalFK.S08.P5_9) : P1822.NodeHasSide := by
  intro κ Ω _ x hx
  filter_upwards [P1473.sound_ae h1 h3 hC h9 hx] with ω H e he
  obtain ⟨o, b, hb⟩ := core_side H he
  exact ⟨o, b, by rw [P1473.limit_core H e]; exact hb, side_area H he hb⟩

end CriticalFK.P1824
#print axioms CriticalFK.P1824.nodeHasSide
