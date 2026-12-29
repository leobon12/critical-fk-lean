import CriticalFK.P472Trans
import CriticalFK.P228Circle
import CriticalFK.P231DiskTest

/-! P472, part 2b: the boundary measure of a critical surface in a generic chart is the image of the one in its own chart. A surface which is
good in almost every chart and whose own length is not zero is good in its own chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal

namespace CriticalFK.P472
open S04 P291
open P88 (moved act autM autI GoodLen)
open P104 (LM)

theorem LM_circle (k : HField) : LM 2 k boundaryCircleᶜ = 0 := by
  unfold LM
  rw [Measure.map_apply P91.measurable_bd P91.measurableSet_circle.compl]
  exact measure_mono_null (t := ∅) (fun x hx => hx (P91.bd_mem x)) measure_empty

/-- No atoms, from two generic charts. -/
theorem atoms_of {k : HField} (hk : cr k ≠ 0) (H : ∀ᵐ g ∂automorphismLaw, CG (U := hWin) {0}ᶜ (moved 2 g k) ∧ ∀ x, cr (moved 2 g k) {x} = 0)
    (z : ℂ) : LM 2 k {z} = 0 := by
  have hP : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  by_cases hz : ‖z‖ = 1
  swap
  · refine measure_mono_null (t := boundaryCircleᶜ) (fun x hx => ?_) (LM_circle k)
    rw [mem_singleton_iff.1 hx]; exact hz
  by_cases h2 : z ∈ ({1, -1} : Set ℂ)
  · exact measure_mono_null (singleton_subset_iff.2 h2) (LM_two k)
  obtain ⟨g, ⟨g1, g2⟩, g3, g4⟩ := (H.and ((generic (a := 1) norm_one hz).and (generic (a := -1) (by simp) hz))).exists
  rw [aut_transport hk g1 (T := {z}) (by
    rintro x hx
    rw [mem_singleton_iff.1 hx]
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h2
    exact ⟨hz, by simp only [mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨h2.1, h2.2, g3.symm, g4.symm⟩⟩), image_singleton]
  exact LM_point g2 _

theorem aut_measure {k : HField} (hk : cr k ≠ 0) (ha : ∀ z, LM 2 k {z} = 0) {g : DiskAut} (hg : CG (U := hWin) {0}ᶜ (moved 2 g k))
    (hb : ∀ x, cr (moved 2 g k) {x} = 0) : LM 2 (moved 2 g k) = (LM 2 k).map (autMap (autI g)) := by
  let F : Set ℂ := {1, -1, autMap g 1, autMap g (-1)}
  have hF : F.Finite := Set.toFinite _
  let Y : Set ℂ := {x | ‖x‖ = 1} \ F
  have hz : LM 2 k F = 0 := by
    rw [← biUnion_of_singleton F]; exact (measure_biUnion_null_iff hF.countable).2 fun z _ => ha z
  ext T hT
  rw [Measure.map_apply (P88.measurable_autMap _) hT]
  let T' : Set ℂ := autMap (autI g) ⁻¹' T ∩ Y
  have e1 : LM 2 k (autMap (autI g) ⁻¹' T) = LM 2 k T' := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    refine (measure_mono (t := T' ∪ (boundaryCircleᶜ ∪ F)) fun x hx => ?_).trans
      ((measure_union_le _ _).trans (by rw [measure_union_null (LM_circle k) hz, add_zero]))
    by_cases h1 : ‖x‖ = 1
    · by_cases h2 : x ∈ F
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨hx, h1, h2⟩
    · exact Or.inr (Or.inl h1)
  rw [e1, aut_transport hk hg (T := T') (fun x hx => hx.2)]
  let F' : Set ℂ := autMap (autI g) '' F
  have hz' : LM 2 (moved 2 g k) F' = 0 := LM_fin hb (hF.image _)
  refine le_antisymm ?_ (measure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.1))
  refine (measure_mono (t := autMap (autI g) '' T' ∪ (boundaryCircleᶜ ∪ F')) fun w hw => ?_).trans
    ((measure_union_le _ _).trans (by rw [measure_union_null (LM_circle _) hz', add_zero]))
  by_cases h1 : ‖w‖ = 1
  · have e : autMap (autI g) (autMap g w) = w := P88.autI_autMap g h1.le
    by_cases h2 : autMap g w ∈ F
    · exact Or.inr (Or.inr ⟨_, h2, e⟩)
    · exact Or.inl ⟨autMap g w, ⟨by show autMap (autI g) (autMap g w) ∈ T; rw [e]; exact hw, P88.autMap_circle g h1, h2⟩, e⟩
  · exact Or.inr (Or.inl h1)

/-- A good critical surface, seen from almost every chart. -/
def Surf5 (k : HField) : Prop := ∃ s, 0 < s ∧ ∀ᵐ g ∂automorphismLaw, CG (U := hWin) {0}ᶜ (moved 2 g k) ∧ GoodLen 2 s (moved 2 g k)

theorem GoodLen.atom {k : HField} {s : ℝ} (hs : 0 < s) (h : GoodLen 2 s k) (x : ℝ) : cr k {x} = 0 := by
  have h1 := h.2.1 x
  rw [half_eq, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h1
  refine h1.resolve_left fun h0 => (ENNReal.ofReal_pos.2 hs).ne ?_
  rw [← h.1, half_eq, h0, zero_smul]; rfl

theorem finite_LM {k : HField} {s : ℝ} (h : CircleLength (LM 2 k) s) : (finiteVersion (LM 2 k) : Measure ℂ) = LM 2 k := by
  have := P91.CircleLength.finite h
  exact P91.finiteVersion_coe _

/-- The circle form of a good length. -/
theorem good_circle {k : HField} {s : ℝ} (ha : ∀ x, cr k {x} = 0) (H : GoodLen 2 s k) : CircleLength (LM 2 k) s := by
  refine ⟨LM_circle k, ?_, LM_point ha, fun O hO hne => ?_⟩
  · unfold LM
    rw [Measure.map_apply P91.measurable_bd MeasurableSet.univ, preimage_univ, H.1]
  · have h1 : LM 2 k O = halfLength 2 k {x : ℝ | S04.cayley x ∈ O} := by
      rw [LM_apply, half_eq, Measure.smul_apply, smul_eq_mul]
    rw [h1]
    refine H.2.2 _ (hO.preimage P91.continuous_cayley) ?_
    obtain ⟨w, hwO, hw⟩ := hne
    by_cases h : w = 1
    · -- points near `1` on the circle
      subst h
      have ht : Tendsto (fun x : ℝ => S04.cayley x) atTop (𝓝 1) := by
        have e : (fun x : ℝ => S04.cayley x) = fun x : ℝ => 1 - 2 * Complex.I / ((x : ℂ) + Complex.I) := by
          funext x; rw [P91.cayley_eq]
        rw [e]
        have h2 : Tendsto (fun x : ℝ => 2 * Complex.I / ((x : ℂ) + Complex.I)) atTop (𝓝 0) := by
          have h3 : Tendsto (fun x : ℝ => 2 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
          refine squeeze_zero_norm' ?_ h3
          filter_upwards [eventually_gt_atTop 0] with x hx
          rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
          refine div_le_div_of_nonneg_left zero_le_two hx ?_
          have := Complex.re_le_norm ((x : ℂ) + Complex.I)
          simpa using this
        simpa using tendsto_const_nhds.sub h2
      exact (ht.eventually (hO.mem_nhds hwO)).exists
    · refine ⟨(uncayley w).re, ?_⟩
      show S04.cayley (((uncayley w).re : ℝ) : ℂ) ∈ O
      rw [P114.uncayley_circle hw h, P88.cayley_uncayley h]; exact hwO

theorem good_iff {k : HField} {s : ℝ} (hs : 0 < s) : GoodLen 2 s k ↔ CircleLength (LM 2 k) s :=
  ⟨fun h => good_circle (GoodLen.atom hs h) h, fun h => P88.good_len le_rfl hs (by rw [show (halfLength 2 k).map P91.bd = LM 2 k from rfl, finite_LM h]; exact h)⟩

theorem CircleLength.aut {ν : Measure ℂ} {s : ℝ} (h : CircleLength ν s) (g : DiskAut) : CircleLength (ν.map (autMap g)) s := by
  have h1 := (P228.circleGood_of_length h).map_aut g
  refine ⟨h1.1, ?_, h1.2.1, h1.2.2⟩
  rw [Measure.map_apply (P88.measurable_autMap g) MeasurableSet.univ, preimage_univ, h.2.1]

/-- **From the generic charts to the own chart.** -/
theorem Surf5.good {k : HField} (H : Surf5 k) (hk : cr k ≠ 0) : Good4 k := by
  have hP : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  obtain ⟨s, hs, h⟩ := H
  have h1 : ∀ᵐ g ∂automorphismLaw, CG (U := hWin) {0}ᶜ (moved 2 g k) ∧ ∀ x, cr (moved 2 g k) {x} = 0 :=
    h.mono fun g hg => ⟨hg.1, GoodLen.atom hs hg.2⟩
  have ha := atoms_of hk h1
  refine ⟨⟨s, hs, ?_⟩, h1⟩
  obtain ⟨g, ⟨g1, g2⟩, -, g3⟩ := (h.and h1).exists
  have e := aut_measure hk ha g1 g3
  have h2 := (good_iff hs).1 g2
  have hae : ∀ᵐ z ∂LM 2 k, ‖z‖ ≤ 1 := by
    have : ∀ᵐ z ∂LM 2 k, z ∈ boundaryCircle := by rw [ae_iff]; exact LM_circle k
    exact this.mono fun z hz => le_of_eq hz
  have e2 : LM 2 k = (LM 2 (moved 2 g k)).map (autMap g) := by
    rw [e, Measure.map_map (P88.measurable_autMap _) (P88.measurable_autMap _)]
    symm
    exact (Measure.map_congr (hae.mono fun z hz => P88.autMap_autI g hz)).trans Measure.map_id
  rw [good_iff hs, e2]
  exact CircleLength.aut h2 g

theorem Good4.surf {k : HField} (H : Good4 k) : Surf5 k := by
  obtain ⟨s, hs, h⟩ := H.len
  refine ⟨s, hs, H.cg.mono fun g hg => ⟨hg.1, ?_⟩⟩
  rw [good_iff hs, aut_measure H.ne (LM_point H.atom) hg.1 hg.2]
  exact CircleLength.aut ((good_iff hs).1 h) _

end CriticalFK.P472
