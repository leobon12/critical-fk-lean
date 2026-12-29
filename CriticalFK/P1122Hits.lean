import CriticalFK.P1122Fill
import CriticalFK.P201Stage

/-! P1122: the spherical cells of a random plane window have measurable
hitting events; so have their closures, complements and boundaries. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N11_4.ChoiceMeas
open LQGMetric (UMeasurableSet)
open scoped Classical
namespace CriticalFK.P1122
open S10 ST3

local instance : MeasurableSpace (Compacts Sphere) := borel _
local instance : BorelSpace (Compacts Sphere) := ⟨rfl⟩

theorem measurableSet_far : MeasurableSet {W : Window | Far W} := by
  have he : {W : Window | Far W} =
      ⋃ n : ℕ, {W : Window | ({w : ℂ | (n : ℝ) < ‖w‖} \ points W).Nonempty}ᶜ := by
    ext W
    simp only [Far, mem_ofPred_eq, mem_iUnion, mem_compl_iff, sdiff_nonempty, not_not]
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (P202.meas_miss_window (isOpen_lt continuous_const continuous_norm)).compl

variable {α : Type*} [MeasurableSpace α] {W V : α → Window}

theorem fill_hit (U : Window) {O : Set Sph} (hO : IsOpen O) :
    (fill U ∩ O).Nonempty ↔ (pt ⁻¹' O ∩ points U).Nonempty := by
  constructor
  · rintro ⟨x, hx, hxO⟩
    obtain ⟨_, hyO, z, hz, rfl⟩ := mem_closure_iff.1 (fill_subset_closure U hx) O hO hxO
    exact ⟨z, hyO, hz⟩
  · rintro ⟨z, hzO, hz⟩
    exact ⟨pt z, pt_mem_fill.2 hz, hzO⟩

theorem hits_closure (hW : Measurable W) : Hits fun x => closure (fill (W x)) := by
  intro O hO
  simp only [closure_inter_open_nonempty_iff hO, fill_hit _ hO]
  exact hW (P202.meas_hit_window (hO.preimage OnePoint.continuous_coe))

theorem hits_compl (hW : Measurable W) : Hits fun x => (fill (W x))ᶜ := by
  intro O hO
  have he : {x | ((fill (W x))ᶜ ∩ O).Nonempty} =
      W ⁻¹' {U | (pt ⁻¹' O \ points U).Nonempty} ∪
        ({_x | pole ∈ O} ∩ (W ⁻¹' {U | Far U})ᶜ) := by
    ext x
    constructor
    · rintro ⟨y, hy, hyO⟩
      cases y using OnePoint.rec with
      | infty => exact Or.inr ⟨hyO, fun h => hy (pole_mem_fill.2 h)⟩
      | coe z => exact Or.inl ⟨z, hyO, fun h => hy (pt_mem_fill.2 h)⟩
    · rintro (⟨z, hzO, hz⟩ | ⟨hp, hf⟩)
      · exact ⟨pt z, fun h => hz (pt_mem_fill.1 h), hzO⟩
      · exact ⟨pole, fun h => hf (pole_mem_fill.1 h), hp⟩
  rw [he]
  exact (hW (P202.meas_miss_window (hO.preimage OnePoint.continuous_coe))).union
    ((MeasurableSet.const _).inter (hW measurableSet_far).compl)

theorem hits_rim (hW : Measurable W) : Hits fun x => frontier (fill (W x)) := by
  have h := (hits_closure hW).inter (hits_compl hW) (fun _ => isClosed_closure)
    (fun _ => (isOpen_fill _).isClosed_compl)
  have he : (fun x => frontier (fill (W x))) =
      fun x => closure (fill (W x)) ∩ (fill (W x))ᶜ := by
    funext x
    rw [(isOpen_fill _).frontier_eq]; rfl
  rw [he]; exact h

theorem measurable_rim (hW : Measurable W) : Measurable fun x => rim (W x) :=
  P38.measurable_compacts_of_hits (hits_rim hW)

theorem umeas_jordanTrace (hW : Measurable W) :
    UMeasurableSet {x | P38.JordanTrace (rim (W x))} :=
  P38.null_jordanTrace.preimage (measurable_rim hW)

theorem measurableSet_inside (hV : Measurable V) (hW : Measurable W) :
    MeasurableSet {x | closure (fill (V x)) ⊆ fill (W x)} := by
  have h := measurableSet_disjoint (hits_closure hV) (hits_compl hW)
    (fun _ => isClosed_closure) (fun _ => (isOpen_fill _).isClosed_compl)
  simpa only [disjoint_compl_right_iff_subset] using h

theorem measurableSet_apart (hV : Measurable V) (hW : Measurable W) :
    MeasurableSet {x | Disjoint (closure (fill (V x))) (closure (fill (W x)))} :=
  measurableSet_disjoint (hits_closure hV) (hits_closure hW)
    (fun _ => isClosed_closure) (fun _ => isClosed_closure)

/-- Diameters are observable from the hitting events of open sets. -/
theorem measurable_diam {F : α → Set Sph} (hF : Hits F) :
    Measurable fun x => Metric.diam (F x) := by
  refine measurable_of_Ioi fun r => ?_
  by_cases hr : r < 0
  · convert MeasurableSet.univ using 1
    exact eq_univ_of_forall fun x => hr.trans_le Metric.diam_nonneg
  have hr := not_lt.1 hr
  have hc := countable_countableBasis Sph
  have he : (fun x => Metric.diam (F x)) ⁻¹' Ioi r =
      ⋃ B ∈ countableBasis Sph, ⋃ C ∈ countableBasis Sph,
        ({_x | ∀ y ∈ B, ∀ z ∈ C, r < dist y z} ∩
          ({x | (F x ∩ B).Nonempty} ∩ {x | (F x ∩ C).Nonempty})) := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hx
      by_contra hn
      refine not_le.2 (show r < Metric.diam (F x) from hx)
        (Metric.diam_le_of_forall_dist_le hr fun y hy z hz => ?_)
      by_contra hd
      have ho : IsOpen {p : Sph × Sph | r < dist p.1 p.2} :=
        isOpen_lt continuous_const continuous_dist
      obtain ⟨u, v, hu, hv, hyu, hzv, huv⟩ := isOpen_prod_iff.1 ho y z (not_le.1 hd)
      obtain ⟨B, hB, hyB, hBu⟩ := (isBasis_countableBasis Sph).exists_subset_of_mem_open hyu hu
      obtain ⟨C, hC, hzC, hCv⟩ := (isBasis_countableBasis Sph).exists_subset_of_mem_open hzv hv
      exact hn ⟨B, hB, C, hC, fun a ha b hb => huv (mk_mem_prod (hBu ha) (hCv hb)),
        ⟨y, hy, hyB⟩, ⟨z, hz, hzC⟩⟩
    · rintro ⟨B, -, C, -, hd, ⟨y, hy, hyB⟩, ⟨z, hz, hzC⟩⟩
      exact (hd y hyB z hzC).trans_le
        (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hy hz)
  rw [he]
  exact .biUnion hc fun B hB => .biUnion hc fun C hC => (MeasurableSet.const _).inter
    ((hF B (isOpen_of_mem_countableBasis hB)).inter
      (hF C (isOpen_of_mem_countableBasis hC)))

theorem measurable_diam_rim (hW : Measurable W) :
    Measurable fun x => Metric.diam (frontier (fill (W x))) :=
  measurable_diam (hits_rim hW)

theorem measurable_diam_fill (hW : Measurable W) :
    Measurable fun x => Metric.diam (fill (W x)) := by
  simpa only [Metric.diam_closure] using measurable_diam (hits_closure hW)

variable {ι : Type*} [Countable ι] {F : α → ι → Window} {act : α → ι → Prop}

/-- Density of countably many random cells in another one. -/
theorem measurableSet_dense (hW : Measurable W) (hF : ∀ i, Measurable fun x => F x i)
    (ha : ∀ i, MeasurableSet {x | act x i}) :
    MeasurableSet {x | fill (W x) ⊆ closure (⋃ i, ⋃ (_ : act x i), fill (F x i))} := by
  have he : {x | fill (W x) ⊆ closure (⋃ i, ⋃ (_ : act x i), fill (F x i))} =
      ⋂ B ∈ countableBasis Sph, ({x | (closure (fill (W x)) ∩ B).Nonempty}ᶜ ∪
        ⋃ i, ({x | act x i} ∩ {x | (closure (fill (F x i)) ∩ B).Nonempty})) := by
    ext x
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_iUnion]
    constructor
    · intro h B hB
      have ho := isOpen_of_mem_countableBasis hB
      by_cases hn : (closure (fill (W x)) ∩ B).Nonempty
      · right
        obtain ⟨y, hy, hyB⟩ := (closure_inter_open_nonempty_iff ho).1 hn
        obtain ⟨z, hzB, hz⟩ := mem_closure_iff.1 (h hy) B ho hyB
        obtain ⟨i, hz⟩ := mem_iUnion.1 hz
        obtain ⟨hi, hz⟩ := mem_iUnion.1 hz
        exact ⟨i, hi, z, subset_closure hz, hzB⟩
      · exact Or.inl hn
    · intro h y hy
      refine mem_closure_iff.2 fun O hO hyO => ?_
      obtain ⟨B, hB, hyB, hBO⟩ := (isBasis_countableBasis Sph).exists_subset_of_mem_open hyO hO
      obtain ⟨i, hi, hn⟩ := (h B hB).resolve_left
        (not_not.2 ⟨y, subset_closure hy, hyB⟩)
      obtain ⟨z, hz, hzB⟩ :=
        (closure_inter_open_nonempty_iff (isOpen_of_mem_countableBasis hB)).1 hn
      exact ⟨z, hBO hzB, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, hz⟩⟩⟩
  rw [he]
  refine .biInter (countable_countableBasis Sph) fun B hB => ?_
  have ho := isOpen_of_mem_countableBasis hB
  exact (hits_closure hW B ho).compl.union
    (.iUnion fun i => (ha i).inter (hits_closure (hF i) B ho))

/-- The remaining plane area is a measurable function. -/
theorem measurableSet_null (hW : Measurable W) (hF : ∀ i, Measurable fun x => F x i)
    (ha : ∀ i, MeasurableSet {x | act x i}) :
    MeasurableSet {x | volume (pt ⁻¹' (fill (W x) \
      ⋃ i, ⋃ (_ : act x i), fill (F x i))) = 0} := by
  have h0 : MeasurableSet {q : Window × ℂ | q.2 ∈ q.1} :=
    P201.meas_mem3 measurable_fst measurable_snd
  have hm : MeasurableSet ({p : α × ℂ | p.2 ∈ W p.1} \
      ⋃ i, ({p : α × ℂ | act p.1 i} ∩ {p : α × ℂ | p.2 ∈ F p.1 i})) :=
    (((hW.comp measurable_fst).prodMk measurable_snd) h0).diff
      (.iUnion fun i => (measurable_fst (ha i)).inter
        ((((hF i).comp measurable_fst).prodMk measurable_snd) h0))
  have hv := measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) hm
  convert hv (measurableSet_singleton 0) using 1
  ext x
  have hs : pt ⁻¹' (fill (W x) \ ⋃ i, ⋃ (_ : act x i), fill (F x i)) =
      Prod.mk x ⁻¹' ({p : α × ℂ | p.2 ∈ W p.1} \
        ⋃ i, ({p : α × ℂ | act p.1 i} ∩ {p : α × ℂ | p.2 ∈ F p.1 i})) := by
    ext z
    simp only [mem_preimage, Set.mem_sdiff, mem_iUnion, pt_mem_fill, mem_inter_iff,
      mem_ofPred_eq, exists_prop]
    rfl
  rw [mem_ofPred_eq, hs]
  rfl

#print axioms umeas_jordanTrace
#print axioms measurable_diam
#print axioms measurableSet_null
end CriticalFK.P1122
