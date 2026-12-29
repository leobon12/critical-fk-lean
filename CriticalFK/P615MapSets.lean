import CriticalFK.P615Inner
import CriticalFK.P170Loops

/-! P615, measurability 2: Borel conditions on continuous maps of a compact plane set, and on a loop and such a map. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
namespace CriticalFK.P615
open CriticalFK.S49 LQGMetric.JordanMap InteractingSLE.WangWu
open ST3 (Loop loopInterior)

instance borelCMap (K : Set ℂ) [CompactSpace K] : MeasurableSpace C(K, ℂ) := borel _
instance borelCMap' (K : Set ℂ) [CompactSpace K] : BorelSpace C(K, ℂ) := ⟨rfl⟩

/-- A map on `K` as a map of the plane. -/
def ext {K : Set ℂ} (b : C(K, ℂ)) (z : ℂ) : ℂ := by
  classical exact if h : z ∈ K then b ⟨z, h⟩ else 0

theorem ext_of {K : Set ℂ} (b : C(K, ℂ)) {z : ℂ} (h : z ∈ K) : ext b z = b ⟨z, h⟩ := by
  simp [ext, h]

theorem ext_continuousOn {K : Set ℂ} (b : C(K, ℂ)) : ContinuousOn (ext b) K := by
  rw [continuousOn_iff_continuous_restrict]
  convert b.continuous using 1
  ext x; exact ext_of b x.2

/-- Restriction as an element of the space. -/
def ofOn {K : Set ℂ} (f : ℂ → ℂ) (h : ContinuousOn f K) : C(K, ℂ) := ⟨K.restrict f, h.domRestrict⟩

theorem ext_ofOn {K : Set ℂ} {f : ℂ → ℂ} (h : ContinuousOn f K) {z : ℂ} (hz : z ∈ K) : ext (ofOn f h) z = f z := by
  rw [ext_of _ hz]; rfl

theorem measurable_ext {K : Set ℂ} [CompactSpace K] (z : ℂ) : Measurable fun b : C(K, ℂ) => ext b z := by
  by_cases h : z ∈ K
  · have : (fun b : C(K, ℂ) => ext b z) = fun b => b ⟨z, h⟩ := funext fun b => ext_of b h
    rw [this]; exact (continuous_eval_const (F := C(K, ℂ)) _).measurable
  · have : (fun b : C(K, ℂ) => ext b z) = fun _ => 0 := funext fun b => by simp [ext, h]
    rw [this]; exact measurable_const

/-- Holomorphic on an open part: a closed condition. -/
theorem isClosed_hol {K O : Set ℂ} [CompactSpace K] (hO : IsOpen O) (hs : O ⊆ K) :
    IsClosed {b : C(K, ℂ) | DifferentiableOn ℂ (ext b) O} := by
  refine isClosed_of_closure_subset fun b hb => ?_
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 hb
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop) (F := fun n => ext (u n)) ?_ (Eventually.of_forall hu) hO
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
  have h1 := ContinuousMap.tendsto_iff_tendstoUniformly.1 hl
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 h1 ε hε] with n hn z hz
  rw [ext_of _ (hs hz), ext_of _ (hs hz)]; exact hn _

/-- Injective: a Borel condition. -/
theorem measurableSet_inj {K : Set ℂ} [CompactSpace K] : MeasurableSet {b : C(K, ℂ) | Function.Injective b} := by
  let D : C(K, ℂ) → C(K × K, ℂ) := fun b => (b.comp ContinuousMap.fst) - (b.comp ContinuousMap.snd)
  have hD : Continuous D := (ContinuousMap.continuous_precomp _).sub (ContinuousMap.continuous_precomp _)
  have hP : ∀ n : ℕ, IsCompact {p : K × K | 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2} := fun n =>
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  have : {b : C(K, ℂ) | Function.Injective b} =
      ⋂ n : ℕ, D ⁻¹' {f | MapsTo f {p : K × K | 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2} {0}ᶜ} := by
    ext b
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    constructor
    · intro h n p hp e
      have h1 : b p.1 = b p.2 := sub_eq_zero.1 e
      have h2 : p.1 = p.2 := h h1
      have h3 : 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2 := hp
      rw [h2, dist_self] at h3
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro h x y e
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact h n (show (x, y) ∈ _ from hn.le) (show b x - b y = 0 from sub_eq_zero.2 e)
  rw [this]
  exact MeasurableSet.iInter fun n => hD.measurable
    (ContinuousMap.isOpen_setOfPred_mapsTo (hP n) isClosed_singleton.isOpen_compl).measurableSet

/-- The image of a closed part lies on the loop. -/
theorem measurableSet_on {K : Set ℂ} [CompactSpace K] (S : Set K) :
    MeasurableSet {x : Loop × C(K, ℂ) | ∀ s ∈ S, pt (x.2 s) ∈ x.1.trace} := by
  obtain ⟨T, hTS, hTc, hT⟩ := TopologicalSpace.IsSeparable.exists_countable_dense_subset (TopologicalSpace.IsSeparable.of_separableSpace S)
  have : {x : Loop × C(K, ℂ) | ∀ s ∈ S, pt (x.2 s) ∈ x.1.trace} = ⋂ s ∈ T, {x | pt (x.2 s) ∈ x.1.trace} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h s hs => h s (hTS hs), fun h s hs => ?_⟩
    have hc : IsClosed {s : K | pt (x.2 s) ∈ x.1.trace} :=
      (P170.trace_isClosed x.1).preimage (OnePoint.continuous_coe.comp x.2.continuous)
    exact closure_minimal (s := T) h hc (hT hs)
  rw [this]
  refine MeasurableSet.biInter hTc fun s _ => ?_
  have hm : Measurable fun x : Loop × C(K, ℂ) => (x.1, pt (x.2 s)) :=
    measurable_fst.prodMk (OnePoint.continuous_coe.measurable.comp
      ((continuous_eval_const (F := C(K, ℂ)) s).measurable.comp measurable_snd))
  exact hm P170.measurableSet_trace

/-- The loop lies in the image of a compact part. -/
theorem measurableSet_in {K : Set ℂ} [CompactSpace K] {S : Set K} (hS : IsCompact S) :
    MeasurableSet {x : Loop × C(K, ℂ) | x.1.trace ⊆ (fun s => pt (x.2 s)) '' S} := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis Sph
  have : {x : Loop × C(K, ℂ) | x.1.trace ⊆ (fun s => pt (x.2 s)) '' S} =
      ⋂ U ∈ B, ({x | MapsTo x.2 S (pt ⁻¹' (closure U))ᶜ}ᶜ ∪ {x | Disjoint x.1.trace (closure U)}) := by
    ext x
    have hC : IsCompact ((fun s => pt (x.2 s)) '' S) := hS.image (OnePoint.continuous_coe.comp x.2.continuous)
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h U _
      by_cases hm : MapsTo x.2 S (pt ⁻¹' (closure U))ᶜ
      · right
        refine disjoint_left.2 fun y hy hyU => ?_
        obtain ⟨s, hs, rfl⟩ := h hy
        exact hm hs hyU
      · exact Or.inl hm
    · intro h y hy
      by_contra hn
      obtain ⟨V, hV, hVo, hcl⟩ : ∃ V, y ∈ V ∧ IsOpen V ∧ closure V ⊆ ((fun s => pt (x.2 s)) '' S)ᶜ := by
        obtain ⟨V, h1, h2, h3⟩ := exists_mem_nhds_isClosed_subset (hC.isClosed.isOpen_compl.mem_nhds hn)
        obtain ⟨W, h4, h5, h6⟩ := _root_.mem_nhds_iff.1 h1
        exact ⟨W, h6, h5, (closure_minimal h4 h2).trans h3⟩
      obtain ⟨U, hU, hyU, hUV⟩ := hB.exists_subset_of_mem_open hV hVo
      rcases h U hU with h1 | h1
      · exact h1 fun s hs h2 => hcl (closure_mono hUV h2) ⟨s, hs, rfl⟩
      · exact disjoint_left.1 h1 hy (subset_closure hyU)
  rw [this]
  refine MeasurableSet.biInter hBc fun U _ => ?_
  have h1 : IsOpen {b : C(K, ℂ) | MapsTo b S (pt ⁻¹' (closure U))ᶜ} :=
    ContinuousMap.isOpen_setOfPred_mapsTo hS (isClosed_closure.preimage OnePoint.continuous_coe).isOpen_compl
  have h2 : IsOpen {L : Loop | Disjoint L.trace (closure U)} := P170.isOpen_miss isClosed_closure.isCompact
  exact ((measurable_snd h1.measurableSet).compl).union (measurable_fst h2.measurableSet)

end CriticalFK.P615
