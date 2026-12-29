import CriticalFK.P1701Loops
import CriticalFK.P1701Area
import CriticalFK.P1701Trace
import CriticalFK.P1637Plan

/-! P1701: `P1637.Gap4` (`P1637.CellsFit`): two pairs of fans with the same tree and the same cells on the sphere fit to the same marked
spheres. Signs, lengths and areas of the cells are read from the tree; the areas agree by `areaSum_eq`; a loop is the boundary of a
positive cell (`address_exists`, `loop_exists`), and this boundary is the frontier of the closed cell (`rim_frontier`). -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1701
open S48 P1637

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem side_address (s : Bool) (a : List ℕ) : P661.sideOf (sideAddress s a) = (s, a) := by cases s <;> cases a <;> rfl

/-- What is used of two pairs with the same tree and the same cells. -/
structure Match (Φ : FanSpace T Z) (q q' : ℝ × (Bool → Z)) (e e' : Bool → S08.SphereClosureMap) : Prop where
  start : Φ.start = none
  good : ∀ s, P913.SampleGood Φ (q.2 s)
  good' : ∀ s, P913.SampleGood Φ (q'.2 s)
  mesh : ∀ s, ∀ ε > 0, {a | ε ≤ diam (Φ.view (q.2 s) a '' closedBall 0 1)}.Finite
  mesh' : ∀ s, ∀ ε > 0, {a | ε ≤ diam (Φ.view (q'.2 s) a '' closedBall 0 1)}.Finite
  weld : Welded Φ q e
  weld' : Welded Φ q' e'
  cells : ∀ s a, shown Φ q e s a = shown Φ q' e' s a
  sign : ∀ s a, Φ.positive (q.2 s) a = Φ.positive (q'.2 s) a
  size : ∀ s a, q.1 * Φ.size (q.2 s) a = q'.1 * Φ.size (q'.2 s) a
  area : ∀ s a, (q.1 * Φ.size (q.2 s) a) ^ 2 * (T.disk (Φ.node (q.2 s) a)).totalArea =
    (q'.1 * Φ.size (q'.2 s) a) ^ 2 * (T.disk (Φ.node (q'.2 s) a)).totalArea

theorem Match.symm {q q' : ℝ × (Bool → Z)} {e e' : Bool → S08.SphereClosureMap} (h : Match Φ q q' e e') : Match Φ q' q e' e :=
  ⟨h.start, h.good', h.good, h.mesh', h.mesh, h.weld', h.weld, fun s a => (h.cells s a).symm, fun s a => (h.sign s a).symm,
    fun s a => (h.size s a).symm, fun s a => (h.area s a).symm⟩

/-- Sign, length and area of every cell are in the tree. -/
theorem tree_facts {q q' : Core Z} (h : ∀ s, P913.SampleGood Φ (q.2.2 s)) (h' : ∀ s, P913.SampleGood Φ (q'.2.2 s))
    (ht : coreTree Φ q = coreTree Φ q') (s : Bool) (a : List ℕ) :
    Φ.positive (q.2.2 s) a = Φ.positive (q'.2.2 s) a ∧ q.2.1 * Φ.size (q.2.2 s) a = q'.2.1 * Φ.size (q'.2.2 s) a ∧
    (q.2.1 * Φ.size (q.2.2 s) a) ^ 2 * (T.disk (Φ.node (q.2.2 s) a)).totalArea =
      (q'.2.1 * Φ.size (q'.2.2 s) a) ^ 2 * (T.disk (Φ.node (q'.2.2 s) a)).totalArea := by
  have h1 : P661.treeLim Φ q (sideAddress s a) = P661.treeLim Φ q' (sideAddress s a) := Sum.inr.inj (congrFun ht (sideAddress s a))
  unfold P661.treeLim at h1
  rw [side_address] at h1
  have p1 : ∀ {z : Z}, P913.SampleGood Φ z → S07.perimeter (Φ.path z a) 0 = 1 := fun hz => (hz.1 a).1.1.2.2.2.2.2.2.2.1
  refine ⟨congrArg (fun v => v.2.1) h1, ?_, ?_⟩
  · have h2 : P661.limPath (Φ.path (q.2.2 s) a) (q.2.1 * Φ.size (q.2.2 s) a) =
        P661.limPath (Φ.path (q'.2.2 s) a) (q'.2.1 * Φ.size (q'.2.2 s) a) := congrArg (fun v => v.2.2.2.2.2.2.1) h1
    have h3 := P661.limPath_start (Φ.path (q.2.2 s) a) (q.2.1 * Φ.size (q.2.2 s) a)
    rw [h2, P661.limPath_start, p1 (h s), p1 (h' s), mul_one, mul_one] at h3
    exact h3.symm
  · have h2 : ENNReal.ofReal ((q.2.1 * Φ.size (q.2.2 s) a) ^ 2 * (T.disk (Φ.node (q.2.2 s) a)).totalArea) =
        ENNReal.ofReal ((q'.2.1 * Φ.size (q'.2.2 s) a) ^ 2 * (T.disk (Φ.node (q'.2.2 s) a)).totalArea) :=
      congrArg (fun v => v.2.2.2.2.2.1) h1
    exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
      (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)).1 h2

section one
variable {q q' : ℝ × (Bool → Z)} {e e' : Bool → S08.SphereClosureMap}

theorem Match.disks (h : Match Φ q q' e e') (s : Bool) : RegularDisk (rootDisk Φ q s) := ((h.good s).1 []).1.1.1

/-- A loop and its trace on the sphere: it is the frontier of a cell. -/
theorem trace_frontier (h : Match Φ q q' e e') (s : Bool) {b : List ℕ} {i : ST3.Occurrence (rootDisk Φ q s).2}
    (hi : Traces Φ (q.2 s) [] b i) :
    S08.closureExtension (e s) '' P39.planeTrace (ST3.occurrenceLoop i) = frontier (shown Φ q e s b) := by
  have hd := h.disks s
  have hp : P39.planeTrace (ST3.occurrenceLoop i) = Φ.view (q.2 s) b '' sphere 0 1 := by
    have h1 : (ST3.occurrenceLoop i).trace = OnePoint.some '' (Φ.view (q.2 s) b '' sphere 0 1) := hi.2.2.1
    exact (congrArg (OnePoint.some ⁻¹' ·) h1).trans (OnePoint.coe_injective.preimage_image _)
  have hb := hd.2.2.2.2.2 i
  have hinf : OnePoint.infty ∉ (ST3.occurrenceLoop i).trace := fun hx => by
    obtain ⟨w, -, hw⟩ := hb hx; exact OnePoint.coe_ne_infty w hw
  have hJ := P39.planeTrace_jordan (hd.2.2.2.2.1.1 i) hinf
  rw [hp] at hJ ⊢
  refine rim_frontier h.start h.disks h.weld s (P654.viewFrom_chart Φ (q.2 s) (geo_of (h.good s)).chart [] b) hJ ?_
  rw [← hp]
  intro w hw
  obtain ⟨v, hv, hvw⟩ := hb hw
  exact OnePoint.coe_injective hvw ▸ hv

/-- The same loop on the sphere, with the same length. -/
def Same (Φ : FanSpace T Z) (q q' : ℝ × (Bool → Z)) (e e' : Bool → S08.SphereClosureMap) (s : Bool)
    (i : ST3.Occurrence (rootDisk Φ q s).2) (k : ST3.Occurrence (rootDisk Φ q' s).2) : Prop :=
  S08.closureExtension (e s) '' P39.planeTrace (ST3.occurrenceLoop i) =
    S08.closureExtension (e' s) '' P39.planeTrace (ST3.occurrenceLoop k) ∧
  q.1 * cutLength (rootDisk Φ q s).1.1 (ST3.occurrenceLoop i) = q'.1 * cutLength (rootDisk Φ q' s).1.1 (ST3.occurrenceLoop k)

theorem partner (h : Match Φ q q' e e') (s : Bool) (i : ST3.Occurrence (rootDisk Φ q s).2) : ∃ k, Same Φ q q' e e' s i k := by
  obtain ⟨b, hb⟩ := address_exists (h.good s) (h.mesh s) i
  obtain ⟨k, hk⟩ := loop_exists (geo_of (h.good' s)) b [] hb.1 ((h.sign s b).symm.trans hb.2.1)
  refine ⟨k, ?_, ?_⟩
  · rw [trace_frontier h s hb, trace_frontier h.symm s hk, h.cells]
  · exact (congrArg (q.1 * ·) hb.2.2.2).trans ((h.size s b).trans (congrArg (q'.1 * ·) hk.2.2.2).symm)

theorem same_unique (h : Match Φ q q' e e') (s : Bool) {i j : ST3.Occurrence (rootDisk Φ q s).2}
    (hij : S08.closureExtension (e s) '' P39.planeTrace (ST3.occurrenceLoop i) =
      S08.closureExtension (e s) '' P39.planeTrace (ST3.occurrenceLoop j)) : i = j := by
  have hd := h.disks s
  have hb : ∀ i : ST3.Occurrence (rootDisk Φ q s).2, P39.planeTrace (ST3.occurrenceLoop i) ⊆ closedBall 0 1 := fun i w hw => by
    obtain ⟨v, hv, hvw⟩ := hd.2.2.2.2.2 i hw
    exact ball_subset_closedBall (OnePoint.coe_injective hvw ▸ hv)
  have h1 := ((ext_injOn (weld_injective h.weld s)).image_eq_image_iff (hb i) (hb j)).1 hij
  by_contra hne
  obtain ⟨x, hx⟩ : (ST3.occurrenceLoop i).trace.Nonempty := range_nonempty _
  obtain ⟨w, -, rfl⟩ := hd.2.2.2.2.2 i hx
  have h2 : w ∈ P39.planeTrace (ST3.occurrenceLoop j) := h1 ▸ hx
  exact (hd.2.2.2.2.1.2 i j hne).le_bot ⟨hx, h2⟩

/-- **The loops of the two disks of one side correspond.** -/
theorem loops_match (h : Match Φ q q' e e') (s : Bool) :
    ∃ σ : ST3.Occurrence (rootDisk Φ q s).2 ≃ ST3.Occurrence (rootDisk Φ q' s).2, ∀ i, Same Φ q q' e e' s i (σ i) := by
  choose f hf using partner h s
  have hinj : Function.Injective f := fun i j hij => same_unique h s ((hf i).1.trans (hij ▸ (hf j).1.symm))
  have hsur : Function.Surjective f := fun k => by
    obtain ⟨i, hi⟩ := partner h.symm s k
    exact ⟨i, same_unique h.symm s ((hf i).1.symm.trans hi.1.symm)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsur⟩, hf⟩

theorem fits_of (h : Match Φ q q' e e') {E : I01.EmbeddedPart} (hE : Fits Φ q' e' E) : Fits Φ q e E := by
  have hr : ∀ s, range (e s) = range (e' s) := fun s => by
    have := h.cells s []
    unfold shown at this
    change S08.closureExtension (e s) '' (id '' _) = S08.closureExtension (e' s) '' (id '' _) at this
    rwa [image_id, ext_range, ext_range] at this
  have hone : q.1 = q'.1 := by
    have := h.size false []
    change q.1 * 1 = q'.1 * 1 at this
    rwa [mul_one, mul_one] at this
  have hA : ∀ s, q.1 ^ 2 * (rootDisk Φ q s).totalArea = q'.1 ^ 2 * (rootDisk Φ q' s).totalArea := fun s => by
    have := h.area s []
    change (q.1 * 1) ^ 2 * _ = (q'.1 * 1) ^ 2 * _ at this
    rwa [mul_one, mul_one] at this
  choose σ hσ using loops_match h
  obtain ⟨b, hb1, hb2⟩ := hE.loops
  refine ⟨?_, ?_, hE.flag, ?_, fun s => ?_, hE.length.trans hone.symm, hE.simple, ?_, fun A i => ?_⟩
  · rw [← hE.total]; exact Finset.sum_congr rfl fun s _ => hA s
  · exact hE.area.trans (areaSum_eq h.good h.good' h.mesh h.cells h.area).symm
  · rw [hE.central, weld_rim h.start h.symm.disks h.weld' false, weld_rim h.start h.disks h.weld false, hr, hr]
  · rw [← hE.sides s, weld_ball h.start h.symm.disks h.weld' s, weld_ball h.start h.disks h.weld s, hr]
  · refine ⟨((Equiv.sigmaCongrRight σ).sumCongr (Equiv.refl Unit)).trans b, hb1, fun i => ?_⟩
    obtain ⟨k1, k2⟩ := hb2 ⟨i.1, σ i.1 i.2⟩
    exact ⟨k1.trans (hσ i.1 i.2).1.symm, k2.trans (hσ i.1 i.2).2.symm⟩
  · rw [hE.cells A i]
    have : gluedCell Φ q' e' A = gluedCell Φ q e A := (h.cells _ _).symm
    rw [this]

end one

/-- **`P1637.Gap4`.** -/
theorem Gap4_of (hM : CriticalFK.S48.FanMesh) : CriticalFK.P1637.Gap4 := by
  intro Ω Z _ _ _ _ T Φ h h0 Y _ _ μ q q' hq hq' hl hl' ht
  have hg := fans_both h ((P913.sampleGood_ae h).and (hM Ω Z T Φ h))
  have h1 : ∀ {p : Y → Core Z}, Measurable p → μ.map p = coreLaw Φ → ∀ᵐ y ∂μ, ∀ s, P913.SampleGood Φ ((p y).2.2 s) ∧
      ∀ ε > 0, {a | ε ≤ diam (Φ.view ((p y).2.2 s) a '' closedBall 0 1)}.Finite := fun {p} hp hpl => by
    rw [← hpl] at hg; exact ae_of_ae_map hp.aemeasurable hg
  filter_upwards [h1 hq hl, h1 hq' hl', ht] with y a1 a2 a3 e e' E b1 _ b2 _ b3 b4
  have hf := tree_facts (fun s => (a1 s).1) (fun s => (a2 s).1) a3
  refine fits_of (q := (q y).2) (q' := (q' y).2) (e' := e') ⟨h0, fun s => (a1 s).1, fun s => (a2 s).1, fun s => (a1 s).2, fun s => (a2 s).2, b1, b2, fun s a => ?_,
    fun s a => (hf s a).1, fun s a => (hf s a).2.1, fun s a => (hf s a).2.2⟩ b4
  have := b3 (sideAddress s a)
  unfold gluedCell at this
  rw [side_address] at this
  exact this

end CriticalFK.P1701
#print axioms CriticalFK.P1701.Gap4_of
