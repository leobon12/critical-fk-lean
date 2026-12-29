import CriticalFK.P201Contact
import CriticalFK.P38S43LayerGeometry
import IGBlueprint.Lib.N74_1Sep
import IGBlueprint.Lib.N1_2Chart
import MoT.S25FL11B

/-! P201: the picture in the half-plane gives the picture in a bounded domain: Jordan cells with disjoint
boundaries, finitely many of them large. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical
namespace CriticalFK.P201
open CriticalFK.P25 S10

local instance : MeasurableSpace (Compacts ST3.Sphere) := borel _
local instance : BorelSpace (Compacts ST3.Sphere) := ⟨rfl⟩

/-- The boundaries of the cells are disjoint Jordan curves, and only finitely many are large. -/
def GoodJ (U : Window) (A : Layer) : Prop :=
  (∀ n, CellIndex U A n → P38.JordanTrace (P38.windowBoundary (cell U A n))) ∧
  (∀ ε > 0, {n | CellIndex U A n ∧ ε < Metric.diam (frontier (onSphere (cell U A n)))}.Finite) ∧
  ∀ n m, CellIndex U A n → CellIndex U A m → n ≠ m →
    Disjoint (frontier (onSphere (cell U A n))) (frontier (onSphere (cell U A m)))

theorem GoodJ.congr {U : Window} {A A' : Layer} (h : A.trace = A'.trace) (hg : GoodJ U A) : GoodJ U A' := by
  simpa only [GoodJ, index_congr h, cell_congr' h] using hg

/-- Good layers have a collection of loops. -/
theorem GoodJ.loops {U : Window} {A : Layer} (h : GoodJ U A) : ∃ Γ : ST3.LoopCollection, Γ.IsSimpleDisjoint ∧
    ∃ e : {n : ℕ // CellIndex U A n} ≃ ST3.Occurrence Γ, ∀ n, (ST3.occurrenceLoop (e n)).IsSimple ∧
      (ST3.occurrenceLoop (e n)).trace = frontier (onSphere (cell U A n)) := by
  have hs := fun n : {n : ℕ // CellIndex U A n} => (h.1 n n.2).reader_spec
  let l : {n : ℕ // CellIndex U A n} → ST3.NonconstantLoop := fun n =>
    ⟨P38.compactJordanReader (P38.windowBoundary (cell U A n)), P38.simple_loop_positive_diameter (hs n).1⟩
  have hl : P38.LocallyFiniteLoops l := fun ε hε => by
    refine Set.Finite.of_finite_image (f := Subtype.val) ((h.2.1 ε hε).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨n, hn, rfl⟩
    refine ⟨n.2, ?_⟩
    have h1 : ε < Metric.diam (P38.compactJordanReader (P38.windowBoundary (cell U A n))).trace := hn
    rw [(hs n).2] at h1; exact h1
  have e := P38.indexedOccurrenceEquiv_loop l hl
  refine ⟨P38.indexedCollection l hl, P38.indexedCollection_simple_disjoint l hl (fun n => (hs n).1) ?_,
    P38.indexedOccurrenceEquiv l hl, fun n => ?_⟩
  · intro n k hne
    show Disjoint (P38.compactJordanReader _).trace (P38.compactJordanReader _).trace
    rw [(hs n).2, (hs k).2]
    exact h.2.2 n k n.2 k.2 fun e => hne (Subtype.ext e)
  · rw [e]; exact ⟨(hs n).1, (hs n).2⟩

section
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))

/-- The chart of the cell in the domain. -/
def gch (φ : ℂ → ℂ) (f : SphereMap) : SphereMap := fun p => IGBlueprint.pt (φ (value (f p)))

theorem half_pt {p : Sph} (h : p ∈ half) : value p ∈ H ∧ IGBlueprint.pt (value p) = p := by
  obtain ⟨z, hz, rfl⟩ := h; exact ⟨hz, rfl⟩

include hφ

theorem gch_cont {f : SphereMap} (hf : Gd f) (hin : f '' closure half ⊆ half) :
    ContinuousOn (gch φ f) (closure half) := by
  intro p hp
  have hp' : f p ∈ half := hin (mem_image_of_mem _ hp)
  have hv : ContinuousAt value (f p) := by
    rw [← (half_pt hp').2]
    exact OnePoint.continuousAt_coe.2 (continuousAt_id (x := value (f p)))
  have h1 : ContinuousAt φ (value (f p)) :=
    hφ.1.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds (half_pt hp').1)
  have h2 : ContinuousAt (fun q => IGBlueprint.pt (φ (value q))) (f p) :=
    ContinuousAt.comp (f := fun q => φ (value q)) OnePoint.continuous_coe.continuousAt
      (ContinuousAt.comp (f := value) h1 hv)
  exact ContinuousAt.comp_continuousWithinAt (g := fun q => IGBlueprint.pt (φ (value q))) h2 (hf.cont p hp)

theorem gch_inj {f : SphereMap} (hin : f '' closure half ⊆ half) {f' : SphereMap}
    (hin' : f' '' closure half ⊆ half) {p q : Sph} (hp : p ∈ closure half) (hq : q ∈ closure half)
    (h : gch φ f p = gch φ f' q) : f p = f' q := by
  have h1 := half_pt (hin (mem_image_of_mem _ hp))
  have h2 := half_pt (hin' (mem_image_of_mem _ hq))
  have h3 : φ (value (f p)) = φ (value (f' q)) := OnePoint.coe_injective h
  rw [← h1.2, ← h2.2, hφ.2.injOn h1.1 h2.1 h3]

omit hφ in
theorem gch_half (f : SphereMap) : gch φ f '' half = IGBlueprint.pt '' (φ '' V f) := by
  ext p
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

theorem gch_ext {f : SphereMap} (hf : Gd f) (hin : f '' closure half ⊆ half) :
    Extended (gch φ f) half (IGBlueprint.pt '' (φ '' V f)) := by
  have hc := gch_cont hφ hf hin
  have hi : InjOn (gch φ f) half := fun p hp q hq e =>
    hf.inj (subset_closure hp) (subset_closure hq) (gch_inj hφ hin hin (subset_closure hp) (subset_closure hq) e)
  refine ⟨⟨Lib.N1_2.isRegion_half, ⟨?_, ?_⟩, ⟨?_, hi, (gch_half f).ge⟩, hc.mono subset_closure, ?_⟩, hc⟩
  · refine OnePoint.isOpenMap_coe _ ?_
    exact P25.Disc.isOpen_image hf.V_open (hφ.1.mono hf.V_sub) (hφ.2.injOn.mono hf.V_sub)
  · rw [← gch_half (φ := φ) f]
    exact Lib.N1_2.isRegion_half.2.image _ (hc.mono subset_closure)
  · intro p hp; rw [← gch_half (φ := φ) f]; exact mem_image_of_mem _ hp
  · rintro z ⟨w, hw, e⟩ -
    have hz : z ∈ H := by rw [← OnePoint.coe_injective e]; exact hw
    have h1 : DifferentiableAt ℂ (localCoord f) z := hf.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)
    have h2 : DifferentiableAt ℂ φ (localCoord f z) :=
      hφ.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hf.coe hz).1)
    exact h2.comp z h1

theorem gch_closure {f : SphereMap} (hf : Gd f) (hin : f '' closure half ⊆ half) :
    closure (IGBlueprint.pt '' (φ '' V f)) ⊆ gch φ f '' closure half := by
  refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn (gch_cont hφ hf hin)).isClosed
  rw [← gch_half (φ := φ) f]; exact image_mono subset_closure

/-- **The geometry of the layer.** -/
theorem goodJ_mk {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) {m : ℂ → ℝ} {c : ℝ}
    (hch : ∀ x ∈ D, ∃ f, Gd f ∧ connectedComponentIn D x = V f ∧ f '' closure half ⊆ half)
    (hct : ∀ x y, ¬ Ct D x y)
    (hfin : ∀ r : ℝ, 0 < r → {C : Set ℂ | (∃ x ∈ D, C = connectedComponentIn D x) ∧
      ∃ z ∈ C, ∃ z' ∈ C, r ≤ ‖φ z - φ z'‖}.Finite) : GoodJ U (mkL U φ c D m) ∧
    ∀ n, CellIndex U (mkL U φ c D m) n → JordanDisk (onSphere (cell U (mkL U φ c D m) n)) := by
  set A := mkL U φ c D m with hA
  have key : ∀ n, CellIndex U A n → ∃ x ∈ D, φ x = rationalPoint n ∧
      points (cell U A n) = φ '' connectedComponentIn D x := fun n hn => by
    have h1 : rationalPoint n ∈ points U \ A.trace := hn.1
    rw [hA, mkL_off hφ hD hDH] at h1
    obtain ⟨x, hx, e⟩ := h1
    refine ⟨x, hx, e, ?_⟩
    rw [P202.points_cell hn, hA, mkL_off hφ hD hDH, ← e, cc_image hφ hDH hx]
  choose! x hxD hx hcell using key
  have hsep : ∀ n k, CellIndex U A n → CellIndex U A k → n ≠ k → x k ∉ connectedComponentIn D (x n) := by
    intro n k hn hk hne h
    refine hne (P202.cell_unique (z := rationalPoint k) (V := U) (A := A) ?_ ?_)
    · rw [hcell n hn, ← hx k hk]; exact mem_image_of_mem _ h
    · rw [hcell k hk, ← hx k hk]; exact mem_image_of_mem _ (mem_connectedComponentIn (hxD k hk))
  have hj : ∀ n, CellIndex U A n → JordanDisk (onSphere (cell U A n)) := fun n hn => by
    obtain ⟨f, hf, e, hin⟩ := hch _ (hxD n hn)
    show JordanDisk (IGBlueprint.pt '' points (cell U A n))
    rw [hcell n hn, e]
    exact MoT.S25FL11.jordan_of_chart (gch_ext hφ hf hin) fun p hp q hq h =>
      hf.inj hp hq (gch_inj hφ hin hin hp hq h)
  refine ⟨⟨fun n hn => P38.jordanTrace_windowBoundary (hj n hn), fun ε hε => ?_, fun n k hn hk hne => ?_⟩, hj⟩
  · refine Set.Finite.of_finite_image (f := fun n => connectedComponentIn D (x n)) ((hfin (ε / 4) (by linarith)).subset ?_) ?_
    · rintro _ ⟨n, ⟨hn, h⟩, rfl⟩
      refine ⟨⟨x n, hxD n hn, rfl⟩, ?_⟩
      by_contra hno
      push Not at hno
      refine absurd h (not_lt.2 ?_)
      have h1 : Metric.diam (closure (onSphere (cell U A n))) ≤ ε := by
        rw [Metric.diam_closure]
        refine Metric.diam_le_of_forall_dist_le hε.le ?_
        show ∀ a ∈ IGBlueprint.pt '' points (cell U A n), ∀ b ∈ IGBlueprint.pt '' points (cell U A n), dist a b ≤ ε
        rw [hcell n hn]
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have h2 := hno u hu v hv
        have h3 : Real.pi * ‖φ u - φ v‖ ≤ 4 * ‖φ u - φ v‖ :=
          mul_le_mul_of_nonneg_right Real.pi_le_four (norm_nonneg _)
        have h4 : sdist (IGBlueprint.pt (φ u)) (IGBlueprint.pt (φ v)) ≤ ε :=
          (Lib.N74_1Sep.sdist_pt_le (φ u) (φ v)).trans (by linarith)
        exact h4
      exact (Metric.diam_mono frontier_subset_closure isClosed_closure.isCompact.isBounded).trans h1
    · intro n hn k hk e
      by_contra hne
      refine hsep n k hn.1 hk.1 hne ?_
      rw [show connectedComponentIn D (x n) = connectedComponentIn D (x k) from e]
      exact mem_connectedComponentIn (hxD k hk.1)
  · obtain ⟨f, hf, e, hin⟩ := hch _ (hxD n hn)
    obtain ⟨f', hf', e', hin'⟩ := hch _ (hxD k hk)
    refine Set.disjoint_left.2 fun p hp hp' => hct (x n) (x k) ⟨hxD n hn, hxD k hk, hsep n k hn hk hne, ?_⟩
    have h1 : p ∈ closure (IGBlueprint.pt '' points (cell U A n)) := frontier_subset_closure hp
    have h2 : p ∈ closure (IGBlueprint.pt '' points (cell U A k)) := frontier_subset_closure hp'
    rw [hcell n hn, e] at h1
    rw [hcell k hk, e'] at h2
    obtain ⟨a, ha, ea⟩ := gch_closure hφ hf hin h1
    obtain ⟨b, hb, eb⟩ := gch_closure hφ hf' hin' h2
    rw [e, e', closure_V hf, closure_V hf']
    exact ⟨f a, mem_image_of_mem _ ha, b, hb, (gch_inj hφ hin hin' ha hb (ea.trans eb.symm)).symm⟩

end

/-- The good layers form a null-measurable set. -/
theorem null_goodJ {U : Window} (hU : Bornology.IsBounded (points U)) (μ : Measure Layer) [IsFiniteMeasure μ] :
    NullMeasurableSet {A : Layer | GoodJ U A} μ := by
  have hpr : Measurable fun A : Layer => (U, A) := measurable_const.prodMk measurable_id
  have hc : ∀ i, Measurable fun A : Layer => cell U A i := fun i => (P202.measurable_cell i).comp hpr
  have ha : ∀ i, MeasurableSet {A : Layer | CellIndex U A i} := fun i => hpr (P202.measurableSet_cellIndex i)
  have hb : ∀ (A : Layer) i, Bornology.IsBounded (points (cell U A i)) := fun A i =>
    hU.subset (P202.cell_le' U A i)
  let w : Layer → ℕ → ℝ := fun A i => (P38.compactJordanReader (P38.windowBoundary (cell U A i))).diameter
  have hw : ∀ i, Measurable fun A => w A i := fun i =>
    P38.measurable_loopDiameter.comp (P38.measurable_windowBoundaryLoop (hc i) fun A => hb A i)
  have h1 : NullMeasurableSet {A : Layer | ∀ i, CellIndex U A i →
      P38.JordanTrace (P38.windowBoundary (cell U A i))} μ := by
    have h2 : ∀ i, NullMeasurableSet ({A : Layer | CellIndex U A i}ᶜ ∪
        {A | P38.JordanTrace (P38.windowBoundary (cell U A i))}) μ := fun i =>
      (ha i).compl.nullMeasurableSet.union (P38.null_jordanTrace.preimage
        (P38.measurable_windowBoundary (hc i) fun A => hb A i) μ inferInstance)
    convert NullMeasurableSet.iInter h2 using 1
    ext A
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  have hf : MeasurableSet {A : Layer | ∀ ε > 0, {i : ℕ | CellIndex U A i ∧ ε < w A i}.Finite} := by
    simp_rw [P38.finite_large_iff_countable]
    simp only [ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ : N ≤ i =>
        (ha i).imp (measurableSet_le (hw i) measurable_const)
  have hd : ∀ i j, MeasurableSet {A : Layer | Disjoint (frontier (onSphere (cell U A i)))
      (frontier (onSphere (cell U A j)))} := fun i j =>
    Lib.N11_4.ChoiceMeas.measurableSet_disjoint (P38.hits_windowBoundary (hc i) fun A => hb A i)
      (P38.hits_windowBoundary (hc j) fun A => hb A j) (fun _ => isClosed_frontier) (fun _ => isClosed_frontier)
  have hp : MeasurableSet {A : Layer | ∀ i j, CellIndex U A i → CellIndex U A j → i ≠ j →
      Disjoint (frontier (onSphere (cell U A i))) (frontier (onSphere (cell U A j)))} := by
    have hm := MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (ha i).imp ((ha j).imp ((MeasurableSet.const (i ≠ j)).imp (hd i j)))
    convert hm using 1
    ext A
    simp only [mem_ofPred_eq, mem_iInter]
  convert h1.inter (hf.inter hp).nullMeasurableSet using 1
  ext A
  refine and_congr_right fun hJ => and_congr_left fun _ => ?_
  have e : ∀ i, CellIndex U A i → w A i = Metric.diam (frontier (onSphere (cell U A i))) := fun i hi =>
    congrArg Metric.diam (hJ i hi).reader_spec.2
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  rw [show {i | CellIndex U A i ∧ ε < w A i} =
    {i | CellIndex U A i ∧ ε < Metric.diam (frontier (onSphere (cell U A i)))} from
      Set.ext fun i => and_congr_right fun hi => by rw [e i hi]]

end CriticalFK.P201
