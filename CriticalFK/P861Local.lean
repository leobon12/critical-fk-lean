import CriticalFK.P614Plan
import CriticalFK.P25JoFin

/-! P861: outside countably many points the boundary of a cell of the tree lies locally on one
splitting line, or on the boundary of the half-plane; it has area zero. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open IGBlueprint.Lib

namespace CriticalFK.P861
open P25

/-- The boundary of the half-plane on the sphere. -/
def bdr : Set Sph := closure half \ half

theorem isOpen_half : IsOpen half :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H

theorem isCompact_bdr : IsCompact bdr := (isClosed_closure.sdiff isOpen_half).isCompact

theorem real_bdr (x : ℝ) : realPt x ∈ bdr := N4_5B.realPt_mem_frontier x

theorem bdr_cases (s : Side) {z : Sph} (hz : z ∈ bdr) : z = pole ∨ z = IGBlueprint.pt 0 ∨
    (∃ x ∈ s.ray, z = realPt x) ∨ ∃ x ∈ s.opp.ray, z = realPt x :=
  (cl_cases s hz.1).resolve_left hz.2

/-- The part of the sphere on one side of the imaginary axis. -/
def sideSet (s : Side) : Set Sph := IGBlueprint.pt '' {z : ℂ | 0 < s.sign * z.re}

theorem isOpen_sideSet (s : Side) : IsOpen (sideSet s) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))

theorem real_sideSet {s : Side} {x : ℝ} (hx : x ∈ s.ray) : realPt x ∈ sideSet s :=
  ⟨(x : ℂ), hx, rfl⟩

theorem sideSet_bdr {s : Side} {z : Sph} (hz : z ∈ sideSet s) (hb : z ∈ bdr) :
    ∃ x ∈ s.ray, z = realPt x := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' : 0 < s.sign * w.re := hw
  rcases bdr_cases s hb with h | h | h | ⟨x, hx, h⟩
  · exact (OnePoint.coe_ne_infty w h).elim
  · obtain rfl : w = 0 := OnePoint.coe_injective h
    simp at hw'
  · exact h
  · obtain rfl : w = (x : ℂ) := OnePoint.coe_injective h
    have h1 : 0 < s.opp.sign * x := hx
    rw [Complex.ofReal_re] at hw'
    cases s <;> simp only [Side.sign, Side.opp] at h1 hw' <;> linarith

section Pocket
variable {c : Curve} (hs : c.Simple) {q : Pocket} (hq : q.ofChord c)
include hq

theorem pocket_base {x : ℝ} (hx : x ∈ q.side.ray) : q.chart (realPt x) ∈ bdr := by
  obtain ⟨y, -, e⟩ := hq.2.2.2.2.2.1 (show q.chart (realPt x) ∈ q.base from ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
  rw [← e]; exact real_bdr y

include hs in
theorem pocket_arc {x : ℝ} (hx : x ∈ q.side.opp.ray) : q.chart (realPt x) ∈ c.trace := by
  have e1 : q.chart '' q.side.opp.physicalRay = (q.arc c).openTrace := hq.2.2.2.2.2.2.2.1
  have e2 : (q.arc c).openTrace = c.run '' Ioo q.first q.last :=
    N15_1.openTrace_part' hs hq.1 hq.2.1 hq.2.2.1
  have h1 : q.chart (realPt x) ∈ c.run '' Ioo q.first q.last := by
    rw [← e2, ← e1]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨t, -, e⟩ := h1
  rw [← e]; exact N9_8.run_mem_trace c t

end Pocket

/-- The line of a node on the sphere. -/
def ln (ω : Om) (κ : Nd) : Set Sph := (T0 p4).ch κ ω '' (ω κ).trace

abbrev A4 : Set Nd := Typed.Nf p4 (ty0 p4)

theorem good_of {ω : Om} {κ : Nd} (hκ : κ ∈ A4) {j : Ix} (hj : ω κ ∈ ((T0 p4).S κ).ok j) :
    N4_5I.Good (ω κ) ∧ ∃ q : Pocket, q.ofChord (ω κ) ∧
      (T0 p4).ch (j :: κ) ω = (T0 p4).ch κ ω ∘ q.chart := by
  obtain ⟨h1, h2, -⟩ := cs_std (T0_ok p4) (T0_std hκ).2 hj
  exact ⟨h1.2, _, h1.1.1, h2⟩

/-- **Local structure of the boundary of a cell.** -/
theorem loc {ω : Om} : ∀ ν : Nd, Tr.tl A4 ν → ω ∈ (T0 p4).ex ν →
    ∃ E : Set Sph, E.Countable ∧ ∀ x ∈ bdr \ E, ∃ O : Set Sph, IsOpen O ∧ x ∈ O ∧
      ((∀ y ∈ O ∩ bdr, (T0 p4).ch ν ω y ∈ bdr) ∨
        ∃ κ ∈ A4, ω ∈ (T0 p4).ex κ ∧ (ω κ).trace ⊆ closure half ∧ ∀ y ∈ O ∩ bdr, (T0 p4).ch ν ω y ∈ ln ω κ)
  | [], _, _ => ⟨∅, countable_empty, fun x _ => ⟨univ, isOpen_univ, mem_univ x,
      Or.inl fun _ hy => hy.2⟩⟩
  | j :: κ, ht, he => by
    obtain ⟨E, hE, hloc⟩ := loc κ ht.1 he.1
    obtain ⟨hG, q, hq, hch⟩ := good_of ht.2 he.2
    have hg := (gd_chart hq).1
    refine ⟨{pole, IGBlueprint.pt 0} ∪ (bdr ∩ q.chart ⁻¹' E), ((Set.toFinite _).countable).union
      ((show MapsTo q.chart (bdr ∩ q.chart ⁻¹' E) E from fun _ hx => hx.2).countable_of_injOn
        (hg.inj.mono fun _ hx => hx.1.1) hE), fun x hx => ?_⟩
    rw [hch]
    rcases bdr_cases q.side hx.1 with h | h | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact (hx.2 (Or.inl (Or.inl h))).elim
    · exact (hx.2 (Or.inl (Or.inr h))).elim
    · have hb := pocket_base hq hu
      obtain ⟨O, hO, hxO, hL⟩ := hloc _ ⟨hb, fun h => hx.2 (Or.inr ⟨hx.1, h⟩)⟩
      obtain ⟨W, hW, hxW, hWO⟩ := mem_nhdsWithin.1
        ((hg.cont _ hx.1.1).preimage_mem_nhdsWithin (hO.mem_nhds hxO))
      have key : ∀ y ∈ (W ∩ sideSet q.side) ∩ bdr, q.chart y ∈ O ∩ bdr := fun y hy => by
        refine ⟨hWO ⟨hy.1.1, hy.2.1⟩, ?_⟩
        obtain ⟨v, hv, rfl⟩ := sideSet_bdr hy.1.2 hy.2
        exact pocket_base hq hv
      refine ⟨W ∩ sideSet q.side, hW.inter (isOpen_sideSet _), ⟨hxW, real_sideSet hu⟩, ?_⟩
      rcases hL with hL | ⟨κ', h1, h2, h3, hL⟩
      · exact Or.inl fun y hy => hL _ (key y hy)
      · exact Or.inr ⟨κ', h1, h2, h3, fun y hy => hL _ (key y hy)⟩
    · refine ⟨sideSet q.side.opp, isOpen_sideSet _, real_sideSet hu, Or.inr ⟨κ, ht.2, he.1, (good_chord hG).2.2, ?_⟩⟩
      intro y hy
      obtain ⟨v, hv, rfl⟩ := sideSet_bdr hy.1 hy.2
      exact ⟨_, pocket_arc hG.1 hq hv, rfl⟩

/-- A set of area zero in the half-plane has an image of area zero. -/
theorem null_image {f : SphereMap} (hf : Gd f) {c : Set ℂ} (hc : volume (c ∩ H) = 0) :
    volume (IGBlueprint.pt ⁻¹' (f '' (IGBlueprint.pt '' c ∩ half))) = 0 := by
  have h1 : volume (localCoord f '' (c ∩ H)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((hf.diff.mono inter_subset_right).restrictScalars ℝ) hc
  refine measure_mono_null ?_ h1
  rintro y ⟨_, ⟨⟨z, hz, rfl⟩, ⟨w, hw, e⟩⟩, hy⟩
  obtain rfl : w = z := OnePoint.coe_injective e
  exact ⟨w, ⟨hz, hw⟩, OnePoint.coe_injective ((hf.coe hw).2.symm.trans hy)⟩

theorem null_bdr : volume (IGBlueprint.pt ⁻¹' bdr) = 0 := by
  refine measure_mono_null (fun z hz => ?_) N26_2.volume_im_eq_zero
  rcases bdr_cases .left hz with h | h | ⟨x, -, h⟩ | ⟨x, -, h⟩
  · exact (OnePoint.coe_ne_infty z h).elim
  · obtain rfl : z = 0 := OnePoint.coe_injective h
    simp
  · obtain rfl : z = (x : ℂ) := OnePoint.coe_injective h
    simp
  · obtain rfl : z = (x : ℂ) := OnePoint.coe_injective h
    simp

/-- **The boundary of a cell has area zero.** -/
theorem null_cell {ω : Om} (hm : ∀ κ ∈ A4, P302.Mild H (ω κ).finiteTrace) :
    ∀ ν : Nd, Tr.tl A4 ν → ω ∈ (T0 p4).ex ν → volume (IGBlueprint.pt ⁻¹' ((T0 p4).ch ν ω '' bdr)) = 0
  | [], _, _ => by
    show volume (IGBlueprint.pt ⁻¹' (id '' bdr)) = 0
    rw [image_id]; exact null_bdr
  | j :: κ, ht, he => by
    obtain ⟨hG, q, hq, hch⟩ := good_of ht.2 he.2
    have h0 := null_cell hm κ ht.1 he.1
    have h1 := null_image ((T0_ok p4).gd κ ω) (hm κ ht.2).area
    set f := (T0 p4).ch κ ω with hf
    have h2 : (IGBlueprint.pt ⁻¹' {f (q.chart pole), f (q.chart (IGBlueprint.pt 0))} : Set ℂ).Finite :=
      (Set.toFinite _).preimage OnePoint.coe_injective.injOn
    refine measure_mono_null ?_ (measure_union_null (measure_union_null h0 h1)
      (h2.countable.measure_zero volume))
    rw [hch]
    rintro y ⟨x, hx, hy⟩
    have hy' : f (q.chart x) = IGBlueprint.pt y := hy
    rcases bdr_cases q.side hx with rfl | rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact Or.inr (Or.inl hy'.symm)
    · exact Or.inr (Or.inr hy'.symm)
    · exact Or.inl (Or.inl ⟨_, pocket_base hq hu, hy'⟩)
    · have ha := pocket_arc hG.1 hq hu
      by_cases hh : q.chart (realPt u) ∈ half
      · obtain ⟨z, hz, e⟩ := hh
        exact Or.inl (Or.inr ⟨_, ⟨⟨z, (show IGBlueprint.pt z ∈ (ω κ).trace from e.symm ▸ ha), e⟩, ⟨z, hz, e⟩⟩, hy'⟩)
      · exact Or.inl (Or.inl ⟨_, ⟨(good_chord hG).2.2 ha, hh⟩, hy'⟩)

end CriticalFK.P861
