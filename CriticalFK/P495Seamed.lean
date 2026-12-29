import CriticalFK.P495SideTransfer
import CriticalFK.P495SeamAlong
import CriticalFK.P495Numbers

/-! P495: deterministic geometry on both sides with matching source domains. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem sideDomain_compl_closure {L : Loop} (hs : L.IsSimple) (hi : OnePoint.infty ∉ L.trace)
    (side : Bool) : (closure (sideDomain L side))ᶜ = sideDomain L (!side) := by
  have ht := sideDomains_twoSides hs hi
  rw [sideDomain_closure hs hi]
  cases side <;> simp only [Bool.not_false, Bool.not_true]
  · ext z
    have hu : z ∈ sideDomain L false ∨ z ∈ sideDomain L true ↔ z ∉ L.trace := by
      change z ∈ sideDomain L false ∪ sideDomain L true ↔ z ∈ L.traceᶜ
      rw [ht.union]
    have hd : z ∈ sideDomain L false → z ∈ sideDomain L true → False :=
      fun h h' => ht.disj.le_bot ⟨h, h'⟩
    simp only [mem_compl_iff, mem_union]
    tauto
  · change (sideDomain L true ∪ L.trace)ᶜ = (L.trace ∪ sideDomain L true)ᶜ
    rw [union_comm]

theorem collar_chart_blue {x : FiniteMarked} {c : P191.CutCode} {e} {side : Bool}
    {F : Frame (codeDisk c side)} {G : Source x.1 ≃ₜ Sphere}
    {η : SourceLoop x.1 → ParametrizedLoop} (hc : Collar x c e side F G η)
    {r : CutRecord} (hr : RecordGood r) (H : Sphere ≃ₜ Sphere)
    (ho : H '' (OnePoint.some '' Metric.ball (0 : ℂ) 1) = sideDomain r.1.2.2.1 (recordSide r side))
    (hS : H '' closedDisc = closure (sideDomain r.1.2.2.1 (recordSide r side))) :
    (G.trans H) '' S03.blueSide (ST1.representative x.1.2.1) x.2.1 =
      sideDomain r.1.2.2.1 r.1.2.2.2 := by
  calc
    _ = H '' (G '' S03.blueSide (ST1.representative x.1.2.1) x.2.1) :=
      (image_image H G _).symm
    _ = _ := ?_
  rw [hc.2.2.2.1]
  cases side
  · exact ho
  · simp only [↓reduceIte]
    rw [H.image_compl, hS, sideDomain_compl_closure hr.central_simple hr.central_planar]
    simp only [recordSide, ↓reduceIte, Bool.not_not]

theorem same_preimages {X : Type*} [TopologicalSpace X] (G H : X ≃ₜ Sphere)
    {A : Set X} {B : Set Sphere} (hG : G '' A = B) (hH : H '' A = B) (u : X) :
    G u ∈ B ↔ H u ∈ B := by
  have g : G u ∈ B ↔ u ∈ A := by rw [← hG]; exact G.injective.mem_set_image
  have h : H u ∈ B ↔ u ∈ A := by rw [← hH]; exact H.injective.mem_set_image
  exact g.trans h.symm

structure Seamed (ε : ℝ) (x : FiniteMarked) (r : CutRecord)
    (G₀ G₁ : Source x.1 ≃ₜ Sphere)
    (η₀ η₁ : SourceLoop x.1 → ParametrizedLoop) : Prop where
  placed₀ : P191.Placed x.1 G₀ η₀
  placed₁ : P191.Placed x.1 G₁ η₁
  rim₀ : G₀ '' P191.sourceTrace x.1 x.2.1 = r.1.2.2.1.trace
  rim₁ : G₁ '' P191.sourceTrace x.1 x.2.1 = r.1.2.2.1.trace
  blue₀ : G₀ '' S03.blueSide (ST1.representative x.1.2.1) x.2.1 = sideDomain r.1.2.2.1 r.1.2.2.2
  blue₁ : G₁ '' S03.blueSide (ST1.representative x.1.2.1) x.2.1 = sideDomain r.1.2.2.1 r.1.2.2.2
  seam : ∀ z ∈ P191.sourceTrace x.1 x.2.1, dist (G₀ z) (G₁ z) < ε
  side₀ : BareSideNear ε x r (closure (sideDomain r.1.2.2.1 (recordSide r false))) G₀ η₀
  side₁ : BareSideNear ε x r (closure (sideDomain r.1.2.2.1 (recordSide r true))) G₁ η₁

theorem seamed_along (hC : CriticalFK.S48.CollarTransfer) (hO : CriticalFK.S48.BoundaryOrientation)
    {r : CutRecord} (hr : RecordGood r) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {x : ℕ → FiniteMarked} {c : ℕ → P191.CutCode}
    (hcut : ∀ j, FiniteCut (x j) (c j)) (hsize : ∀ j, (x j).1.1 = n j)
    (hnear : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) (recordPair r))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ G₀ G₁ η₀ η₁, Seamed ε (x j) r G₀ G₁ η₀ η₁ := by
  have hs : 0 < r.2.1.1.1 := hr.valid.1.1
  obtain ⟨H₀, hp₀, he₀, hr₀, ho₀, hS₀, b₀, hb₀⟩ := record_chart_closed hr false
  obtain ⟨H₁, hp₁, he₁, hr₁, ho₁, hS₁, b₁, hb₁⟩ := record_chart_closed hr true
  obtain ⟨δ₀, hd₀, ht₀⟩ := side_tolerance_along hO hr false hn hsize hnear H₀ hp₀ he₀ hS₀ b₀ hb₀ hε
  obtain ⟨δ₁, hd₁, ht₁⟩ := side_tolerance_along hO hr true hn hsize hnear H₁ hp₁ he₁ hS₁ b₁ hb₁ hε
  obtain ⟨δs, hds, hts⟩ := seam_tolerance_along (x := x) hr hn hnear H₀ H₁ he₀ he₁ hε
  let δ := min δ₀ (min δ₁ δs)
  have hd : 0 < δ := lt_min hd₀ (lt_min hd₁ hds)
  have hd0 : δ ≤ δ₀ := min_le_left _ _
  have hd1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hds' : δ ≤ δs := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [ht₀, ht₁, hts, hnear δ hd,
    (pair_perimeter_top hn hs hnear false).eventually (eventually_ge_atTop 1),
    (pair_perimeter_top hn hs hnear true).eventually (eventually_ge_atTop 1)]
    with j hj₀ hj₁ hjs hj hk hl
  obtain ⟨u, ⟨F₀, hsp₀, ha₀⟩, ⟨F₁, hsp₁, ha₁⟩, -, -, -, -, hword⟩ := hj
  obtain ⟨t, e, hc⟩ := hcut j
  obtain ⟨G₀, η₀, hg₀⟩ := hC (x j) t (c j) e hc hk hl false F₀
  obtain ⟨G₁, η₁, hg₁⟩ := hC (x j) t (c j) e hc hk hl true F₁
  have h₀ := hj₀ u t e hc F₀ G₀ η₀ hg₀ (spatialNear_mono hd0 hsp₀) (areaNear_mono hd0 ha₀)
  have h₁ := hj₁ (r.2.1.2.2 - u) t e hc F₁ G₁ η₁ hg₁ (spatialNear_mono hd1 hsp₁) (areaNear_mono hd1 ha₁)
  refine ⟨G₀.trans H₀, G₁.trans H₁, postTour H₀ η₀, postTour H₁ η₁,
    h₀.1, h₁.1, ?_, ?_, collar_chart_blue hg₀ hr H₀ ho₀ hS₀,
    collar_chart_blue hg₁ hr H₁ ho₁ hS₁, ?_, h₀.2, h₁.2⟩
  · calc
      _ = H₀ '' (G₀ '' P191.sourceTrace (x j).1 (x j).2.1) := (image_image H₀ G₀ _).symm
      _ = _ := by rw [hg₀.2.2.1, hr₀]
  · calc
      _ = H₁ '' (G₁ '' P191.sourceTrace (x j).1 (x j).2.1) := (image_image H₁ G₁ _).symm
      _ = _ := by rw [hg₁.2.2.1, hr₁]
  · exact hjs u t e hc F₀ G₀ η₀ hg₀ F₁ G₁ η₁ hg₁
      (spatialNear_mono hds' hsp₀).1 (spatialNear_mono hds' hsp₁).1
      (fun i => ⟨((hword i).1).trans_le hds', ((hword i).2).trans_le hds'⟩)

#print axioms seamed_along
end CriticalFK.P495
