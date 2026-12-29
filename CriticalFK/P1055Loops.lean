import CriticalFK.P615Transfer
import CriticalFK.P615Contract
import CriticalFK.P1008Matching
import CriticalFK.P1104Outline
import CriticalFK.P1104Coverage
import CriticalFK.P1105
import CriticalFK.P613LoopGlue
import CriticalFK.P467First
import CriticalFK.P769

/-! P1055, part 1: a property of cores which does not see constants holds at almost every mark; the loops of a disk of the tree are the loops of
the surface in its closure. (`full_of` and `cell_loops` follow the draft of P1054 for the even levels.) -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1055
open S49 ST3 S44 P615 P719 P889

/-- A property which does not see the constants and holds at the perimeter 1 holds on a full Borel set. -/
theorem full_of {P : Core → Prop} (h : ∀ᵐ y ∂coreLaw 1, P y) (inv : ∀ c y, P y → P (shiftCore c y)) : ∃ E, Full E ∧ ∀ y ∈ E, P y := by
  obtain ⟨E₁, h1, m1, h2⟩ := h.exists_measurable_mem
  have mE : ∀ c : ℝ, MeasurableSet {y | shiftCore c y ∈ E₁} := fun c => measurable_shiftCore c m1
  refine ⟨{y | shiftCore (-Real.log (per y)) y ∈ E₁}, ⟨?_, fun l hl => ?_⟩, fun y hy => ?_⟩
  · exact (measurable_shiftCore_pair.comp ((Real.measurable_log.comp measurable_per).neg.prodMk measurable_id)) m1
  · have e := coreLaw_scale one_pos hl
    rw [mul_one] at e
    have h3 : ∀ᵐ y ∂coreLaw l, shiftCore (-Real.log l) y ∈ E₁ := by
      rw [e]
      refine Measure.ae_smul_measure ((ae_map_iff (measurable_shiftCore _).aemeasurable (mE _)).2 ?_) _
      filter_upwards [h1] with y hy
      rw [shiftCore_back]; exact hy
    filter_upwards [h3, per_ae hl] with y hy hp
    show shiftCore (-Real.log (per y)) y ∈ E₁
    rw [hp]; exact hy
  · have h3 := inv (Real.log (per y)) _ (h2 _ hy)
    have h4 := shiftCore_back (-Real.log (per y)) y
    rw [neg_neg] at h4
    rwa [h4] at h3

theorem loopsBy_comp {Γ Δ Θ : LoopCollection} {F G : SphereMap} {A : Set Sph} (hi : InjOn F A) (hG : MapsTo G A A)
    (h : LoopsBy F A (F '' A) Γ Δ) (h' : LoopsBy G A (G '' A) Δ Θ) : LoopsBy (F ∘ G) A ((F ∘ G) '' A) Γ Θ := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ := h'
  have sub : ∀ k, (occurrenceLoop (b (c k).1).1).trace ⊆ (F ∘ G) '' A := fun k => by
    rw [(hb _).2.2, image_comp]; exact image_mono (c k).2
  refine ⟨Equiv.ofBijective (fun k => ⟨(b (c k).1).1, sub k⟩) ⟨fun k l e => ?_, fun ⟨i, hi'⟩ => ?_⟩, fun k => ⟨(hc k).1, (hc k).2.1, ?_⟩⟩
  · have e' : (b (c k).1).1 = (b (c l).1).1 := Subtype.mk.inj e
    exact c.injective (Subtype.ext (b.injective (Subtype.ext e')))
  · have h1 : (occurrenceLoop i).trace ⊆ F '' A := hi'.trans (by rw [image_comp]; exact image_mono hG.image_subset)
    let j := b.symm ⟨i, h1⟩
    have hj : (b j).1 = i := by rw [b.apply_symm_apply]
    have h2 : (occurrenceLoop j).trace ⊆ G '' A := fun z hz => by
      have h3 : F z ∈ (F ∘ G) '' A := hi' (hj ▸ (hb j).2.2 ▸ mem_image_of_mem F hz)
      obtain ⟨u, hu, e⟩ := h3
      exact ⟨u, hu, hi (hG hu) ((hb j).2.1 hz) e⟩
    refine ⟨c.symm ⟨j, h2⟩, Subtype.ext ?_⟩
    show (b (c (c.symm ⟨j, h2⟩)).1).1 = i
    rw [c.apply_symm_apply]; exact hj
  · show (occurrenceLoop (b (c k).1).1).trace = _
    rw [(hb _).2.2, (hc k).2.2, image_comp]

/-- The loops split at every bead. -/
def Splits (R : Reader) (x : Duo) : Prop := ∀ s σ v, bead s x σ = some v →
  SplitLoops (R.node s σ.length v.duo) (nodeLists s σ.length v) (R.piece s σ.length v)

/-- One step of the tree. -/
theorem next_loops {R : Reader} {x : Duo} (hg : P1105.GoodCuts x) (hs : Splits R x) {s t : Side} {σ : List ℕ} {k : ℕ} {u v : Node}
    (hu : bead s x σ = some u) (hn : P611.IsNext s σ.length u t k v)
    (h : LoopsBy u.chart (closure half) (u.chart '' closure half) (R.disk x) (R.node s σ.length u.duo)) :
    LoopsBy v.chart (closure half) (v.chart '' closure half) (R.disk x) (R.piece s σ.length u t k) := by
  obtain ⟨hd, hw⟩ := hg s σ u hu
  have hp := P611.piece_of (x := S41.Cut.weld (u.duo.1, nodeLine s σ.length u.duo.2) (nodeLists s σ.length u)) hd hn.1
  obtain ⟨_, _, c⟩ := S12E2.piece_chart hp
  have h1 := (hs s σ u hu).1 t k hn.1
  rw [← S12E2.chart_closure c] at h1
  rw [hn.2.2]
  exact loopsBy_comp (P1105.bead_inj hg s σ hu) (P468.piece_closure hp) h h1

theorem bead_loops {R : Reader} {x : Duo} (hg : P1105.GoodCuts x) (hs : Splits R x) (hh : ∀ i : Occurrence (R.disk x), (occurrenceLoop i).IsSimple ∧
    (occurrenceLoop i).trace ⊆ closure half) (s : Side) (σ : List ℕ) {v : Node} (hv : bead s x σ = some v) :
    LoopsBy v.chart (closure half) (v.chart '' closure half) (R.disk x) (R.node s σ.length v.duo) := by
  induction σ generalizing v with
  | nil =>
    simp only [bead, Option.some.injEq] at hv
    subst v
    refine ⟨(Equiv.subtypeUnivEquiv fun i => ?_).symm, fun i => ⟨(hh i).1, (hh i).2, (image_id _).symm⟩⟩
    show _ ⊆ id '' closure half
    rw [image_id]; exact (hh i).2
  | cons k σ ih =>
    rw [S49.bead_cons] at hv
    obtain ⟨u, hu, huv⟩ := Option.bind_eq_some_iff.1 hv
    have hn : P611.IsNext s σ.length u (if σ.length = 0 then s else s.opp) k v := by
      simpa only [List.length_eq_zero_iff] using P611.isNext_map huv
    have h := next_loops hg hs hu hn (ih hu)
    rwa [P611.node_next hn] at h

/-- **The loops of the disk `σ`.** -/
theorem cell_loops {R : Reader} {x : Duo} (hg : P1105.GoodCuts x) (hs : Splits R x) (hh : ∀ i : Occurrence (R.disk x), (occurrenceLoop i).IsSimple ∧
    (occurrenceLoop i).trace ⊆ closure half) {s : Side} {σ : List ℕ} {v : Node} (hv : cell s x σ = some v) :
    LoopsBy v.chart (closure half) (v.chart '' closure half) (R.disk x) (R.cell s σ.length v.duo) := by
  obtain ⟨hσ, u, k, hu, huv⟩ := P468.cell_entry hv
  have hn : σ.length ≠ 0 := fun h => hσ (List.length_eq_zero_iff.mp h)
  have hnext : P611.IsNext s σ.length u s k v := by
    apply P611.isNext_map
    simpa only [Node.piece, nodeLists, ite_eq_right hn] using huv
  have h := next_loops hg hs hu hnext (bead_loops hg hs hh s σ hu)
  rwa [P611.cell_next hn hnext] at h

end CriticalFK.P1055
