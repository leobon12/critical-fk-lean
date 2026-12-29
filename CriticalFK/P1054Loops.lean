import CriticalFK.P1008Matching
import CriticalFK.P1104Outline
import CriticalFK.P1104
import CriticalFK.P1105
import CriticalFK.P613LoopGlue

/-! P1054, part 2: the loops of a disk of the tree are exactly the loops of the surface in its closure. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1054
open S49 ST3 S44 P719 P889

theorem loopsBy_comp {Γ Δ Θ : LoopCollection} {F G : SphereMap} {A : Set Sph} (hi : InjOn F A) (hG : MapsTo G A A)
    (h : LoopsBy F A (F '' A) Γ Δ) (h' : LoopsBy G A (G '' A) Δ Θ) : LoopsBy (F ∘ G) A ((F ∘ G) '' A) Γ Θ := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ := h'
  have sub : ∀ k, (occurrenceLoop (b (c k).1).1).trace ⊆ (F ∘ G) '' A := fun k => by
    rw [(hb _).2.2, image_comp]; exact image_mono (c k).2
  let f : Occurrence Θ → {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ (F ∘ G) '' A} := fun k => ⟨(b (c k).1).1, sub k⟩
  refine ⟨Equiv.ofBijective f ⟨fun k l e => ?_, fun ⟨i, hi'⟩ => ?_⟩, fun k => ⟨(hc k).1, (hc k).2.1, ?_⟩⟩
  · have e' : (f k).1 = (f l).1 := by rw [e]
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

/-- Everything which is used of the sample. -/
structure Sample (R : Reader) (p : MDuo) : Prop where
  good : P1000.Good R p
  cells : ∀ s σ v, S44.cell s p.1 σ = some v → P1000.Geometry R (Reader.level s σ.length v.duo)
  cuts : P1105.GoodCuts p.1
  splits : Splits R p.1
  cover : ∀ s σ, p ∈ At s σ → ∀ i, Eligible (view R p) i → ∃ (hp : p.2 ∈ H) (v : S44.Node), S44.cell s p.1 σ = some v ∧
    ∃ j : Occurrence (R.cell s σ.length v.duo), (occurrenceLoop i).trace = P612.diskChart p.2 hp '' (v.chart '' (occurrenceLoop j).trace)

theorem sample_ae (c1 : S41.C1) (c2 : S41.C2) {R : Reader} (hR : Reads R) : ∀ᵐ p ∂markedLaw, Sample R p := by
  have hg := P1000.geometry_root hR
  filter_upwards [P607.mark_in_half, P607.ae_mark hg, P607.ae_mark (P626.cells_inherit c1 c2 (P1000.geometry_dil hR) hg),
    P607.ae_mark (P1105.goodCuts_ae c1 c2), P607.ae_mark hR.split, P1104.cell_coverage c1 c2 R hR] with p h1 h2 h3 h4 h5 h6
  exact ⟨⟨h1, h2⟩, h3, h4, fun s σ v hv => (h5 s σ v hv).2, h6⟩

/-- **The first loop**: at even levels the boundary of the disk is a loop of the view, the disk is its inside, and the loops in it are the loops of the disk. -/
theorem even_cell {R : Reader} {p : MDuo} (hS : Sample R p) {s : Side} {σ : List ℕ} (he : Even σ.length) (hAt : p ∈ At s σ) :
    ∃ i₀ : Occurrence (view R p).2, P1008.Rim s σ p (occurrenceLoop i₀) ∧ S08.surroundsZero (occurrenceLoop i₀) ∧
      (occurrenceLoop i₀).trace ⊆ pt '' points pWin ∧ Boundary (cellIncl s σ p) (occurrenceLoop i₀) ∧
      ((∀ i : Occurrence (view R p).2, pt 0 ∉ (occurrenceLoop i).trace) →
        LoopsThrough (cellIncl s σ p) (ring 0) (pt '' inside (occurrenceLoop i₀)) (view R p).2 (view R (content s σ p)).2) := by
  have hq := P1008.content_good hS.cells hAt
  have hh : ∀ i : Occurrence (R.disk p.1), (occurrenceLoop i).IsSimple ∧ (occurrenceLoop i).trace ⊆ closure half :=
    fun i => ⟨hS.good.2.1.1 i, (hS.good.2.2 i).trans subset_closure⟩
  obtain ⟨v, hv, hz⟩ := id hAt
  have hC := cell_loops hS.cuts hS.splits hh hv
  have hl := P1008.lift_of_loopsBy hC
  have hy : DiskLoops (view R p).2 := P1008.pull_geometry hS.good.1 hS.good.2.1 hS.good.2.2
  have hy' : DiskLoops (view R (content s σ p)).2 := P1008.pull_geometry hq.1 hq.2.1 hq.2.2
  obtain ⟨i₀, hi₀⟩ := P1008.even_rim_at hv hS.good hl he
  obtain ⟨⟨h1, h2⟩, hB⟩ := P1105.rim_at hAt (fun _ hv => P1105.cell_inj hS.cuts hv) (hy.1.1 i₀) (hy.2 i₀) hi₀
  refine ⟨i₀, hi₀, h2, h1, hB, fun h0 => ?_⟩
  obtain ⟨e, hm⟩ := P1008.matching_at hv hS.good hq hl
  have hzero : cellIncl s σ p 0 = 0 := (P1007.cellIncl_map s σ p hAt).zero
  have hring : ∀ j, (occurrenceLoop j).trace ⊆ pt '' ring 0 := fun j z hz => by
    obtain ⟨u, hu, rfl⟩ := hy'.2 j hz
    refine ⟨u, ⟨norm_pos_iff.2 ?_, mem_ball_zero_iff.1 hu⟩, rfl⟩
    rintro rfl
    exact h0 (e j) (by rw [hm]; exact ⟨0, ⟨0, hz, hzero⟩, rfl⟩)
  have hfl : ∀ j, flat (occurrenceLoop j).trace ⊆ ring 0 := fun j z hz => by
    obtain ⟨u, hu, e⟩ := hring j hz
    rwa [← OnePoint.coe_injective e]
  have hin : ∀ j, (occurrenceLoop (e j)).trace ⊆ pt '' inside (occurrenceLoop i₀) := fun j => by
    rw [hm, ← hB.image]; exact image_mono (image_mono (hfl j))
  refine ⟨Equiv.ofBijective (fun j => ⟨e j, hin j⟩) ⟨fun j k h => e.injective (congrArg Subtype.val h), fun ⟨i, hi⟩ => ?_⟩,
    fun j => ⟨hy'.1.1 j, hring j, ?_⟩⟩
  swap
  · show (occurrenceLoop (e j)).trace = _
    rw [hm]
    ext z
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨pt u, hu, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨u, -, rfl⟩ := hring j hw
      exact ⟨_, ⟨u, hw, rfl⟩, rfl⟩
  -- a loop inside is a loop of the disk
  obtain ⟨hp, v', hv', ht⟩ := hi₀
  obtain rfl := Option.some.inj (hv.symm.trans hv')
  obtain ⟨ey, hey, hey'⟩ := P1008.pull_equiv hp hS.good.2.1 hS.good.2.2
  have hsub : (occurrenceLoop (ey i)).trace ⊆ v.chart '' closure half := by
    refine (hey i).subset.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hi hz
    rw [← hB.image] at ha
    obtain ⟨u, hu, rfl⟩ := ha
    have hu' : pt u ∈ disc := mem_image_of_mem pt (mem_ball_zero_iff.2 hu.2)
    rw [P1008.cellIncl_sphere hp hq.1 hv hu']
    refine ⟨P612.rootChart _ hq.1 (pt u), ?_, ((P612.diskChart p.2 hp).symm_apply_apply _).symm⟩
    exact subset_closure ((P612.rootChart_mem_half hq.1 _).2 hu')
  obtain ⟨b, hb⟩ := hC
  let j := b.symm ⟨ey i, hsub⟩
  have hj : (occurrenceLoop (ey i)).trace = v.chart '' (occurrenceLoop j).trace := by
    rw [← (hb j).2.2, b.apply_symm_apply]
  have hj' : (occurrenceLoop i).trace = P612.diskChart p.2 hp '' (v.chart '' (occurrenceLoop j).trace) := by
    rw [← hj]; exact hey' i
  have hlevel : (content s σ p).1 = Reader.level s σ.length v.duo := by simp only [content, hv, Option.elim_some]
  rcases P1104.remove_edge R s σ.length v.duo j with hedge | ⟨k, hk⟩
  · exfalso
    rw [hedge, ← ht] at hj'
    obtain ⟨z, hz⟩ := P170.trace_nonempty (occurrenceLoop i)
    obtain ⟨a, ha, rfl⟩ := hi hz
    exact ha.1 (Or.inl (hj' ▸ hz))
  · rw [hk] at hj'
    have hex : ∃ k : Occurrence (R.disk (content s σ p).1),
        (occurrenceLoop i).trace = P612.diskChart p.2 hp '' (v.chart '' (occurrenceLoop k).trace) := by rw [hlevel]; exact ⟨k, hj'⟩
    obtain ⟨k, hj'⟩ := hex
    obtain ⟨ez, hez, -⟩ := P1008.pull_equiv hq.1 hq.2.1 hq.2.2
    let z : Occurrence (view R (content s σ p)).2 := ez.symm k
    have hz : (occurrenceLoop k).trace = P612.rootChart (content s σ p).2 hq.1 '' (occurrenceLoop z).trace := by
      have hz := hez (ez.symm k)
      rw [ez.apply_symm_apply] at hz
      exact hz
    refine ⟨z, Subtype.ext (P613.occurrence_trace_injective hy.1 ?_)⟩
    change (occurrenceLoop (e z)).trace = (occurrenceLoop i).trace
    rw [hm, hj', hz]
    symm
    rw [← image_comp, ← image_comp]
    apply P1008.finite_trace_image (hy'.2 z)
    intro u hu
    exact (P1008.cellIncl_sphere hp hq.1 hv hu).symm

end CriticalFK.P1054
#print axioms CriticalFK.P1054.even_cell
#print axioms CriticalFK.P1054.sample_ae
