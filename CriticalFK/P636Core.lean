import CriticalFK.P636Gap
import CriticalFK.P639Sides
import IGBlueprint.Lib.N14_1Det
import IGBlueprint.Lib.N50_2FinCov
import MoT.S13VA

/-! P636, step 2c: the region `V` between `b` and a line `e` of the far disk. It contains the near disk `U₁` and the open arc `a` off `e`; the arc `a`
is the image of a simple chord of the half-plane. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P636
open IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)

theorem cpt : IsCompact (closure half) := isClosed_closure.isCompact

theorem not_trace {l r : Curve} (hl : l.Simple) (h0 : r.start = l.start) (h1 : r.finish = l.finish) (hd : Disjoint l.openTrace r.openTrace) {z : Sph}
    (hz : z ∈ l.openTrace) : z ∉ r.trace := fun h => by
  rcases N9_3Fin.trace_split r h with h | h | h
  · exact disjoint_left.1 hd hz h
  · rw [h, h0] at hz; exact start_notMem hl hz
  · rw [h, h1] at hz; exact finish_notMem hl hz

namespace Gap
variable {s : Side} {l r : Curve} {U : Region} {f : SphereMap} (G : Gap s l r U f)
include G

theorem swap : Gap s.opp r l U f := by
  refine ⟨by rw [G.start, G.finish]; exact G.chart, G.start.symm, G.finish.symm, by rw [union_comm]; exact G.comp, G.bank', ?_⟩
  rw [show s.opp.opp = s by cases s <;> rfl]; exact G.bank

theorem once_l (hl : l.Simple) (hr : r.Simple) {p q : Sph} (hp : p ∈ closure half) (hq : q ∈ closure half) (h : f p ∈ l.trace)
    (hn : f p ∈ l.openTrace → f p ∉ r.trace) (e : f q = f p) : q = p :=
  once Gap.closed G.comp G.ext (Or.inl h) (conn_minus hl hr G.start G.finish h hn) hq hp e rfl

theorem once_r (hl : l.Simple) (hr : r.Simple) {p q : Sph} (hp : p ∈ closure half) (hq : q ∈ closure half) (h : f p ∈ r.trace)
    (hn : f p ∈ r.openTrace → f p ∉ l.trace) (e : f q = f p) : q = p := G.swap.once_l hr hl hp hq h hn e

/-- The chart of a region between two arcs without common points is injective up to the boundary. -/
theorem inj (hl : l.Simple) (hr : r.Simple) (hd : Disjoint l.openTrace r.openTrace) : InjOn f (closure half) := by
  intro p hp q hq e
  by_cases h : p ∈ half
  · have h2 : q ∈ half := (G.half_iff hq).1 (e ▸ G.maps h)
    exact G.ext.1.2.2.1.injOn h h2 e
  · rcases G.bdry hp h with h | h
    · exact (G.once_l hl hr hp hq h (not_trace hl G.start G.finish hd) e.symm).symm
    · exact (G.once_r hl hr hp hq h (not_trace hr G.start.symm G.finish.symm hd.symm) e.symm).symm

theorem image_bdry : f '' (closure half \ half) = l.trace ∪ r.trace := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩; exact G.bdry hp.1 hp.2
  · have key : ∀ z ∈ l.trace ∪ r.trace, ∃ p ∈ closure half, f p = z := by
      have h0 : ∃ p ∈ closure half, f p = l.start := ⟨pt 0, N17_2Chart.pt_zero_mem, G.chart.2.1⟩
      have h1 : ∃ p ∈ closure half, f p = l.finish := ⟨pole, N17_2Chart.pole_mem, G.chart.2.2⟩
      rintro z (h | h) <;> rcases N9_3Fin.trace_split _ h with h | h | h
      · rw [← G.bank] at h; obtain ⟨p, hp, rfl⟩ := h; exact ⟨p, ray_mem s hp, rfl⟩
      · rwa [h]
      · rwa [h]
      · rw [← G.bank'] at h; obtain ⟨p, hp, rfl⟩ := h; exact ⟨p, ray_mem _ hp, rfl⟩
      · rwa [h, G.start]
      · rwa [h, G.finish]
    intro z hz
    obtain ⟨p, hp, rfl⟩ := key z hz
    exact ⟨p, ⟨hp, fun h => G.off (G.maps h) hz⟩, rfl⟩

/-- The closed region. -/
theorem closure_eq : closure U = U ∪ (l.trace ∪ r.trace) := by
  have h1 : f '' closure half = U ∪ (l.trace ∪ r.trace) := by
    rw [← G.image_bdry, ← G.ext.1.2.2.1.image_eq, ← image_union, union_sdiff_cancel subset_closure]
  rw [← h1]
  refine Subset.antisymm (closure_minimal ?_ (cpt.image_of_continuousOn G.cont).isClosed) (by rintro _ ⟨p, hp, rfl⟩; exact G.maps_cl hp)
  rw [← G.ext.1.2.2.1.image_eq]; exact image_mono subset_closure
end Gap

/-- The closed region between two disjoint arcs is a closed cell. -/
theorem Gap.cell {s : Side} {l r : Curve} {U : Region} {f : SphereMap} (G : Gap s l r U f) (hl : l.Simple) (hr : r.Simple)
    (hd : Disjoint l.openTrace r.openTrace) : P639.Cell (fun z => f (HydroBdry.T.symm (pt z))) U (l.trace ∪ r.trace) := by
  have h2 : HydroBdry.T.symm '' disc = half := by rw [← HydroBdry.T_image_half, image_image]; simp
  have h4 : ∀ z : ℂ, HydroBdry.T.symm (pt z) ∈ half ↔ z ∈ Metric.ball (0 : ℂ) 1 := fun z => by
    rw [← h2]; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, e⟩
      rw [← OnePoint.coe_injective (HydroBdry.T.symm.injective e)]; exact hw
    · exact fun h => ⟨_, ⟨z, h, rfl⟩, rfl⟩
  have h3 : ∀ z : ℂ, HydroBdry.T.symm (pt z) ∈ closure half ↔ z ∈ Metric.closedBall (0 : ℂ) 1 := fun z => by
    rw [← h2, ← HydroBdry.T.symm.image_closure]
    constructor
    · rintro ⟨w, hw, e⟩
      obtain ⟨v, hv, rfl⟩ := SphereRiemann.closure_disc_subset hw
      rw [← OnePoint.coe_injective (HydroBdry.T.symm.injective e)]; exact hv
    · intro h
      refine ⟨pt z, ?_, rfl⟩
      rw [← closure_ball (0 : ℂ) one_ne_zero] at h
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, h, rfl⟩
  refine ⟨G.cont.comp (HydroBdry.T.symm.continuous.comp OnePoint.continuous_coe).continuousOn fun z hz => (h3 z).2 hz,
    fun z hz w hw e => OnePoint.coe_injective (HydroBdry.T.symm.injective (G.inj hl hr hd ((h3 z).2 hz) ((h3 w).2 hw) e)), ?_, ?_⟩
  · rw [← G.ext.1.2.2.1.image_eq, ← h2, image_image]
    unfold disc; rw [image_image]; rfl
  · rw [← G.image_bdry, ← Metric.closedBall_sdiff_ball]
    ext p; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨(h3 z).2 hz.1, fun h => hz.2 ((h4 z).1 h)⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have h5 : HydroBdry.T q ∈ closure disc := by rw [← HydroBdry.T_image_half, ← HydroBdry.T.image_closure]; exact mem_image_of_mem _ hq.1
      obtain ⟨z, hz, e⟩ := SphereRiemann.closure_disc_subset h5
      have e' : HydroBdry.T.symm (pt z) = q := by rw [show pt z = _ from e, HydroBdry.T.symm_apply_apply]
      exact ⟨z, ⟨hz, fun h => hq.2 (e' ▸ (h4 z).2 h)⟩, by simp only [e']⟩

section Two
variable {s : Side} {b a : Curve} {U₁ U₂ : Region} {f₁ f₂ : SphereMap}

/-- The two sides of the loop: the bank decides. -/
theorem sides_ne (hb : b.Simple) (ha : a.Simple) (hd : Disjoint b.openTrace a.openTrace) (G₁ : Gap s b a U₁ f₁) (G₂ : Gap s a b U₂ f₂) : U₁ ≠ U₂ := by
  rintro rfl
  obtain ⟨M, hM, hMh⟩ := exists_toPole b.start
  have hp : pole ∉ M '' U₁ := by
    rintro ⟨y, hy, h⟩
    exact G₁.off (M.injective (h.trans hM.symm) ▸ hy) (Or.inl (start_mem b))
  have c1 : ChordChart (M ∘ f₁) (M '' U₁) (M b.start) (M b.finish) := ⟨P642.half_post G₁.ext hMh, congrArg M G₁.chart.2.1, congrArg M G₁.chart.2.2⟩
  have c2 : ChordChart (M ∘ f₂) (M '' U₁) (M b.start) (M b.finish) :=
    ⟨P642.half_post G₂.ext hMh, congrArg M (G₂.chart.2.1.trans G₁.start), congrArg M (G₂.chart.2.2.trans G₁.finish)⟩
  have hi := G₂.inj ha hb hd.symm
  obtain ⟨t, ht, e⟩ := N13_1Fin.chord_unique hp c1 c2
    (fun p hp h => hi hp N17_2Chart.pt_zero_mem ((M.injective h).trans (G₂.chart.2.1.trans G₁.start).symm))
    (fun p hp h => hi hp N17_2Chart.pole_mem ((M.injective h).trans (G₂.chart.2.2.trans G₁.finish).symm))
  have hx : (s.sign : ℝ) ∈ s.ray := by cases s <;> simp [Side.ray, Side.sign]
  have h1 : f₁ (realPt s.sign) ∈ b.openTrace := G₁.bank ▸ mem_image_of_mem f₁ ⟨_, hx, rfl⟩
  have h2 : f₁ (realPt s.sign) = f₂ (realPt (t * s.sign)) := M.injective (by
    have := e (ray_mem s ⟨_, hx, rfl⟩)
    simpa [N17_2Chart.aff_pt, realPt] using this)
  have h3 : f₂ (realPt (t * s.sign)) ∈ a.openTrace := by
    rw [← G₂.bank]
    refine mem_image_of_mem f₂ ⟨t * s.sign, ?_, rfl⟩
    show 0 < s.sign * (t * s.sign)
    have : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
    nlinarith
  exact disjoint_left.1 hd h1 (h2 ▸ h3)

theorem comp_disj {A U V : Set Sph} (hU : IsComp A U) (hV : IsComp A V) (h : U ≠ V) : Disjoint U V := by
  obtain ⟨x, -, rfl⟩ := hU; obtain ⟨y, -, rfl⟩ := hV
  refine disjoint_left.2 fun z h1 h2 => h ?_
  rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]

theorem sides_disj (hb : b.Simple) (ha : a.Simple) (hd : Disjoint b.openTrace a.openTrace) (G₁ : Gap s b a U₁ f₁) (G₂ : Gap s a b U₂ f₂) :
    Disjoint U₁ U₂ := comp_disj G₁.comp (by rw [union_comm]; exact G₂.comp) (sides_ne hb ha hd G₁ G₂)

theorem sides_fill (hb : b.Simple) (ha : a.Simple) (hd : Disjoint b.openTrace a.openTrace) (G₁ : Gap s b a U₁ f₁) (G₂ : Gap s a b U₂ f₂) :
    U₁ ∪ U₂ = (b.trace ∪ a.trace)ᶜ :=
  P639.fill (G₁.cell hb ha hd) (by rw [union_comm]; exact G₂.cell ha hb hd.symm) G₁.isOpen G₂.isOpen (sides_disj hb ha hd G₁ G₂)

end Two
end CriticalFK.P636
