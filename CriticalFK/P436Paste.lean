import CriticalFK.P436Glue

/-! P436, part 4: `MoT.S12E1.arcs_match` and `MoT.S12E2` parts A to C for `S41.Weldable2`: the pasted map is a dilation.
The chords are removable as a PAIR (`S41.PairRem`): the pasted map carries the first chord into the second one. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S12E2
open IGBlueprint.Lib.N5_3Fin (shore contacts contact_order height_inj shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf)
open CriticalFK.S41 (Weldable2 bank PairRem)
open scoped ENNReal Classical

namespace CriticalFK.P436

variable {x y : Weld} {s : Side} {p p' q : Piece}

/-- **12-E1.** Two configurations of §12.2 with the same two ordered chains. The maps of the chord and of the two
real rays which preserve the lengths agree on the intersections: they are one homeomorphism `φ` of the union of the
three arcs, ends included. The components correspond, and on their boundaries `φ` is the change of charts. -/
theorem arcs_match {x y : Weld} (hx : Weldable2 x)
    (hy : Weldable2 y) (h : x.sides 2 = y.sides 2) :
    ∃ (φ : SphereMap) (τ ρ : ℝ → ℝ), ArcMatch x y φ τ ρ ∧ PieceMatch 2 x y φ := by
  have hl := exists_lists hx hy h
  have hX := arc_all hx none
  have hY := arc_all hy none
  have hT := total_eq hx hy hl none
  refine ⟨glue x y, sh x y none, rho x y, ?_, fun s => ?_⟩
  · exact
      { cont := glue_cont hx hy hl
        bij := glue_bij hx hy hl
        zero := glue_zero hx hy hl
        top := glue_top hx hy hl
        time_mono := sh_mono hx hy hl none
        time_cont := shift_cont hX hY hT
        time_onto := shift_onto hX hY hT
        chord := fun t ht => glue_run hx hy hl none ht
        seam := fun t ht => by
          have h1 := (shift_spec hX hY hT ht).2
          rw [len, len, N_chord, N_chord] at h1
          exact h1
        real_mono := rho_mono hx hy hl
        real_cont := (rho_mono hx hy hl).monotone.continuous_of_surjective (rho_onto hx hy hl)
        real_onto := rho_onto hx hy hl
        real_zero := rho_zero hx hy hl
        real := rho_glue hx hy hl
        ray := fun s a ha => rho_ray hx hy hl s ha
        seam_map := glue_seam hx hy hl
        ray_map := rho_map hx hy hl }
  · obtain ⟨J, P, Q, hL⟩ := hl s
    exact ⟨J, P, Q, fun m hm => ⟨hL.left m hm, hL.right m hm, hL.field m hm, glue_piece hx hy hl hL hm⟩,
      hL.allL, hL.allR, hL.injL, hL.injR⟩

variable {φ : SphereMap} {τ ρ : ℝ → ℝ} {ι : Type}

section Small
attribute [local instance] Lib.CurveBorel.sphMetric
attribute [local irreducible] sdist

/-- **Only finitely many components are large.** -/
theorem pieces_small {x : Weld} (hx : Weldable2 x) {ι : Type} {P : ι → Piece}
    (hP : ∀ i, ∃ s, S12E1.PieceOf x s (P i)) (hi : Function.Injective fun i => (P i).U) {ε : ℝ} (hε : 0 < ε) :
    {i | ¬ ∀ u ∈ closure (P i).U, ∀ v ∈ closure (P i).U, dist u v ≤ ε}.Finite := by
  have h1 := (S12G.small_side (good hx) .left hε).union (S12G.small_side (good hx) .right hε)
  refine Set.Finite.of_finite_image (f := fun i => (P i).U) ((h1.image (pt '' ·)).subset ?_) hi.injOn
  rintro _ ⟨i, hn, rfl⟩
  obtain ⟨s, hs⟩ := hP i
  obtain ⟨q, hq, hqs, hU, -⟩ := piece_pocket hx hs
  have hd : ε < sDiam (pt '' points q.dom) := by
    by_contra hc
    refine hn (dist_closure ?_)
    rw [← hU]; exact not_lt.1 hc
  refine ⟨points q.dom, ?_, hU⟩
  cases s
  · exact Or.inl ⟨⟨q, hq, hqs, rfl⟩, hd⟩
  · exact Or.inr ⟨⟨q, hq, hqs, rfl⟩, hd⟩

end Small

variable {P Q : ι → Piece}

theorem arcs_sub (hx : Weldable2 x) : arcs x ⊆ closure half := by
  rintro z (h | rfl | ⟨a, rfl⟩)
  · exact hx.chord.2.2 h
  · exact Lib.N1_1.pole_mem_closure_half
  · exact Lib.N9_8.realPt_mem_closure_half a

theorem exists_paired (hx : Weldable2 x) (hy : Weldable2 y) (h : PieceMatch 2 x y φ) :
    ∃ (ι : Type) (_ : Countable ι) (P Q : ι → Piece), Paired 2 x y φ P Q := by
  choose J p q h1 h2 h3 h4 h5 using h
  have inj : ∀ {x : Weld} {p : Side → ℕ → Piece}, Weldable2 x →
      (∀ s, ∀ m ∈ J s, PieceOf x s (p s m)) → (∀ s, InjOn (fun m => (p s m).U) (J s)) →
      Function.Injective fun i : Σ s, J s => (p i.1 i.2).U := by
    rintro x p hx hp hi ⟨s, m, hm⟩ ⟨s', m', hm'⟩ e
    obtain rfl := side_unique hx (hp s m hm) (hp s' m' hm') e
    obtain rfl := hi s hm hm' e
    rfl
  refine ⟨Σ s, J s, inferInstance, fun i => p i.1 i.2, fun i => q i.1 i.2, ?_⟩
  exact
    { left := fun i => ⟨i.1, (h1 i.1 i.2 i.2.2).1⟩
      right := fun i => ⟨i.1, (h1 i.1 i.2 i.2.2).2.1⟩
      field := fun i => (h1 i.1 i.2 i.2.2).2.2.1
      bdry := fun i => (h1 i.1 i.2 i.2.2).2.2.2
      injL := inj hx (fun s m hm => (h1 s m hm).1) h4
      injR := inj hy (fun s m hm => (h1 s m hm).2.1) h5
      coverL := fun U hU => by
        obtain ⟨s, p', hp', rfl⟩ := hx.pieces U hU
        obtain ⟨m, hm, e⟩ := h2 s p' hp'
        exact ⟨⟨s, m, hm⟩, e⟩
      coverR := fun U hU => by
        obtain ⟨s, p', hp', rfl⟩ := hy.pieces U hU
        obtain ⟨m, hm, e⟩ := h3 s p' hp'
        exact ⟨⟨s, m, hm⟩, e⟩ }

section
variable (hx : Weldable2 x) (hy : Weldable2 y) (hφ : ArcMatch x y φ τ ρ) (hP : Paired 2 x y φ P Q)
include hP

include hx in
theorem cover : closure half = arcs x ∪ ⋃ i, (P i).F '' closure half := by
  refine Subset.antisymm (fun z hz => ?_) (union_subset (arcs_sub hx) (iUnion_subset fun i => ?_))
  · by_cases h : z ∈ arcs x
    · exact Or.inl h
    have hh : z ∈ half := by
      rcases Lib.N53_1Fin.closure_half_cases hz with h' | rfl | ⟨r, rfl⟩
      · exact h'
      · exact absurd (Or.inr (Or.inl rfl)) h
      · exact absurd (Or.inr (Or.inr ⟨r, rfl⟩)) h
    obtain ⟨i, hi⟩ := in_piece hP hh fun h' => h (Or.inl h')
    obtain ⟨s, hs⟩ := hP.left i
    obtain ⟨_, _, c⟩ := piece_chart hs
    exact Or.inr (mem_iUnion.2 ⟨i, chart_closure c ▸ subset_closure hi⟩)
  · obtain ⟨s, hs⟩ := hP.left i
    obtain ⟨_, _, c⟩ := piece_chart hs
    rw [chart_closure c]
    exact closure_mono fun z hz => (piece_sub hs hz).1

include hx hy hφ in
/-- **The pasted map is continuous on the closed half-plane.** -/
theorem paste_continuous : ContinuousOn (paste x φ P Q) (closure half) := by
  let _ : MetricSpace Sph := Lib.CurveBorel.sphMetric
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  rw [cover hx hP]
  have cl : ∀ i, (P i).F '' closure half = closure (P i).U := fun i => by
    obtain ⟨s, hs⟩ := hP.left i
    obtain ⟨_, _, c⟩ := piece_chart hs
    exact chart_closure c
  refine paste_cont (arcs_closed x) (fun i => cl i ▸ isClosed_closure) (hφ.cont.congr fun z hz => paste_arcs hz)
    (fun i => ?_) (fun i => ?_) (fun ε hε => ?_) fun ε hε => ?_
  · obtain ⟨s, hs⟩ := hP.left i
    obtain ⟨t, ht⟩ := hP.right i
    obtain ⟨_, _, c1⟩ := piece_chart hs
    obtain ⟨_, _, c2⟩ := piece_chart ht
    exact cont_image hK c1.1.2 (c2.1.2.congr fun w hw => paste_piece hφ hP i hw)
  · obtain ⟨s, hs⟩ := hP.left i
    exact ⟨_, mem_image_of_mem _ Lib.N1_1.pole_mem_closure_half, piece_bdry hs Lib.N1_1.pole_mem_closure_half pole_not_half⟩
  · refine (pieces_small hx hP.left hP.injL hε).subset fun i hi h => hi ?_
    rw [cl i]; exact h
  · refine (pieces_small hy hP.right hP.injR hε).subset fun i hi h => hi ?_
    obtain ⟨t, ht⟩ := hP.right i
    obtain ⟨_, _, c2⟩ := piece_chart ht
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [paste_piece hφ hP i hu, paste_piece hφ hP i hv]
    exact h _ (closure_chart c2 hu) _ (closure_chart c2 hv)

end

/-- On the arcs, exactly the points of the open half-plane go to points of the open half-plane. -/
theorem arcs_half_iff (hx : Weldable2 x) (hy : Weldable2 y) (hφ : ArcMatch x y φ τ ρ) {z : Sph}
    (hz : z ∈ arcs x) : φ z ∈ half ↔ z ∈ half := by
  constructor
  · intro h
    rcases Lib.N53_1Fin.closure_half_cases (arcs_sub hx hz) with h' | rfl | ⟨a, rfl⟩
    · exact h'
    · rw [hφ.top] at h; exact absurd h pole_not_half
    · rw [hφ.real] at h; exact absurd h (real_not_half _)
  · intro h
    rcases Lib.N53_1Fin.closure_half_cases (arcs_sub hy (hφ.bij.mapsTo hz)) with h' | h' | ⟨b, h'⟩
    · exact h'
    · exact absurd (hφ.bij.injOn hz (Or.inr (Or.inl rfl)) (h'.trans hφ.top.symm) ▸ h) pole_not_half
    · obtain ⟨a, rfl⟩ := hφ.real_onto b
      exact absurd (hφ.bij.injOn hz (Or.inr (Or.inr ⟨a, rfl⟩)) (h'.trans (hφ.real a).symm) ▸ h) (real_not_half a)

variable (hx : Weldable2 x) (hy : Weldable2 y) (hφ : ArcMatch x y φ τ ρ) (hP : Paired 2 x y φ P Q)
include hx hy hφ hP

/-- **The pasted map is a bijection of the open half-plane.** -/
theorem paste_half : BijOn (paste x φ P Q) half half := by
  -- a point of the half-plane is on the chord or in a component, and so is its image
  have cases' : ∀ z ∈ half, (z ∈ arcs x ∧ paste x φ P Q z = φ z) ∨
      ∃ i, ∃ w ∈ half, z = (P i).F w ∧ paste x φ P Q z = (Q i).F w ∧ (Q i).F w ∈ (Q i).U := by
    intro z hz
    by_cases h : z ∈ x.c.trace
    · exact Or.inl ⟨Or.inl h, paste_arcs (Or.inl h)⟩
    · obtain ⟨i, hi⟩ := in_piece hP hz h
      obtain ⟨s, hs⟩ := hP.left i
      obtain ⟨t, ht⟩ := hP.right i
      obtain ⟨_, _, c1⟩ := piece_chart hs
      obtain ⟨_, _, c2⟩ := piece_chart ht
      obtain ⟨w, hw, rfl⟩ := c1.1.1.2.2.1.surjOn hi
      exact Or.inr ⟨i, w, hw, rfl, paste_piece hφ hP i (subset_closure hw), c2.1.1.2.2.1.mapsTo hw⟩
  have off : ∀ i, ∀ z ∈ (Q i).U, z ∉ arcs y := fun i z hz => by
    obtain ⟨t, ht⟩ := hP.right i
    exact piece_off ht hz
  refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun v hv => ?_⟩
  · rcases cases' z hz with ⟨h, e⟩ | ⟨i, w, hw, -, e, h⟩
    · rw [e]; exact (arcs_half_iff hx hy hφ h).2 hz
    · obtain ⟨t, ht⟩ := hP.right i
      rw [e]; exact (piece_sub ht h).1
  · rcases cases' z hz with ⟨h, e1⟩ | ⟨i, w, hw, e0, e1, h⟩ <;>
      rcases cases' z' hz' with ⟨h', e1'⟩ | ⟨j, w', hw', e0', e1', h'⟩ <;> rw [e1, e1'] at e
    · exact hφ.bij.injOn h h' e
    · exact absurd (e ▸ hφ.bij.mapsTo h) (off j _ h')
    · exact absurd (e ▸ hφ.bij.mapsTo h') (off i _ h)
    · obtain rfl := disjR hP h (e ▸ h')
      obtain ⟨t, ht⟩ := hP.right i
      obtain ⟨_, _, c2⟩ := piece_chart ht
      rw [e0, e0', c2.1.1.2.2.1.injOn hw hw' e]
  · by_cases h : v ∈ y.c.trace
    · obtain ⟨z, hz, e⟩ := hφ.bij.surjOn (Or.inl h : v ∈ arcs y)
      exact ⟨z, (arcs_half_iff hx hy hφ hz).1 (e ▸ hv), (paste_arcs hz).trans e⟩
    · obtain ⟨i, hi⟩ := in_piece' hP hv h
      obtain ⟨s, hs⟩ := hP.left i
      obtain ⟨t, ht⟩ := hP.right i
      obtain ⟨_, _, c1⟩ := piece_chart hs
      obtain ⟨_, _, c2⟩ := piece_chart ht
      obtain ⟨w, hw, rfl⟩ := c2.1.1.2.2.1.surjOn hi
      exact ⟨(P i).F w, (piece_sub hs (c1.1.1.2.2.1.mapsTo hw)).1, paste_piece hφ hP i (subset_closure hw)⟩

/-- **The pasted map is a conformal map of the half-plane which fixes `0` and `∞`.** -/
theorem paste_chart (hr : PairRem H x.c.finiteTrace y.c.finiteTrace) : ChordChart (paste x φ P Q) half (pt 0) pole := by
  have hb := paste_half hx hy hφ hP
  have hc := paste_continuous hx hy hφ hP
  have hl : ∀ z ∈ H, paste x φ P Q (pt z) = pt (localCoord (paste x φ P Q) z) := fun z hz => by
    obtain ⟨w, -, hw⟩ := hb.mapsTo (S13C0.pt_mem.2 hz)
    simp only [localCoord, Function.comp_apply, ← hw]; rfl
  have hcont : ContinuousOn (localCoord (paste x φ P Q)) H := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
    refine ((hc.mono subset_closure).comp (f := pt) OnePoint.continuous_coe.continuousOn
      fun z hz => S13C0.pt_mem.2 hz).congr fun z hz => (hl z hz).symm
  have hinj : InjOn (localCoord (paste x φ P Q)) H := fun z hz w hw e =>
    OnePoint.coe_injective (hb.injOn (S13C0.pt_mem.2 hz) (S13C0.pt_mem.2 hw)
      ((hl z hz).trans ((congrArg pt e).trans (hl w hw).symm)))
  have hmap : MapsTo (localCoord (paste x φ P Q)) (H ∩ x.c.finiteTrace) y.c.finiteTrace := by
    rintro z ⟨hz, hzc⟩
    have hzt : pt z ∈ x.c.trace := hzc
    obtain ⟨t, ht, e⟩ := id hzt
    show pt (localCoord (paste x φ P Q) z) ∈ y.c.trace
    rw [← hl z hz, paste_arcs (Or.inl hzt), ← e, hφ.chord t ht]
    exact ⟨τ t, hφ.time_onto.subset (mem_image_of_mem τ ht), rfl⟩
  have hd := hr H Subset.rfl QuantumZipper.isOpen_H _ hcont hinj hmap (paste_diff hφ hP)
  refine ⟨⟨⟨Lib.N1_2.isRegion_half, Lib.N1_2.isRegion_half, hb, hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩, ?_, ?_⟩
  · exact (hd z (S13C0.pt_mem.1 hz)).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (S13C0.pt_mem.1 hz))
  · rw [paste_arcs (Or.inr (Or.inr ⟨0, by simp [realPt]⟩)), hφ.zero]
  · rw [paste_arcs (Or.inr (Or.inl rfl)), hφ.top]

/-- **The pasted map is a dilation.** -/
theorem paste_dilation (hr : PairRem H x.c.finiteTrace y.c.finiteTrace) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ closure half, paste x φ P Q z = dilation b z := by
  have hc := paste_chart hx hy hφ hP hr
  have hi : ChordChart (id : SphereMap) half (pt 0) pole :=
    ⟨⟨⟨Lib.N1_2.isRegion_half, Lib.N1_2.isRegion_half, bijOn_id _, continuousOn_id, fun z _ _ => differentiableAt_id⟩,
      continuousOn_id⟩, rfl, rfl⟩
  obtain ⟨a, b, c, d, hdet, h1, h2⟩ := S13C0.exists_mobius hc hi pole_not_half
  have h3 : ∀ t : ℝ, c * t + d ≠ 0 → ρ t = (a * t + b) / (c * t + d) := fun t ht => by
    have := h2 t ht
    rw [paste_arcs (Or.inr (Or.inr ⟨t, rfl⟩)), hφ.real] at this
    exact Lib.N4_5D.realPt_inj this
  have h4 : ∀ t, c * t + d ≠ 0 → (a * t + b) * (c * t + d) = ρ t * (c * t + d) ^ 2 := fun t ht => by
    rw [h3 t ht]; field_simp
  obtain ⟨rfl, rfl, hpos⟩ := S13C0.mobius_dilation hdet
    (fun t ht => by
      by_cases h : c * t + d = 0
      · rw [h, mul_zero]
      · rw [h4 t h]
        exact mul_nonpos_of_nonpos_of_nonneg (hφ.real_zero ▸ hφ.real_mono.monotone ht.le) (sq_nonneg _))
    (fun t ht => by
      by_cases h : c * t + d = 0
      · rw [h, mul_zero]
      · rw [h4 t h]
        exact mul_nonneg (hφ.real_zero ▸ hφ.real_mono.monotone (le_of_lt ht)) (sq_nonneg _))
  refine ⟨a / d, hpos, ?_⟩
  have e : EqOn (paste x φ P Q) (dilation (a / d)) half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [h1 z hz]
    show pt _ = pt _
    congr 1
    push_cast
    ring
  exact e.of_subset_closure hc.1.2 (Lib.N17_2Rev.continuous_dilation hpos).continuousOn subset_closure Subset.rfl

end CriticalFK.P436
