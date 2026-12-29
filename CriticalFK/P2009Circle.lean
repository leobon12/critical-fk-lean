import CriticalFK.P2009Chart

/-! P2009: TWO CHARTS OF ONE DISK: round every point there is a circle of small radius in the first chart, over which connected compact
sets are small in the second chart (`chart_level`). The radius has bounds which do not depend on the disk. -/
noncomputable section
open Set Filter Topology Metric
open scoped Real
namespace CriticalFK.P2009
open ST1 I01 S03 P490 P579 P1491

/-- Two charts of one disk with cell `C`, known on each of its triangles and on its sides. -/
structure TwoCharts {k m m' : ℕ+} (M : Decorated k) (σ : Rotation m) (σ' : Rotation m') (C : Set (FlagSphere M.1.val))
    (a : FlagSphere M.1.val → Sphere) (a' : FlagSphere M.1.val → Sphere) (φ : FlagSphere σ → Sphere) (φ' : FlagSphere σ' → Sphere) (Fl : Set (Flag k)) : Prop where
  conf : IsConformalUniformization σ φ
  conf' : IsConformalUniformization σ' φ'
  inj : InjOn a C
  inj' : InjOn a' C
  cont : ContinuousOn a C
  cont' : ContinuousOn a' C
  sub : ∀ t ∈ Fl, range (flagInclusion M.1.val t) ⊆ C
  flag : ∃ tw, ∀ t ∈ Fl, ∃ u u', ∀ p, a (flagInclusion M.1.val t p) = φ (flagInclusion σ u (gt tw p)) ∧
    a' (flagInclusion M.1.val t p) = φ' (flagInclusion σ' u' p)
  rest : ∀ x ∈ C, (∃ t ∈ Fl, ∃ p, x = flagInclusion M.1.val t p) ∨ a x ∈ φ '' rimPts σ

theorem gt_gt (tw : Bool) (p : Triangle) : gt tw (gt tw p) = p := by
  cases tw
  · rfl
  · exact P1817.turn_turn p

theorem gt_interior (tw : Bool) {p : Triangle} : (∀ i, 0 < barycentric (gt tw p) i) ↔ ∀ i, 0 < barycentric p i := by
  cases tw
  · exact Iff.rfl
  · have key : ∀ p : Triangle, (∀ i, 0 < barycentric p i) → ∀ i, 0 < barycentric (P1817.turn p) i := by
      intro p h i
      obtain ⟨⟨x, y⟩, h1, h2, h3⟩ := p
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp [barycentric] at h0 h1 h2
      fin_cases i <;> simp [barycentric, P1817.turn] <;> linarith
    exact ⟨fun h => by have := key _ h; rwa [show P1817.turn (gt true p) = p from P1817.turn_turn p] at this, key p⟩

theorem kap_gt_sim (tw b b' : Bool) : ∃ f, Sim f ∧ ∀ p, kap b' (gt tw p) = f (kap b p) := by
  cases tw
  · exact kap_sim b b'
  · exact kap_turn_sim b b'

theorem Sim.cont {f : ℂ → ℂ} (h : Sim f) : Continuous f := by
  obtain ⟨α, β, h | h⟩ := h
  · rw [show f = fun w => α * w + β from funext h]; fun_prop
  · rw [show f = fun w => α * star w + β from funext h]; fun_prop

theorem Sim.kind {f : ℂ → ℂ} (h : Sim f) {v : ℂ → ℂ} {D : Set ℂ} (hv : ∀ w ∈ D, DifferentiableAt ℂ v (f w)) :
    DifferentiableOn ℂ (v ∘ f) D ∨ DifferentiableOn ℂ (bar (v ∘ f)) D := by
  obtain ⟨α, β, h | h⟩ := h
  · left
    intro w hw
    have h1 := hv w hw
    have h2 : DifferentiableAt ℂ f w := by rw [show f = fun w => α * w + β from funext h]; fun_prop
    exact (h1.comp w h2).differentiableWithinAt
  · right
    intro w hw
    have h1 := hv w hw
    let g : ℂ → ℂ := fun w => star α * w + star β
    have hg : ∀ w, star (g w) = f w := fun w => by simp only [g]; rw [h, star_add, star_mul', star_star, star_star]
    have h2 : DifferentiableAt ℂ (star ∘ v ∘ star) (g w) := by
      have := DifferentiableAt.star_star (𝕜 := ℂ) (f := v) (z := star (g w)) (by rw [hg]; exact h1)
      rw [star_star] at this
      exact this
    have h3 : bar (v ∘ f) = (star ∘ v ∘ star) ∘ g := funext fun w => by
      change star (v (f w)) = star (v (star (g w))); rw [hg]
    rw [h3]
    exact (h2.comp w (by simp only [g]; fun_prop)).differentiableWithinAt

theorem coord_cont {b : Bool} {x : Sphere} (h : x ∈ sphereChartDomain b) : ContinuousAt (sphereCoordinate b) x := by
  cases b
  · exact P30.continuousAt_val h
  · have h1 : sphereCoordinate true = fun q => P30.val (IGBlueprint.invert q) := funext fun q => P266.coordinate_true' q
    have h2 : IGBlueprint.invert x ≠ IGBlueprint.pole := by
      induction x using OnePoint.rec with
      | infty => exact OnePoint.coe_ne_infty _
      | coe w =>
        have hw0 : w ≠ 0 := fun h0 => h (by rw [h0]; rfl)
        change (if w = 0 then IGBlueprint.pole else IGBlueprint.pt w⁻¹) ≠ _
        rw [ite_eq_right hw0]; exact OnePoint.coe_ne_infty _
    rw [h1]
    exact (P30.continuousAt_val h2).comp IGBlueprint.Lib.SphereTopology.continuous_invert.continuousAt

theorem isOpen_dom (b : Bool) : IsOpen (sphereChartDomain b) := by
  cases b <;> exact isOpen_compl_singleton

section Pieces
variable {k m m' : ℕ+} {M : Decorated k} {σ : Rotation m} {σ' : Rotation m'} {C : Set (FlagSphere M.1.val)}
  {a : FlagSphere M.1.val → Sphere} {a' : FlagSphere M.1.val → Sphere} {φ : FlagSphere σ → Sphere} {φ' : FlagSphere σ' → Sphere} {Fl : Set (Flag k)}

/-- One triangle. -/
theorem TwoCharts.piece (H : TwoCharts M σ σ' C a a' φ φ' Fl) (b : Bool) (t : Fl) : ∃ (D : Set ℂ) (α β : ℂ → ℂ), IsOpen D ∧ DifferentiableOn ℂ α D ∧
    (DifferentiableOn ℂ β D ∨ DifferentiableOn ℂ (bar β) D) ∧
    (∀ w ∈ D, ∃ p, (∀ w' ∈ D, α w' = α w → w' = w) ∧ a (flagInclusion M.1.val t p) ∈ sphereChartDomain b ∧ a' (flagInclusion M.1.val t p) ∈ sphereChartDomain false ∧
      α w = sphereCoordinate b (a (flagInclusion M.1.val t p)) ∧ β w = sphereCoordinate false (a' (flagInclusion M.1.val t p))) ∧
    ∀ p, (∀ i, 0 < barycentric p i) → a (flagInclusion M.1.val t p) ∈ sphereChartDomain b → a' (flagInclusion M.1.val t p) ∈ sphereChartDomain false →
      ∃ w ∈ D, α w = sphereCoordinate b (a (flagInclusion M.1.val t p)) := by
  obtain ⟨tw, hfl⟩ := H.flag
  obtain ⟨u, u', hu⟩ := hfl t t.2
  obtain ⟨A, A1, A2, A3⟩ := inner H.conf u
  obtain ⟨B, B1, B2, B3⟩ := inner H.conf' u'
  obtain ⟨f, f1, f2⟩ := kap_gt_sim tw u.2 u'.2
  -- a point of the plane triangle comes from a point of the flag
  have pts : ∀ w ∈ Del, ∃ p, (∀ i, 0 < barycentric p i) ∧ w = kap u.2 (gt tw p) ∧ f w = kap u'.2 p ∧
      A w = a (flagInclusion M.1.val t p) ∧ B (f w) = a' (flagInclusion M.1.val t p) := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := Del_kap u.2 hw
    have hq' := (gt_interior tw).2 hq
    have e : f (kap u.2 q) = kap u'.2 (gt tw q) := (f2 q).symm
    refine ⟨gt tw q, hq', by rw [gt_gt], e, ?_, ?_⟩
    · rw [(hu _).1, gt_gt, A3 q hq]
    · rw [e, B3 _ hq', (hu _).2]
  have back : ∀ p, (∀ i, 0 < barycentric p i) → kap u.2 (gt tw p) ∈ Del ∧ A (kap u.2 (gt tw p)) = a (flagInclusion M.1.val t p) ∧
      B (f (kap u.2 (gt tw p))) = a' (flagInclusion M.1.val t p) := fun p hp => by
    have hp' := (gt_interior tw).2 hp
    refine ⟨kap_mem hp', by rw [A3 _ hp', (hu _).1], ?_⟩
    rw [← f2, gt_gt, B3 _ hp, (hu _).2]
  have fDel : MapsTo f Del Del := fun w hw => by
    obtain ⟨p, h1, -, h3, -⟩ := pts w hw
    rw [h3]; exact kap_mem h1
  have hD : IsOpen (Del ∩ A ⁻¹' sphereChartDomain b ∩ (B ∘ f) ⁻¹' sphereChartDomain false) := by
    have h1 := A1.isOpen_inter_preimage isOpen_Del (isOpen_dom b)
    have h2 := (B1.comp f1.cont.continuousOn fDel).isOpen_inter_preimage isOpen_Del (isOpen_dom false)
    convert h1.inter h2 using 1
    ext w; simp only [mem_inter_iff]; tauto
  refine ⟨_, fun w => sphereCoordinate b (A w), (fun w => sphereCoordinate false (B w)) ∘ f, hD, fun w hw => (A2 b w hw.1.1 hw.1.2).differentiableWithinAt,
    f1.kind fun w hw => B2 false (f w) (fDel hw.1.1) hw.2, ?_, ?_⟩
  · intro w hw
    obtain ⟨p, h1, h2, h3, h4, h5⟩ := pts w hw.1.1
    refine ⟨p, fun w' hw' he => ?_, h4 ▸ hw.1.2, h5 ▸ hw.2, congrArg _ h4, congrArg _ h5⟩
    obtain ⟨p', h1', h2', h3', h4', h5'⟩ := pts w' hw'.1.1
    have h6 := coord_inj hw'.1.2 hw.1.2 he
    rw [h4, h4'] at h6
    have h7 := H.inj (H.sub t t.2 ⟨p', rfl⟩) (H.sub t t.2 ⟨p, rfl⟩) h6
    rw [h2, h2', P1742.share_bary M h7]
  · intro p hp h1 h2
    obtain ⟨b1, b2, b3⟩ := back p hp
    exact ⟨_, ⟨⟨b1, show A (kap u.2 (gt tw p)) ∈ sphereChartDomain b from b2 ▸ h1⟩, show B (f (kap u.2 (gt tw p))) ∈ sphereChartDomain false from b3 ▸ h2⟩, congrArg _ b2⟩

/-- The map from the first to the second chart. -/
theorem TwoCharts.map (H : TwoCharts M σ σ' C a a' φ φ' Fl) (b : Bool) : ∃ (G : ℂ → ℂ) (U U' E : Set ℂ), IsOpen U ∧ DifferentiableOn ℂ G U ∧
    IsOpen U' ∧ DifferentiableOn ℂ (bar G) U' ∧ InjOn G (U ∪ U') ∧ Thin E ∧
    (∀ x ∈ C, a x ∈ sphereChartDomain b → sphereCoordinate b (a x) ∈ U ∪ U' ∪ E) ∧
    ∀ x ∈ C, a x ∈ sphereChartDomain b → sphereCoordinate b (a x) ∈ U ∪ U' → a' x = IGBlueprint.pt (G (sphereCoordinate b (a x))) := by
  choose D α β h1 h2 h3 h4 h5 using H.piece b
  have hx : ∀ t : Fl, ∀ p, flagInclusion M.1.val t p ∈ C := fun t p => H.sub t t.2 ⟨p, rfl⟩
  obtain ⟨G, U, U', g1, g2, g3, g4, g5, g6, g7⟩ := patch' (D := D) (a := α) (b := β) h1 h2 (fun t w hw w' hw' he => by
      obtain ⟨p, h6, -⟩ := h4 t w' hw'
      exact h6 w hw he) h3 (fun s t w hw w' hw' => by
      obtain ⟨p, -, i1, i2, i3, i4⟩ := h4 s w hw
      obtain ⟨p', -, j1, j2, j3, j4⟩ := h4 t w' hw'
      rw [i3, i4, j3, j4]
      constructor
      · intro he; rw [H.inj (hx s p) (hx t p') (coord_inj i1 j1 he)]
      · intro he; rw [H.inj' (hx s p) (hx t p') (coord_inj i2 j2 he)])
  refine ⟨G, U, U', sphereCoordinate b '' (φ '' rimPts σ) ∪ (fun x => sphereCoordinate b (a x)) '' {x | x ∈ C ∧ a' x ∉ sphereChartDomain false},
    g1, g2, g3, g4, g5, (thin_sides H.conf b).union (.of_countable (Set.Countable.image (Set.Subsingleton.countable ?_) _)), ?_, ?_⟩
  · intro x hx y hy
    have e1 : a' x = sphereInfinity := by simpa [sphereChartDomain] using hx.2
    have e2 : a' y = sphereInfinity := by simpa [sphereChartDomain] using hy.2
    exact H.inj' hx.1 hy.1 (e1.trans e2.symm)
  · intro x hxC hxb
    by_cases hb : a' x ∈ sphereChartDomain false
    swap
    · exact .inr (.inr ⟨x, ⟨hxC, hb⟩, rfl⟩)
    rcases H.rest x hxC with ⟨t, ht, p, rfl⟩ | hr
    swap
    · exact .inr (.inl (mem_image_of_mem _ hr))
    by_cases hp : ∀ i, 0 < barycentric p i
    · obtain ⟨w, hw, he⟩ := h5 ⟨t, ht⟩ p hp hxb hb
      rw [← he]; exact .inl (g6 _ w hw).1
    · obtain ⟨tw, hfl⟩ := H.flag
      obtain ⟨u, u', hu⟩ := hfl t ht
      exact .inr (.inl ⟨_, ⟨_, ⟨u, gt tw p, fun h => hp ((gt_interior tw).1 h), rfl⟩, (hu p).1.symm⟩, rfl⟩)
  · intro x hxC hxb hxU
    obtain ⟨t, w, hw, he⟩ := g7 _ hxU
    obtain ⟨p, -, i1, i2, i3, i4⟩ := h4 t w hw
    have e1 : flagInclusion M.1.val t p = x := H.inj (hx t p) hxC (coord_inj i1 hxb (i3.symm.trans he))
    rw [← he, (g6 t w hw).2, i4, e1]
    rw [e1] at i2
    exact (P30.pt_val i2).symm

end Pieces

/-- **A circle in the first chart which is short in the second chart.** -/
theorem chart_level {ε : ℝ} (hε : 0 < ε) : ∃ ρ₀ > 0, ρ₀ < 1 ∧ ∀ ρ, 0 < ρ → ρ < ρ₀ → ∀ {k m m' : ℕ+} {M : Decorated k} {σ : Rotation m} {σ' : Rotation m'}
    {C : Set (FlagSphere M.1.val)} {a : FlagSphere M.1.val → Sphere} {a' : FlagSphere M.1.val → Sphere} {φ : FlagSphere σ → Sphere}
    {φ' : FlagSphere σ' → Sphere} {Fl : Set (Flag k)}, TwoCharts M σ σ' C a a' φ φ' Fl → ∀ (b : Bool) (ζ : ℂ), ∃ r ∈ Ioo (ρ ^ 2) ρ, ∀ S ⊆ C, IsCompact S →
      IsPreconnected S → (∀ x ∈ S, a x ∈ sphereChartDomain b ∧ ‖sphereCoordinate b (a x) - ζ‖ = r) → ∀ x ∈ S, ∀ y ∈ S, dist (a' x) (a' y) ≤ ε := by
  obtain ⟨ρ₀, h0, h1, H⟩ := short_level hε
  refine ⟨ρ₀, h0, h1, fun ρ hρ hρ' k m m' M σ σ' C a a' φ φ' Fl HC b ζ => ?_⟩
  obtain ⟨G, U, U', E, g1, g2, g3, g4, g5, g6, g7, g8⟩ := HC.map b
  obtain ⟨r, hr, K⟩ := H ρ hρ hρ' G U U' E g1 g2 g3 g4 g5 g6 ζ
  refine ⟨r, hr, fun S hS hSc hSp hSr => ?_⟩
  refine K (FlagSphere M.1.val) S (fun x => sphereCoordinate b (a x)) a' hSc hSp ?_ ?_ (HC.cont'.mono hS) (fun x hx => (hSr x hx).2)
    (fun x hx => g7 x (hS hx) (hSr x hx).1) fun x hx h => g8 x (hS hx) (hSr x hx).1 h
  · intro x hx
    exact (coord_cont (hSr x hx).1).comp_continuousWithinAt ((HC.cont.mono hS) x hx)
  · intro x hx y hy he
    exact HC.inj (hS hx) (hS hy) (coord_inj (hSr x hx).1 (hSr y hy).1 he)

end CriticalFK.P2009
#print axioms CriticalFK.P2009.chart_level
