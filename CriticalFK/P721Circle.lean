import CriticalFK.P721Atlas

/-! The angular representation of any valid circular collar is an actual
flat side. Its physical measure is exactly the pushed circle measure. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P721
open S04 S49 ST3 P626 P603

theorem angle_maps {r t : ℝ} (hrt : r ≤ t) :
    MapsTo E (points (slab t) ∪ onLine Jc) (ring r ∪ boundaryCircle) := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · have he := (P625.conf_angle t).maps hz
    rw [P625.points_ring] at he
    exact Or.inl ⟨hrt.trans_lt he.1, he.2⟩
  · exact Or.inr (norm_Er x)

theorem angle_inj (t : ℝ) : InjOn E (points (slab t) ∪ onLine Jc) := by
  have hb : ∀ z ∈ points (slab t) ∪ onLine Jc, |z.re| < Real.pi := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · rw [P625.points_slab] at hz
      exact hz.2.2
    · exact abs_lt.2 hx
  exact fun z hz w hw he => E_inj (hb z hz) (hb w hw) he

theorem angle_edge {r : ℝ} {D K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart r D K p a) :
    (fun x : ℝ => a (E x)) '' Jc = K \ {a (-1)} := by
  apply Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    refine ⟨ha.edge ▸ mem_image_of_mem a (norm_Er x), ?_⟩
    intro he
    apply (P625.angle_mem hx).2
    exact ha.inj (Or.inr (norm_Er x))
      (Or.inr (by change ‖(-1 : ℂ)‖ = 1; simp)) he
  · rintro z ⟨hz, hn⟩
    rw [← ha.edge] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hw' : w ∈ boundaryCircle \ {-1} :=
      ⟨hw, fun he => hn (congrArg a he)⟩
    rw [← P625.angle_image] at hw'
    obtain ⟨x, hx, rfl⟩ := hw'
    exact ⟨x, hx, rfl⟩

/-- A witness for `FlatSide` supplied by any genuine circular collar.
The missing point is precisely the angular cut of the circle definition. -/
def circleSide (h : PField) {r t : ℝ} {D K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart r D K p a) (hD : D ⊆ points pWin)
    (hrt : r ≤ t) (ht : t < 1)
    (hg : BoundaryGood (chg 2 (ringWin t) a h)) :
    FlatSide h D (K \ {a (-1)}) where
  W := slab t
  I := Jc
  edge := P625.flat_slab ht
  f := a ∘ E
  conf := (ringChart_conf_collar ha hD hrt).comp (P625.conf_angle t)
  maps := fun z hz => ha.image ▸ mem_image_of_mem a
    (by
      have he := (P625.conf_angle t).maps hz
      rw [P625.points_ring] at he
      exact ⟨hrt.trans_lt he.1, he.2⟩)
  cont := ha.cont.comp continuous_E.continuousOn (angle_maps hrt)
  inj := ha.inj.comp (angle_inj t) (angle_maps hrt)
  image := angle_edge ha
  good := by
    rw [← chg_comp 2 (ringChart_conf_collar ha hD hrt) (P625.conf_angle t)]
    exact hg

/-- This equality is before any removal of exceptional sets. All maps are
checked for measurability on the support of their source measure. -/
theorem circleSide_length (h : PField) {r t : ℝ} {D K : Set ℂ}
    {p : ℂ} {a : ℂ → ℂ} (ha : RingChart r D K p a)
    (hD : D ⊆ points pWin) (hrt : r ≤ t) (ht : t < 1)
    (hg : BoundaryGood (chg 2 (ringWin t) a h)) :
    (circleSide h ha hD hrt ht hg).length =
      (circleLen 2 (chg 2 (ringWin t) a h)).map a := by
  let μ := boundaryCritical (slab t) Jc
    (chg 2 (slab t) E (chg 2 (ringWin t) a h))
  have mE : Measurable (fun x : ℝ => E x) :=
    (continuous_E.comp Complex.continuous_ofReal).measurable
  have ma : AEMeasurable a (μ.map (fun x : ℝ => E x)) := by
    apply P625.aem_supported P88.meas_circle _
      (ha.cont.mono subset_union_right)
    rw [Measure.map_apply mE P88.meas_circle.compl]
    have he : (fun x : ℝ => E x) ⁻¹' boundaryCircleᶜ = ∅ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact norm_Er x
    rw [he, measure_empty]
  have hlen : circleLen 2 (chg 2 (ringWin t) a h) =
      ENNReal.ofReal (boundaryScale 2) • μ.map (fun x : ℝ => E x) := by
    unfold circleLen boundaryInitial
    rw [ite_eq_left rfl]
    rfl
  rw [hlen, Measure.map_smul _ ma,
    AEMeasurable.map_map_of_aemeasurable ma mE.aemeasurable]
  change ENNReal.ofReal (boundaryScale 2) •
    (boundaryCritical (slab t) Jc (chg 2 (slab t) (a ∘ E) h)).map
      (fun x : ℝ => a (E x)) = _
  dsimp [μ]
  rw [chg_comp 2 (ringChart_conf_collar ha hD hrt) (P625.conf_angle t)]
  rfl

/-- Covariance between two flat charts approaching the same side of a
simple loop. No probability or circular chart occurs in this statement. -/
def FlatOverlap : Prop :=
  ∀ (h : PField) (L : Loop), L.IsSimple →
    L.trace ⊆ pt '' points pWin → S08.surroundsZero L →
    ∀ (D : Set ℂ), (D = inside L ∨ D = outside pWin L) →
    ∀ (A B : Set ℂ) (u : FlatSide h D A) (v : FlatSide h D B),
      A ⊆ flat L.trace → B ⊆ flat L.trace →
        u.length.restrict (A ∩ B) = v.length.restrict (A ∩ B)

theorem flatComparison_of_overlap (hc : FlatOverlap) : FlatComparison := by
  intro h L hs hsub h0 D hD r t p a ha hrt ht hg A v hA
  have hDp : D ⊆ points pWin := by
    rcases hD with rfl | rfl
    · exact disk_inside_subset hs hsub
    · exact inter_subset_left
  let u := circleSide h ha hDp hrt ht hg
  have he := hc h L hs hsub h0 D hD (flat L.trace \ {a (-1)}) A u v
    sdiff_subset hA
  have heq : (flat L.trace \ {a (-1)}) ∩ A = A \ {a (-1)} := by
    ext z
    constructor
    · exact fun hz => ⟨hz.2, hz.1.2⟩
    · exact fun hz => ⟨⟨hA hz.1, hz.2⟩, hz.1⟩
  rw [heq] at he
  exact (congrArg (fun m : Measure ℂ => m.restrict (A \ {a (-1)}))
    (circleSide_length h ha hDp hrt ht hg)).symm.trans he

end CriticalFK.P721

#print axioms CriticalFK.P721.circleSide_length
#print axioms CriticalFK.P721.flatComparison_of_overlap
