import CriticalFK.P626Plan

/-! Local flat-edge data for comparing the two sides of a loop. The
exceptional set in the assembly is the entire unexplored contact set,
together with the two angular chart cuts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P721
open S04 S49 ST3 P626 MoT.Anc

/-- A genuine boundary chart of an open arc, on one specified side.
The field is pulled back from the actual ambient field. -/
structure FlatSide (h : PField) (D A : Set ℂ) where
  W : Window
  I : Set ℝ
  edge : FlatEdge W I
  f : ℂ → ℂ
  conf : Conf f W pWin
  maps : MapsTo f (points W) D
  cont : ContinuousOn f (points W ∪ onLine I)
  inj : InjOn f (points W ∪ onLine I)
  image : (fun x : ℝ => f x) '' I = A
  good : P291.CG I (chg 2 W f h)

/-- Physical flat-edge length, with the same unit as `circleLen 2`. -/
def FlatSide.length {h : PField} {D A : Set ℂ} (v : FlatSide h D A) : Measure ℂ :=
  ENNReal.ofReal (S04.boundaryScale 2) •
    (S04.boundaryCritical v.W v.I (chg 2 v.W v.f h)).map (fun x : ℝ => v.f x)

/-- An arc with the two actual flat boundary measures identified by welding.
Empty entries let a finite atlas be indexed by the natural numbers. -/
def WeldArc (h : PField) (L : Loop) (A : Set ℂ) : Prop :=
  A = ∅ ∨ A ⊆ flat L.trace ∧
    ∃ (u : FlatSide h (inside L) A) (v : FlatSide h (outside pWin L) A),
      u.length = v.length

/-- A countable atlas of welded arcs covering almost all the inner length.
There is no outside convergence or circle-measure comparison in this data. -/
def HasAtlas (h : PField) (L : Loop) : Prop :=
  ∃ A : ℕ → Set ℂ, (∀ j, WeldArc h L (A j)) ∧
    ∀ (p : ℂ) (b : ℂ → ℂ),
      RingChart 0 (inside L) (flat L.trace) p b →
      RegularLength (chg 2 pWin b h) →
        ((circleLen 2 (chg 2 pWin b h)).map b) (⋃ j, A j)ᶜ = 0

/-- Local covariance on either side, away from the one omitted angular cut.
The source of the circle measure can be any smaller collar. -/
def FlatComparison : Prop :=
  ∀ (h : PField) (L : Loop), L.IsSimple →
    L.trace ⊆ pt '' points pWin → S08.surroundsZero L →
    ∀ (D : Set ℂ), (D = inside L ∨ D = outside pWin L) →
    ∀ (r t : ℝ) (p : ℂ) (a : ℂ → ℂ),
      RingChart r D (flat L.trace) p a → r ≤ t → t < 1 →
      BoundaryGood (chg 2 (ringWin t) a h) →
      ∀ (A : Set ℂ) (v : FlatSide h D A), A ⊆ flat L.trace →
        ((circleLen 2 (chg 2 (ringWin t) a h)).map a).restrict
            (A \ {a (-1)}) = v.length.restrict (A \ {a (-1)})

/-- Injectivity is needed only on the circle: junk chart values elsewhere
cannot create an atom in the pushed-forward inner measure. -/
theorem chart_atom {r : ℝ} {D K : Set ℂ} {p : ℂ} {b : ℂ → ℂ}
    (hb : RingChart r D K p b) {μ : Measure ℂ} {s : ℝ}
    (hμ : S04.CircleLength μ s) (z : ℂ) : μ.map b {z} = 0 := by
  have mb := P625.aem_supported P88.meas_circle hμ.1
    (hb.cont.mono subset_union_right)
  rw [Measure.map_apply_of_aemeasurable mb (measurableSet_singleton z),
    ← measure_inter_conull hμ.1]
  by_cases hz : z ∈ b '' S04.boundaryCircle
  · obtain ⟨w, hw, rfl⟩ := hz
    apply measure_mono_null (t := {w}) _ (hμ.2.2.1 w)
    intro x hx
    exact hb.inj (Or.inr hx.2) (Or.inr hw) hx.1
  · apply measure_mono_null (t := ∅) _ (measure_empty (μ := μ))
    intro x hx
    exact (hz ⟨x, hx.2, hx.1⟩).elim

/-- Countably many local comparisons assemble without any Borel hypothesis
on the contact set or on the patches. -/
theorem contact_of_cover {μ ν : Measure ℂ} {A : ℕ → Set ℂ} {Z : Set ℂ}
    (hA : μ (⋃ j, A j)ᶜ = 0) (hZ : μ Z = 0)
    (he : ∀ j, μ.restrict (A j \ Z) = ν.restrict (A j \ Z)) :
    ContactAgreement μ ν := by
  let C := (⋃ j, A j)ᶜ ∪ Z
  refine ⟨C, measure_union_null hA hZ, ?_⟩
  have hC : Cᶜ = ⋃ j, A j \ Z := by
    ext z
    simp only [C, mem_compl_iff, mem_union, mem_iUnion, Set.mem_sdiff]
    tauto
  rw [hC]
  exact Measure.restrict_iUnion_congr.2 he

/-- The completed assembly: inner nullness and local flat covariance suffice.
Only the inner length is required to have no atoms. -/
theorem contacts_of_atlas (hc : FlatComparison) {h : PField} {L : Loop}
    (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin)
    (h0 : S08.surroundsZero L) (H : HasAtlas h L) : DiskContacts h L := by
  obtain ⟨A, hA, hcover⟩ := H
  intro p r a b ha hb n hn hi ho
  let μ := (circleLen 2 (chg 2 pWin b h)).map b
  let Z : Set ℂ := {a (-1)} ∪ {b (-1)}
  have hz : μ Z = 0 := measure_union_null
    (chart_atom hb hi.2.2.2 _) (chart_atom hb hi.2.2.2 _)
  apply contact_of_cover (hcover p b hb hi) hz
  intro j
  rcases hA j with hempty | ⟨htrace, u, v, huv⟩
  · simp only [hempty, empty_sdiff, Measure.restrict_empty]
  · have hu := hc h L hs hsub h0 (inside L) (Or.inl rfl)
      0 0 p b hb le_rfl zero_lt_one hi.1 (A j) u htrace
    have hv := hc h L hs hsub h0 (outside pWin L) (Or.inr rfl)
      r (radius n) p a ha hn (radius_mem n).2 ho (A j) v htrace
    have hibu : A j \ Z ⊆ A j \ {b (-1)} := by
      intro z hz
      exact ⟨hz.1, fun h => hz.2 (Or.inr h)⟩
    have hiau : A j \ Z ⊆ A j \ {a (-1)} := by
      intro z hz
      exact ⟨hz.1, fun h => hz.2 (Or.inl h)⟩
    have hu' := Measure.restrict_congr_mono hibu hu
    have hv' := Measure.restrict_congr_mono hiau hv
    exact hu'.trans ((congrArg (fun m : Measure ℂ => m.restrict (A j \ Z)) huv).trans hv'.symm)

end CriticalFK.P721

#print axioms CriticalFK.P721.chart_atom
#print axioms CriticalFK.P721.contact_of_cover
#print axioms CriticalFK.P721.contacts_of_atlas
