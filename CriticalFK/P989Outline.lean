import CriticalFK.P609Plan
import CriticalFK.P468Disjoint

/-! P989: checked reduction of loop placement to topology and tree refinement. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P989
open P609 P25 S44 S49
open ST3 (Loop Occurrence occurrenceLoop)

abbrev dom (v : Node) : Set Sph := v.chart '' half
abbrev part (s : Side) (σ : List ℕ) (v : Node) (q : Side × ℕ) : Set Sph :=
  (v.chart ∘ ((nodeLists s σ.length v q.1).piece q.2).F) '' half
abbrev occupied (s : Side) (σ : List ℕ) (v : Node) (q : Side × ℕ) : Prop :=
  ((nodeLists s σ.length v q.1).out q.2).isSome
abbrev good (x : Duo) : Prop :=
  ∀ s σ v, bead s x σ = some v → P467.NodeOK s σ.length v.duo
abbrev charted (x : Duo) : Prop :=
  (∀ s σ v, bead s x σ = some v → Gd v.chart) ∧
  ∀ s σ v, cell s x σ = some v → Gd v.chart

/-- A simple loop in the half-plane cannot be contained in both closed
Jordan domains when their interiors are disjoint. -/
def Overlap : Prop := ∀ (f g : SphereMap) (K : Loop), Gd f → Gd g →
  K.IsSimple → K.trace ⊆ half → K.trace ⊆ closure (f '' half) →
  K.trace ⊆ closure (g '' half) → ¬ Disjoint (f '' half) (g '' half)

/-- A terminal disk meeting a bead is contained in one of its immediate pieces. -/
def Refinement : Prop := ∀ x : Duo, good x → ∀ s σ v t τ w,
  bead s x σ = some v → cell t x τ = some w →
  ¬ Disjoint (dom v) (dom w) →
  ∃ q, occupied s σ v q ∧ dom w ⊆ part s σ v q

/-- Occupied immediate pieces have good composed charts and disjoint interiors. -/
def Pieces : Prop := ∀ x : Duo, good x → charted x → ∀ s σ v,
  bead s x σ = some v →
  (∀ q, occupied s σ v q → Gd (v.chart ∘ ((nodeLists s σ.length v q.1).piece q.2).F)) ∧
  ∀ q r, occupied s σ v q → occupied s σ v r → q ≠ r →
    Disjoint (part s σ v q) (part s σ v r)

theorem Gap6_plan (hO : Overlap) (hR : Refinement) (hP : Pieces) : P609.Gap6 := by
  intro h c2 hC hV _
  filter_upwards [P467.tree_ok P467.c1_holds c2, hC, hV,
    P609.ae_duo (L_in h)] with x hT hC hV hL
  have hg : good x := by
    intro s σ v hv
    have hm := P467.bead_mb hT s σ
    rw [hv] at hm
    exact hT s σ (P467.nd v) hm.symm
  intro s σ v hv i hi
  have hsimple := L_sm x.2 i
  obtain ⟨t, τ, w, hw, hwi⟩ := hV i
  have hov := hO v.chart w.chart (occurrenceLoop i) (hC.1 s σ v hv)
    (hC.2 t τ w hw) hsimple (hL i) hi hwi
  obtain ⟨q, hq, hsub⟩ := hR x hg s σ v t τ w hv hw hov
  have hqi := hwi.trans (closure_mono hsub)
  refine ⟨q, ⟨hq, hqi⟩, ?_⟩
  intro r hr
  by_contra hne
  have hpieces := hP x hg hC s σ v hv
  exact hO _ _ (occurrenceLoop i) (hpieces.1 r hr.1) (hpieces.1 q hq)
    hsimple (hL i) hr.2 hqi (hpieces.2 r q hr.1 hq hne)

end CriticalFK.P989
