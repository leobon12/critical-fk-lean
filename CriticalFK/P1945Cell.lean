import CriticalFK.P1854Cells
import CriticalFK.P1901Shift
import CriticalFK.P231CallersOf

/-! P1945, part 1 (no measures): **a caller with the domain of the disk at A is a cell at A** (`cell_of_domain`). So the event `Cell S τ A n` is, for almost every
sample, the event "n is met, and its domain is the image of the chart". -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1945
open P1854
open K13 (depth)
open S11 (ValidQuantumChart QuantumChart)

/-- The value which `QuantumChart.pull` takes if there is no reading. -/
def junk : Fld dWin := Classical.choice ⟨0⟩

/-- What is used of the signed field of a scene. -/
structure FieldOK (J : S10.AuxiliaryField) : Prop where
  fair : P231.Fair J
  lift : ∀ p W, S10.Occurs (S10.walls p J) W → S10.LiftAtWall J W (S10.liftAtWall J W)

/-- What is used of the fields of all disks. -/
structure ReadOK (S : Scene) (τ : Tapes) : Prop where
  tr : ∀ A, P231.Tr (giftAt S τ A).field
  apart : ∀ A (z : ℤ), shift (giftAt S τ A).field (z * S10.heightGap) ≠ junk

variable {S : Scene} {τ : Tapes} {A B : Adr} {n m : ℕ}

theorem mean_int (h : FieldOK S.field) (hn : K13.Met S.bare n) : ∃ z : ℤ, (K13.caller S.bare n).node.mean = z := by
  obtain ⟨m, t, a, V, hC, e⟩ := P231.slot_at hn.1
  have hp := hC.present
  unfold K13.caller
  rw [e]
  rw [P231.caller_node hC.wall] at hp ⊢
  exact P231.present_int h.fair (P231.occurs_of h.fair hC.wall hC.parity) t a hp

theorem node_lift (h : FieldOK S.field) (hn : K13.Met S.bare n) : ∃ g : PlaneField, S10.IsRealLift S.field g ∧
    (K13.caller S.bare n).node.field = restrictField (K13.caller S.bare n).node.domain g :=
  P231.slot_lift (b := (K13.alone S.bare).1) (s := 0) h.lift hn.1

/-- The scalar field of a cell is a reading. -/
theorem cell_pulls (hJ : FieldOK S.field) (hR : ReadOK S τ) (h : Cell S τ A n) :
    (chartAt S τ A).Pulls 0 (K13.caller S.bare n).node.field (shift (giftAt S τ A).field ((K13.caller S.bare n).node.mean * S10.heightGap)) := by
  have e : (chartAt S τ A).pull 0 (K13.caller S.bare n).node.field =
    shift (giftAt S τ A).field ((K13.caller S.bare n).node.mean * S10.heightGap) := h.scalar
  by_cases hk : ∃ k, (chartAt S τ A).Pulls 0 (K13.caller S.bare n).node.field k
  · rw [← e]; exact Classical.epsilon_spec hk
  · exfalso
    obtain ⟨z, hz⟩ := mean_int hJ h.bare
    rw [hz] at e
    refine hR.apart A z (e.symm.trans ?_)
    exact P231.eps_default hk

/-- A reading may be moved by a constant. -/
theorem pulls_shift {q : QuantumChart} {D : Window} (h : P223.Fits q D) {g g' : PlaneField} {k : Fld dWin} {c : ℝ}
    (p : q.Pulls 0 (restrictField D g) k) (e : restrictField D g' = shift (restrictField D g) c) : q.Pulls 0 (restrictField D g') (shift k c) := by
  have hc := P231.coord_into h
  rw [e]
  refine ⟨?_, fun z hz => P230.noPointPart_shift (p.2 z hz) c⟩
  have h5 := P230.pullAdd_shift hc.diff hc.inj hc.maps p.1 c
  have hle : P223.offPole q ≤ dWin := by
    intro z hz
    have hz' : z ∈ IGBlueprint.D \ q.poles := by rw [← P223.points_offPole]; exact hz
    exact interior_maximal Subset.rfl (Metric.isOpen_ball : IsOpen IGBlueprint.D) hz'.1
  exact (P54.restrict_shift hle k c).symm ▸ h5

/-- There is only one reading. -/
theorem pulls_unique {q : QuantumChart} {D : Window} (h : P223.Fits q D) {g : Fld D} {k k' : Fld dWin} (p : q.Pulls 0 g k) (p' : q.Pulls 0 g k') : k = k' := by
  refine P231.ext_offPole h.2 ?_ p.2 p'.2
  rw [P231.pulls_off h 0 le_rfl (by rw [P231.Q_nil]; exact p), P231.pulls_off h 0 le_rfl (by rw [P231.Q_nil]; exact p')]

theorem pull_eq {q : QuantumChart} {D : Window} (h : P223.Fits q D) {g : Fld D} {k : Fld dWin} (p : q.Pulls 0 g k) : q.pull 0 g = k := by
  have h1 : q.Pulls 0 g (q.pull 0 g) := by unfold QuantumChart.pull; exact Classical.epsilon_spec ⟨k, p⟩
  exact pulls_unique h h1 p

/-- **Same domain, same cell.** -/
theorem cell_of_domain (hJ : FieldOK S.field) (hR : ReadOK S τ) (hm : Cell S τ A m) (hn : K13.Met S.bare n) (hB : Cell S τ B n)
    (e : (K13.caller S.bare n).node.domain = (K13.caller S.bare m).node.domain) : Cell S τ A n := by
  obtain ⟨g, g1, g2⟩ := node_lift hJ hm.bare
  obtain ⟨g', g1', g2'⟩ := node_lift hJ hn
  have p := cell_pulls hJ hR hm
  have p' := cell_pulls hJ hR hB
  have f : P223.Fits (chartAt S τ A) (K13.caller S.bare m).node.domain := P231.fits_slot (cell_valid hm)
  have f' : P223.Fits (chartAt S τ B) (K13.caller S.bare n).node.domain := P231.fits_slot (cell_valid hB)
  rw [g2] at p
  rw [g2', e] at p'
  rw [e] at f'
  obtain ⟨k, hk⟩ := P231.lifts_on (U := ⊤) (D := (K13.caller S.bare m).node.domain) le_top rfl g1 g1'
  have back : ∀ (h : Fld dWin) (c : ℝ), shift (shift h c) (-c) = h := fun h c => P227.shift_back h c
  have hs := P1901.mean_shift f f' (m := (K13.caller S.bare m).node.mean) (m' := (K13.caller S.bare n).node.mean) p p' hk
    (by rw [back]; exact hR.tr A) (by rw [back]; exact hR.tr B)
  have q := pulls_shift f p hk
  rw [IGBlueprint.Lib.N25_2Pin.shift_shift, ← hs, ← e, ← g2'] at q
  have v := hm.valid
  refine ⟨hn, ⟨?_, v.2.1, v.2.2⟩, ?_⟩
  · obtain ⟨R, h1, h2⟩ := v.1
    exact ⟨R, h1.trans (congrArg points e).symm, h2⟩
  · have f0 : P223.Fits (chartAt S τ A) (K13.caller S.bare n).node.domain := by rw [e]; exact f
    exact pull_eq f0 q

end CriticalFK.P1945
