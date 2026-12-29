import CriticalFK.P1602Ring
import CriticalFK.P1602Fields
import CriticalFK.P704Core
import CriticalFK.P38CollectionAction
import CriticalFK.P170Covariance
import CriticalFK.P1758Split

/-! P1758: exact chances of the loops in one ring, read from the fields near the ring. The places are the prototype ring
(`none`) and the shells (`some c`), each seen through its similarity. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.P1602

abbrev Local := S15.LocalPair protoWindow

/-- Label of a place. -/
def label : Option GridCode → ℕ
  | none => 0
  | some c => (ringAt c).label.toNat

/-- Free shells with a label in ℕ, and the prototype. -/
def Valid : Option GridCode → Prop
  | none => True
  | some c => Free c ∧ 0 ≤ (ringAt c).label

/-- The similarity of the place: prototype ring → place. -/
def move : Option GridCode → ST3.Sphere ≃ₜ ST3.Sphere
  | none => Homeomorph.refl _
  | some c => P38.affineSphere ((ringAt c).radius : ℂ) (shellShift c) (by exact_mod_cast (radius_pos c).ne')

/-- The fields near the place, seen from the prototype. -/
def near : Option GridCode → Fields → Local
  | none => S16.localFields protoWindow
  | some c => fun F => S16.localFields protoWindow (shellFields c (ringAt c).label.toNat F)

theorem move_shell (c : GridCode) : (move (some c) : ST1.Sphere → ST1.Sphere) = shellSphere c := by
  funext z
  cases z with
  | none => rfl
  | some z => exact congrArg OnePoint.some (add_comm _ _)

theorem near_measurable (p : Option GridCode) : Measurable (near p) := by
  cases p with
  | none => exact P589.localFields_measurable _
  | some c =>
    have hr : ((ringAt c).radius : ℂ) ≠ 0 := by exact_mod_cast (radius_pos c).ne'
    have hf : MoT.Conf (fun w => shellShift c + ((ringAt c).radius : ℂ) * w) ⊤ ⊤ := P519.zoom_conf ⊤ _ (radius_pos c)
    refine (P589.localFields_measurable _).comp ?_
    refine (P02.measurable_shift.comp (((MoT.S03F1.measurable_comp hf).comp measurable_fst).prodMk
      measurable_const)).prodMk ?_
    have h1 := P348.measurable_pull (W := ⊤) (U := ⊤) ⟨(0:ℂ), trivial⟩ hf
    change Measurable fun F : Fields => S10.scalarPullback ⊤ ⊤ _ (S10.localField ⊤ F.2)
    simp only [local_top]
    exact h1.comp measurable_snd

variable {Ω : Type} [MeasurableSpace Ω]

/-- Law of the fields in the chart of the marks. -/
abbrev viewLaw (x : RawSurfaceData Ω) : Measure RootView := (fieldInputLaw .marks x).map rootView

/-- The central loop is the loop j of the list of the place p. -/
def Is (f : Local → ℕ → ST3.Loop) (m : Local → ℕ → ℝ) (p : Option GridCode) (u : RootView) (j : ℕ) : Prop :=
  0 < m (near p u.1) j ∧ u.2 = (f (near p u.1) j).map (move p)

/-- The list f of loops in the ring, with lengths m, is good: loops in the ring, listed once. -/
def Listed (f : ℕ → ST3.Loop) (m : ℕ → ℝ) : Prop :=
  (∀ j, 0 < m j → (f j).trace ⊆ onSphere protoWindow) ∧ ∀ j k, 0 < m j → 0 < m k → (f j).trace = (f k).trace → j = k

/-- **Exact chances.** The loops of the collection in the ring of any place p are read, with their lengths, from both fields
near p. Given both fields everywhere, the central loop is the loop j with chance g(m j/2^i)/Z; i is the label of p and m j
the length seen from p, so m j/2^i is the true length. Z is one whole weight for all places. -/
structure IsChances (x : RawSurfaceData Ω) (g : Shape) (f : Local → ℕ → ST3.Loop) (m : Local → ℕ → ℝ)
    (Z : Fields → ℝ≥0∞) : Prop where
  loops : ∀ j, Measurable fun l => f l j
  lengths : ∀ j, Measurable fun l => m l j
  total : Measurable Z
  listed : ∀ p, Valid p → ∀ᵐ u ∂viewLaw x, Listed (f (near p u.1)) (m (near p u.1))
  nice : ∀ᵐ u ∂viewLaw x, (∃ j, 0 < m (near none u.1) j) → Nice g (m (near none u.1))
  all : ∀ p, Valid p → ∀ᵐ u ∂viewLaw x, u.2.trace ⊆ move p '' onSphere protoWindow → ∃ j, Is f m p u j
  chance : ∀ p, Valid p → ∀ (j : ℕ) (A : Set Fields), MeasurableSet A →
    viewLaw x (Prod.fst ⁻¹' A ∩ {u | Is f m p u j}) =
      ∫⁻ F in A, Z F * mass g (label p) (m (near p F)) j ∂(viewLaw x).map Prod.fst

/-- Exact chances for every surface with the exact law of the pair. -/
def Chances : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → P1816.MixedPair (I01.inputLaw x) → ∃ g f m Z, IsChances x g f m Z

theorem rootView_measurable : Measurable rootView :=
  (P589.inputFields_measurable P589.gaugeTarget_measurable .marks).prodMk
    ((P704.gaugeLoop_measurable .marks).comp (by fun_prop))

theorem viewLaw_prob (hF : FieldInputMeasurable) {x : RawSurfaceData Ω} (hx : IsSurface .free x) :
    IsProbabilityMeasure (viewLaw x) := by
  have hin := hF .free Ω x hx .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  exact (Measure.isProbabilityMeasure_map_iff rootView_measurable.aemeasurable).2 ip

theorem viewLaw_fst (x : RawSurfaceData Ω) : (viewLaw x).map Prod.fst = (fieldInputLaw .marks x).map (inputFields .marks) :=
  Measure.map_map measurable_fst rootView_measurable

theorem is_measurable {f : Local → ℕ → ST3.Loop} {m : Local → ℕ → ℝ} (hf : ∀ j, Measurable fun l => f l j)
    (hm : ∀ j, Measurable fun l => m l j) (p : Option GridCode) (j : ℕ) : MeasurableSet {u | Is f m p u j} := by
  have hn : Measurable fun u : RootView => near p u.1 := (near_measurable p).comp measurable_fst
  exact (measurableSet_lt measurable_const ((hm j).comp hn)).inter
    (measurableSet_eq_fun measurable_snd ((P170.measurable_loop_map _).comp ((hf j).comp hn)))

end CriticalFK.P1758
