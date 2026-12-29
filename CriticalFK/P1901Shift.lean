import CriticalFK.P1901Det
import CriticalFK.P1901Disk
import CriticalFK.P1901Slots
import CriticalFK.P211Shift

/-! P1901, the layer of a node misses the sides inside, for every caller which a tour can visit. A live node: `live_off`. A terminal node is the side of
a wall, hence the node of a caller of kind 0; the two fields differ by whole periods, and the two means by the same periods (`mean_shift`), so the two
full layers are equal (`fullLayer_shift`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1901
open S10 S11 P223 P227 P1864

/-- The full layer does not change if mean and field are moved by the same whole periods. -/
def Stable (D : Window) (m : ℝ) (g : PlaneField) : Prop :=
  ∀ j : ℤ, (fullLayer D (m + 4 * j) (restrictField D (shift g (4 * j * heightGap)))).trace = (fullLayer D m (restrictField D g)).trace

theorem trace_eq_iff {A B : Layer} :
    A.trace = B.trace ↔ ∀ n, (A.trace ∩ (P201.bl n : Set ℂ)).Nonempty ↔ (B.trace ∩ (P201.bl n : Set ℂ)).Nonempty :=
  ⟨fun h n => by rw [h], fun h => Subset.antisymm ((P231.sub_closed_iff B.closed.isClosed).2 fun n => (h n).1)
    ((P231.sub_closed_iff A.closed.isClosed).2 fun n => (h n).2)⟩

theorem measurable_stable : MeasurableSet {y : Window × ℝ × PlaneField | Stable y.1 y.2.1 y.2.2} := by
  have hs := P214.famMeas_of P201.U6_1a_new
  have mV : Measurable fun y : Window × ℝ × PlaneField => y.1 := measurable_fst
  have mm : Measurable fun y : Window × ℝ × PlaneField => y.2.1 := measurable_snd.fst
  have mT : Measurable fun y : Window × ℝ × PlaneField => y.2.2 := measurable_snd.snd
  simp only [Stable, trace_eq_iff, ofPred_forall]
  refine .iInter fun j => .iInter fun n => ?_
  have h1 := meas_full hs mV (mm.add_const (4 * (j : ℝ))) ((P211.meas_shift (4 * j * heightGap)).comp mT) fun _ => le_top
  have h2 := meas_full hs mV mm mT fun _ => le_top
  exact (h1 (P202.measurable_layer_hit (P201.bl n).isOpen)).iff (h2 (P202.measurable_layer_hit (P201.bl n).isOpen))

theorem stable_ae {D : Window} (hD : IsDirichletDomain D) (m : ℝ) :
    ∀ᵐ T ∂gffLaw D (fun _ => m * heightGap), ∀ g : PlaneField, restrictField D g = T → Stable D m g := by
  filter_upwards [ae_all_iff.2 fun j : ℤ => P211.fullLayer_shift P201.U6_1a_new hD m (4 * j)] with T hT g hg j
  have := hT j
  rwa [← hg, ← IGBlueprint.Lib.N21_2.restrict_shift le_top] at this

theorem sideFine_tame {x : QuantumChart} {D : Window} (h : Tame x D) (m : ℝ) :
    ∀ᵐ T ∂gffLaw D (fun _ => m * heightGap), ∀ g : PlaneField, restrictField D g = T → P231.SideFine D (m * heightGap) (restrictField D g) := by
  have h1 := P201.U6_1a_new
  have hO : P231.OutW D := by
    refine ⟨tame_dirichlet h, fun c => ?_⟩
    rcases (tame_field h).1 with h | ⟨w, F, hF, h0, rfl⟩
    · exact P231.out_jordan h1 h c
    · exact P231.out_image h1 hF h0 c
  exact (P231.sideFine_ae h1 D hO _).mono fun T hT g hg => hg ▸ hT

/-- **Two callers with one domain**: if the fields differ by a constant, then the means differ by the same constant. -/
theorem mean_shift {q q' : QuantumChart} {D : Window} (h : Fits q D) (h' : Fits q' D) {g g' : PlaneField} {k k' : Fld dWin} {m m' c : ℝ}
    (p : q.Pulls 0 (restrictField D g) k) (p' : q'.Pulls 0 (restrictField D g') k')
    (e : restrictField D g' = shift (restrictField D g) c) (t : P231.Tr (shift k (-(m * heightGap)))) (t' : P231.Tr (shift k' (-(m' * heightGap)))) :
    m' * heightGap = m * heightGap + c := by
  obtain ⟨A, hA⟩ := P231.exists_relative h' h
  have e1 := P231.reading_eq h h' hA 0 le_rfl le_rfl (by rw [P231.Q_nil]; exact p) (by rw [P231.Q_nil]; exact p') (c := c) (by
    rw [MoT.S03S2.rest_rest le_rfl le_top, MoT.S03S2.rest_rest le_rfl le_top]; exact e)
  have hz := P231.shift_zero_of_tr t t' (A := A) (c := c + m * heightGap - m' * heightGap) (by
    rw [e1]
    have e3 : S04.autField 0 A (shift k (-(m * heightGap))) = shift (S04.autField 0 A k) (-(m * heightGap)) :=
      MoT.S03S2.chg_add 0 (P88.conf_aut A) _ continuousOn_const
    rw [e3, IGBlueprint.Lib.N25_2Pin.shift_shift, IGBlueprint.Lib.N25_2Pin.shift_shift]
    exact congrArg₂ shift rfl (by ring))
  linarith

end CriticalFK.P1901
