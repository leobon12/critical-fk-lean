import CriticalFK.P2023Side
import CriticalFK.P1479

/-! P2196: at every node of the limit trees there are labels on the left of the target, arbitrarily close to it. (The clause `close` of `P2023.Rich` is the
same on the right.) -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P2196
open S48 S07 P660 P1691 P1230 I01 P2023

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z} {r : ℝ}

/-- Labels shortly before the target. -/
def Close (τ : SideTree) : Prop :=
  ∀ a (n : ℕ), ∃ i j, first (τ a) i ∧ Here τ a j ∧ 0 < Int.fract (lab τ a i - lab τ a j) ∧ Int.fract (lab τ a i - lab τ a j) < 1 / ((n : ℝ) + 1)

theorem left_own (S : Site Φ z) (a : List ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, Here (fanSide Φ r z) a j ∧ own Φ z a j ∈ Ioo (Lft Φ z a - ε) (Lft Φ z a) := by
  obtain ⟨hr, -, -⟩ := S.tame.state S.start a
  obtain ⟨i, h1, h2, -⟩ := S.aim (r := r) a
  set R := Φ.rim z a with hR
  have h3 : S48.entryAt Φ z a i ∈ Ioo R.lo R.hi := (S.tame.here S.start a i).1 h1.1
  have h4 : S48.entryAt Φ z a i ∈ Ioo (0 : ℝ) 1 := S.tame.marks.1 _ _
  set w := max R.lo 0 with hw
  have hwi : w < S48.entryAt Φ z a i := max_lt h3.1 h4.1
  have h5 : R.own w < Lft Φ z a := by rw [← h2]; exact (own_mono hr).2 hwi
  set u := max (R.own w) (Lft Φ z a - ε) with hu
  have hu1 : u < Lft Φ z a := max_lt h5 (by linarith)
  have b1 : w ≤ R.back u := by
    rw [← P908.back_own hr.ne' w]
    exact P908.back_mono hr (le_max_left _ _)
  have b2 : R.back u < S48.entryAt Φ z a i := by
    rw [← own_mono hr, own_back hr.ne']
    exact hu1.trans_eq h2.symm
  obtain ⟨n, n1, n2⟩ := S.dense R.birth _ _ ((le_max_right _ _).trans b1) b2 h4.2.le
  refine ⟨n, (S.tame.here S.start a n).2 ⟨(le_max_left _ _).trans_lt (b1.trans_lt n1), n2.trans h3.2⟩, ?_, ?_⟩
  · have := (own_mono hr).2 n1
    rw [own_back hr.ne'] at this
    exact (le_max_right _ _).trans_lt this
  · rw [← h2]; exact (own_mono hr).2 n2

theorem close_fan (S : Site Φ z) : Close (fanSide Φ r z) := by
  intro a n
  obtain ⟨i, hi, hi1, -⟩ := S.aim (r := r) a
  obtain ⟨j, hj, h1⟩ := left_own (r := r) S a (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  obtain ⟨m, hm⟩ := S.diff hj hi.1
  have e1 := S.own_mem hj
  have e2 := S.own_mem hi.1
  have e : Int.fract (lab (fanSide Φ r z) a i - lab (fanSide Φ r z) a j) = Lft Φ z a - own Φ z a j := by
    rw [hm, Int.fract_add_intCast, hi1, Int.fract_eq_self]
    rw [hi1] at e2
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, h1.2]
  exact ⟨i, j, hi, hj, by rw [e]; linarith [h1.2], by rw [e]; linarith [h1.1]⟩

theorem measurableSet_close : MeasurableSet {τ | Close τ} := by
  have h2 := m_here
  have h3 := m_lab
  have hf : ∀ a i, MeasurableSet {τ : SideTree | first (τ a) i} := fun a i =>
    measurableSet_setOfPred.2 ((h2 a i).and (.forall fun j => measurable_const.imp (h2 a j).not))
  have hfr : ∀ a i j, Measurable fun τ : SideTree => Int.fract (lab τ a i - lab τ a j) := fun a i j => measurable_fract.comp ((h3 a i).sub (h3 a j))
  exact measurableSet_setOfPred.2 (.forall fun a => .forall fun n => .exists fun i => .exists fun j => (hf a i).mem.and ((h2 a j).and
    ((measurableSet_lt measurable_const (hfr a i j)).mem.and (measurableSet_lt (hfr a i j) measurable_const).mem)))

theorem pair_close : PairIn {τ | Close τ} := by
  intro Ω _ _ T Z _ _ Φ h h0
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have hp := h.2.2.2.1
  have h2 : ∀ᵐ q ∂pairFanLaw Φ, ∀ s, Site Φ (q.2 s) := ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae (site_ae h h0))
  filter_upwards [h2] with q g1 hr s using close_fan (g1 s)

/-- **Labels shortly before the target**, at all nodes of the limit trees. -/
theorem close_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind}
    {p : PrimaryData Ω} (hp : P599.IsMarked κ p) : ∀ᵐ ω ∂p.law, ∀ s, Close (side (p.limit ω).tree s) := by
  cases κ with
  | free => exact raw_in pair_close measurableSet_close h1 h3 hp
  | unit n => exact ae_all_iff.2 (exact_in pair_close measurableSet_close h1 h3 hp.1)

end CriticalFK.P2196
