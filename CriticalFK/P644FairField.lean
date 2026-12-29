import CriticalFK.P205Level
import CriticalFK.P201Core
import CriticalFK.P1114
import CriticalFK.P1113
import CriticalFK.P1112SideLaw
import CriticalFK.P1075Pole
import CriticalFK.P201Loops

/-! P644, first part: the maps `J ↦ e J + c` (`e = ±1`) of the auxiliary field keep its law, and no counted
loop of a preliminary coupling runs through infinity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal
namespace CriticalFK.P644.Fair
open S10

/-- No counted loop runs through infinity, for every preliminary coupling. -/
theorem ae_off_pole (hC : S02.CLE4SphereLaw) {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q) :
    ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace := by
  obtain ⟨L, hm, he⟩ := P1013.exists_measurable_lift hQ
  exact P1075.no_pole_of_neighbour hQ
    ((P1114.ae_companion hC hQ).mono fun x hx W hW _ => hx W hW)
    (P1113.Gap2_of P201.U6_1a_new p Q hQ L hm he (P1112.Gap1_of p Q hQ L hm he))

/-- `e h + c` for a real distribution. -/
def mv {U : Window} (e c : ℝ) (h : Fld U) : Fld U := shift (e • h) c

theorem mv_apply {U : Window} (e c : ℝ) (h : Fld U) (φ : Test U) : mv e c h φ = e * h φ + c * mass φ := by
  unfold mv
  rw [N25_2Pin.shift_apply]; rfl

theorem measurable_mv {U : Window} (e c : ℝ) : Measurable (mv e c : Fld U → Fld U) :=
  measurable_distOn_iff.2 fun φ => by
    simp only [mv_apply]
    exact ((measurable_distOn_apply φ).const_mul e).add measurable_const

/-- The map on the quotient. -/
def act (e c : ℝ) (J : AuxiliaryField) : AuxiliaryField := reduceField commonPeriod (mv e c J.rep)

theorem measurable_act (e c : ℝ) : Measurable (act e c) :=
  (N21_2.measurable_reduce commonPeriod).comp ((measurable_mv e c).comp (N21_2.measurable_rep commonPeriod_pos))

theorem mass_smul' (e : ℝ) (φ : PlaneTest) : mass (e • φ) = e * mass φ := integral_const_mul _ _

theorem sq_one {e : ℝ} (he : e = 1 ∨ e = -1) : e * e = 1 := by rcases he with rfl | rfl <;> norm_num

theorem resonant_smul {e : ℝ} (he : e = 1 ∨ e = -1) {φ : PlaneTest} (hφ : resonant commonPeriod φ) :
    resonant commonPeriod (e • φ) := by
  obtain ⟨n, hn⟩ := hφ
  rcases he with rfl | rfl
  · exact ⟨n, by rw [mass_smul', one_mul, hn]⟩
  · exact ⟨-n, by rw [mass_smul', mul_left_comm, hn]; push_cast; ring⟩

theorem planeCov_smul {e : ℝ} (he : e = 1 ∨ e = -1) (φ : PlaneTest) : planeCov (e • φ) (e • φ) = planeCov φ φ := by
  unfold planeCov
  refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun w => ?_))
  show -Real.log ‖z - w‖ * (e * φ z) * (e * φ w) = _
  linear_combination (-Real.log ‖z - w‖ * φ z * φ w) * sq_one he

/-- The law is kept. -/
theorem act_law {e : ℝ} (he : e = 1 ∨ e = -1) (c : ℝ) : auxiliaryLaw.map (act e c) = auxiliaryLaw := by
  have hr := commonPeriod_pos
  have hW := auxiliaryLaw_spec
  have hm := measurable_act e c
  refine N21_2.isWPField_unique hr ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance,
    fun φ hφ => ?_⟩ hW
  rw [integral_map hm.aemeasurable (N21_2.measurable_character hr hφ).aestronglyMeasurable]
  have hchar (h : AuxiliaryField) : (act e c h).character φ = h.character (e • φ) * cis (c * mass φ) := by
    unfold act
    rw [N21_2.character_reduce hr hφ, mv_apply, N21_2.cis_add]
    unfold ModField.character
    rw [map_smul]; rfl
  simp_rw [hchar]
  rw [integral_mul_const, hW.2 _ (resonant_smul he hφ), mass_smul', planeCov_smul he]
  have h0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  by_cases h : mass φ = 0
  · simp [h, cis]
  · rw [ite_eq_right (mul_ne_zero h0 h), ite_eq_right h, zero_mul]

/-- A real lift moves along, up to periods. -/
theorem act_lift {e : ℝ} (he : e = 1 ∨ e = -1) (c : ℝ) (k : ℤ) {J : AuxiliaryField} {h : PlaneField}
    (hh : IsRealLift J h) : IsRealLift (act e c J) (mv e (c + k * commonPeriod) h) := by
  obtain ⟨j, rfl⟩ := P205.lift_eq hh
  obtain ⟨i, hi⟩ : ∃ i : ℤ, (i : ℝ) = e * j := by
    rcases he with rfl | rfl
    exacts [⟨j, by simp⟩, ⟨-j, by simp⟩]
  refine (N21_2.reduce_eq_iff.2 ⟨i + k, N25_2Pin.fld_ext fun φ => ?_⟩).symm
  rw [N25_2Pin.shift_apply, mv_apply, mv_apply, N25_2Pin.shift_apply]
  push_cast
  rw [hi]; ring

theorem mv_trace {f : SphereMap} {V : Region} (hf : Extended f disc V) {h : PlaneField} {d : ℝ}
    (hd : AngularTrace h f d) (e c : ℝ) : AngularTrace (mv e c h) f (e * d + c) := by
  refine P205.trace_shift hf (fun θ ψ hψ => ?_) c
  have := (hd θ ψ hψ).const_mul e
  rw [← mul_assoc] at this
  exact this

end CriticalFK.P644.Fair
