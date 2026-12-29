import CriticalFK.P1604Core
import CriticalFK.P342Handin
import CriticalFK.P468NodeFields
import CriticalFK.P705Walls
import CriticalFK.P557Kernels

/-! P1604: the prototype pair on the ring around 0 has no more null sets than the fields of the sphere read in the
translated ring around 10. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1604
open S01 S15 I01 P557 MoT.S03S2

/-! The prototype ring around 10. -/

/-- The chart of the prototype, as it stands in `zoomPair`. -/
def move (w : ℂ) : ℂ := 10 + ((1 : ℝ) : ℂ) * w

def ringTen : Window :=
  ⟨{z : ℂ | 1/2 < ‖z - 10‖ ∧ ‖z - 10‖ < 3},
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)⟩

theorem ringTen_closure : closure (points ringTen) ⊆ Metric.closedBall 10 3 :=
  closure_minimal (fun z hz => by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.2.le) Metric.isClosed_closedBall

theorem ringTen_free : MarkFree (closure (points ringTen)) := by
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure ringTen_closure, fun h => ?_, fun h => ?_⟩
  · have := ringTen_closure h
    rw [Metric.mem_closedBall, dist_eq_norm] at this; norm_num at this
  · have := ringTen_closure h
    rw [Metric.mem_closedBall, dist_eq_norm] at this; norm_num at this

theorem ringTen_sampled : closure (points ringTen) ⊆ points sampledPlaneWindow := by
  have h1 : IsOpen ({0, 1} : Set ℂ)ᶜ := (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl
  change _ ⊆ interior ({0, 1} : Set ℂ)ᶜ
  rw [h1.interior_eq]
  rintro z hz (rfl | rfl)
  · exact ringTen_free.2.1 hz
  · exact ringTen_free.2.2 hz

theorem ring_closure : closure (points ringWindow) ⊆ Metric.closedBall 0 3 :=
  closure_minimal (fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2.le) Metric.isClosed_closedBall

theorem ring_ball : closure (points ringWindow) ⊆ Metric.ball 0 4 :=
  ring_closure.trans (Metric.closedBall_subset_ball (by norm_num))

theorem ring_compact : IsCompact (closure (points ringWindow)) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure ring_closure

theorem ring_nonempty : (points ringWindow).Nonempty := ⟨1, by change 1/2 < ‖(1:ℂ)‖ ∧ ‖(1:ℂ)‖ < 3; norm_num⟩

theorem move_sub (w : ℂ) : move w - 10 = w := by unfold move; push_cast; ring

theorem move_conf : MoT.Conf move ringWindow ringTen :=
  ⟨by unfold move; fun_prop, fun x _ y _ h => by rw [← move_sub x, h, move_sub], fun w hw => by
    change 1/2 < ‖move w - 10‖ ∧ ‖move w - 10‖ < 3
    rw [move_sub]; exact hw⟩

theorem back_onto {A B : Window} (h : ∀ z, z ∈ points A ↔ z - 10 ∈ points B) :
    MoT.ConfOnto (fun z : ℂ => z - 10) A B :=
  ⟨by fun_prop, fun z hz => (h z).1 hz, fun x _ y _ h => sub_left_inj.1 h,
    fun w hw => ⟨w + 10, (h _).2 (by rwa [add_sub_cancel_right]), by simp⟩⟩

theorem ten_onto : MoT.ConfOnto (fun z : ℂ => z - 10) ringTen ringWindow := back_onto fun _ => Iff.rfl

theorem comp_self {U : Window} {f : ℂ → ℂ} (hf : ∀ z, f z = z) (h : Fld U) : MoT.S03F1.comp U f h = h := by
  have e : f = id := funext hf
  subst e
  have hex : PullAdd (U := U) (V := U) id (fun _ => 0) h h := fun φ =>
    ⟨φ, by rw [image_id]; exact φ.tsupport_subset, fun z _ => by simp, by simp⟩
  have hs : PullAdd (U := U) (V := U) id (fun _ => 0) h (pullAdd (U := U) U id (fun _ => 0) h) :=
    Classical.epsilon_spec ⟨h, hex⟩
  refine fext fun φ => ?_
  obtain ⟨ψ, -, h1, h2⟩ := hs φ
  have : ψ = φ := by
    refine DFunLike.ext _ _ fun z => ?_
    by_cases hz : z ∈ points U
    · simpa using h1 z hz
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (ψ.tsupport_subset h),
        image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)]
  change pullAdd (U := U) U id (fun _ => 0) h φ = _
  rw [h2, this]; simp

theorem move_back (h : Fld ringWindow) :
    MoT.S03F1.comp ringWindow move (MoT.S03F1.comp ringTen (fun z : ℂ => z - 10) h) = h := by
  have h1 := P468.pullAdd_comp_zero ten_onto.conf move_conf h
  exact h1.trans (comp_self (fun z => move_sub z) h)

/-- The ordinary field on the ring, read from the ring around 10. -/
theorem ring_ac (ρ : Test ringWindow) (hρ : (∫ z, ρ z) = 1) :
    ordinaryHeightLaw ringWindow ρ ≪ real.map (MoT.S03F1.comp ringWindow move) := by
  have hne : (points ringTen).Nonempty := ⟨11, by change 1/2 < ‖(11:ℂ) - 10‖ ∧ ‖(11:ℂ) - 10‖ < 3; norm_num⟩
  have hσ : (∫ z, unitTest ringTen z) = 1 := Lib.N25_2Pin.mass_unitTest hne
  have hmt : MoT.Conf move ringWindow ⊤ := ⟨move_conf.diff, move_conf.inj, fun _ _ => trivial⟩
  have mC : Measurable (MoT.S03F1.comp (U := ⊤) ringWindow move) := MoT.S03F1.measurable_comp hmt
  have mT : Measurable (MoT.S03F1.comp (U := ringTen) ringWindow move) := MoT.S03F1.measurable_comp move_conf
  have mB : Measurable (MoT.S03F1.comp (U := ringWindow) ringTen (fun z : ℂ => z - 10)) := MoT.S03F1.measurable_comp ten_onto.conf
  have mR : Measurable (restrictField (U := ⊤) ringTen) := Lib.N2_3R.measurable_restrictField le_top
  refine Measure.AbsolutelyContinuous.mk fun F hF h0 => ?_
  have e : MoT.S03F1.comp (U := ⊤) ringWindow move = MoT.S03F1.comp ringWindow move ∘ restrictField ringTen := by
    funext h; exact (comp_rest move_conf le_top h).symm
  rw [e, ← Measure.map_map mT mR, Measure.map_apply mT hF] at h0
  have h1 := ac_real (unitTest ringTen) ringTen_free.1 ringTen_sampled hne hσ h0
  have h2 := (P35.ordinary_free _ (mT hF)).1 h1
  have h3 := P53.reference_comp_ac (D := diskWindow 10 4) (E := diskWindow 0 4) (f := fun z : ℂ => z - 10)
    (back_onto fun z => by
      change dist z 10 < 4 ↔ dist (z - 10) 0 < 4
      rw [dist_zero_right, dist_eq_norm])
    (P53.disk_greenian 10 (by norm_num)) (P53.disk_greenian 0 (by norm_num))
    ⟨ringTen_free.1, ringTen_closure.trans (Metric.closedBall_subset_ball (by norm_num))⟩
    ⟨ring_compact, ring_ball⟩ hne ten_onto ρ hρ (unitTest ringTen) hσ
  have h4 := ae_of_ae_map ((P50.measurable_pin _).comp mB).aemeasurable (h3.ae_le h2)
  refine (P35.ordinary_free ρ hF).2 (h4.mono fun k hk => ?_)
  have h5 : ∀ᵐ c : ℝ, shift (MoT.S03F1.comp ringTen (fun z : ℂ => z - 10) k) c ∉
      MoT.S03F1.comp ringWindow move ⁻¹' F := (P35.pin_absorb _ _ _).1 hk
  refine h5.mono fun c hc hcF => hc ?_
  change MoT.S03F1.comp ringWindow move (shift _ c) ∈ F
  rw [P53.comp_shift move_conf, move_back]
  exact hcF

/-- The auxiliary field in the chart of the prototype. -/
theorem aux_move : S10.auxiliaryLaw.map (fun J => S10.scalarPullback ⊤ ringWindow move (S10.localField ⊤ J)) =
    S10.auxiliaryLaw.map (S10.localField ringWindow) := by
  have h1 : ((1 : ℝ) : ℂ) ≠ 0 := by simp
  obtain ⟨m, hl⟩ := P705.affine_field 10 h1
  have ht : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have hT : MoT.Conf move (⊤ : Window) ⊤ :=
    ⟨by unfold move; fun_prop, fun x _ y _ h => by rw [← move_sub x, h, move_sub], fun _ _ => trivial⟩
  have hr : MoT.Conf move ringWindow ⊤ := ⟨move_conf.diff, move_conf.inj, fun _ _ => trivial⟩
  conv_rhs => rw [← hl]
  rw [Measure.map_map (P203.measurable_localField _) m]
  congr 1
  funext J
  change S10.scalarPullback ⊤ ringWindow move (reduceField S10.commonPeriod (restrictField ⊤ J.rep)) =
    (S10.scalarPullback ⊤ ⊤ move (reduceField S10.commonPeriod (restrictField ⊤ J.rep))).part ringWindow
  rw [P348.pull_red ring_nonempty hr, P348.pull_red ht hT, Lib.N43_3Fin.Mir.part_red S10.commonPeriod_pos,
    P53.rest_comp hT le_top]

theorem protoPair_eq : protoPair = Prod.map (MoT.S03F1.comp ringWindow move)
    (fun J => S10.scalarPullback ⊤ ringWindow move (S10.localField ⊤ J)) := by
  funext F
  refine Prod.ext ?_ rfl
  change shift (MoT.S03F1.comp ringWindow move F.1) (2 * Real.log 1 + 0) = _
  rw [Real.log_one, mul_zero, add_zero, Lib.N21_2Fin.shift_zero]
  rfl

theorem proto_ac : prototypePairLaw ringWindow 4 ≪ (real.prod S10.auxiliaryLaw).map protoPair := by
  have hρ : (∫ z, unitTest ringWindow z) = 1 := Lib.N25_2Pin.mass_unitTest ring_nonempty
  have h1 := (P342.U8_2_localclass_of ringWindow 4 (unitTest ringWindow) ring_compact ring_ball hρ).2.2.1
  have hmt : MoT.Conf move ringWindow ⊤ := ⟨move_conf.diff, move_conf.inj, fun _ _ => trivial⟩
  have mC : Measurable (MoT.S03F1.comp (U := ⊤) ringWindow move) := MoT.S03F1.measurable_comp hmt
  have mJ : Measurable fun J : S10.AuxiliaryField => S10.scalarPullback ⊤ ringWindow move (S10.localField ⊤ J) :=
    (P519.pull_measurable hmt).comp (P203.measurable_localField ⊤)
  rw [protoPair_eq, ← Measure.map_prod_map _ _ mC mJ, aux_move]
  exact h1.trans ((ring_ac _ hρ).prod Measure.AbsolutelyContinuous.rfl)

end CriticalFK.P1604
#print axioms CriticalFK.P1604.proto_ac
