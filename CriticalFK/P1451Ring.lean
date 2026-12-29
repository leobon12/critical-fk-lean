import CriticalFK.P1604Ring
import CriticalFK.P568Defs

/-! P1451: the prototype pair on the shell window has no more null sets than the fields of the sphere read in the
translated ring around 10 (`P1604Ring` for the radii 3/4 and 4 of the shells of Section 9). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1451
open S01 S15 I01 P568 MoT.S03S2
open P1604 (real move move_sub back_onto comp_self ac_real)

theorem shell_mem {z : ℂ} : z ∈ points shellWindow ↔ 3/4 < ‖z‖ ∧ ‖z‖ < 4 := by
  change shellGeometry.inner - shellGeometry.clearance < ‖z‖ ∧ ‖z‖ < shellGeometry.enlargement ↔ _
  norm_num [shellGeometry]


def shellTen : Window :=
  ⟨{z : ℂ | 3/4 < ‖z - 10‖ ∧ ‖z - 10‖ < 4},
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)⟩

theorem shellTen_closure : closure (points shellTen) ⊆ Metric.closedBall 10 4 :=
  closure_minimal (fun z hz => by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.2.le) Metric.isClosed_closedBall

theorem shellTen_free : MarkFree (closure (points shellTen)) := by
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure shellTen_closure, fun h => ?_, fun h => ?_⟩
  · have := shellTen_closure h
    rw [Metric.mem_closedBall, dist_eq_norm] at this; norm_num at this
  · have := shellTen_closure h
    rw [Metric.mem_closedBall, dist_eq_norm] at this; norm_num at this

theorem shellTen_sampled : closure (points shellTen) ⊆ points sampledPlaneWindow := by
  have h1 : IsOpen ({0, 1} : Set ℂ)ᶜ := (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl
  change _ ⊆ interior ({0, 1} : Set ℂ)ᶜ
  rw [h1.interior_eq]
  rintro z hz (rfl | rfl)
  · exact shellTen_free.2.1 hz
  · exact shellTen_free.2.2 hz

theorem ring_closure : closure (points shellWindow) ⊆ Metric.closedBall 0 4 :=
  closure_minimal (fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact (shell_mem.1 hz).2.le) Metric.isClosed_closedBall

theorem ring_ball : closure (points shellWindow) ⊆ Metric.ball 0 5 :=
  ring_closure.trans (Metric.closedBall_subset_ball (by norm_num))

theorem ring_compact : IsCompact (closure (points shellWindow)) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure ring_closure

theorem ring_nonempty : (points shellWindow).Nonempty := ⟨1, shell_mem.2 (by norm_num)⟩

theorem move_conf : MoT.Conf move shellWindow shellTen :=
  ⟨by unfold move; fun_prop, fun x _ y _ h => by rw [← move_sub x, h, move_sub], fun w hw => by
    change 3/4 < ‖move w - 10‖ ∧ ‖move w - 10‖ < 4
    rw [move_sub]; exact shell_mem.1 hw⟩

theorem ten_onto : MoT.ConfOnto (fun z : ℂ => z - 10) shellTen shellWindow := back_onto fun _ => shell_mem.symm

theorem move_back (h : Fld shellWindow) :
    MoT.S03F1.comp shellWindow move (MoT.S03F1.comp shellTen (fun z : ℂ => z - 10) h) = h := by
  have h1 := P468.pullAdd_comp_zero ten_onto.conf move_conf h
  exact h1.trans (comp_self (fun z => move_sub z) h)

/-- The ordinary field on the ring, read from the ring around 10. -/
theorem ring_ac (ρ : Test shellWindow) (hρ : (∫ z, ρ z) = 1) :
    ordinaryHeightLaw shellWindow ρ ≪ real.map (MoT.S03F1.comp shellWindow move) := by
  have hne : (points shellTen).Nonempty := ⟨11, by change 3/4 < ‖(11:ℂ) - 10‖ ∧ ‖(11:ℂ) - 10‖ < 4; norm_num⟩
  have hσ : (∫ z, unitTest shellTen z) = 1 := Lib.N25_2Pin.mass_unitTest hne
  have hmt : MoT.Conf move shellWindow ⊤ := ⟨move_conf.diff, move_conf.inj, fun _ _ => trivial⟩
  have mC : Measurable (MoT.S03F1.comp (U := ⊤) shellWindow move) := MoT.S03F1.measurable_comp hmt
  have mT : Measurable (MoT.S03F1.comp (U := shellTen) shellWindow move) := MoT.S03F1.measurable_comp move_conf
  have mB : Measurable (MoT.S03F1.comp (U := shellWindow) shellTen (fun z : ℂ => z - 10)) := MoT.S03F1.measurable_comp ten_onto.conf
  have mR : Measurable (restrictField (U := ⊤) shellTen) := Lib.N2_3R.measurable_restrictField le_top
  refine Measure.AbsolutelyContinuous.mk fun F hF h0 => ?_
  have e : MoT.S03F1.comp (U := ⊤) shellWindow move = MoT.S03F1.comp shellWindow move ∘ restrictField shellTen := by
    funext h; exact (comp_rest move_conf le_top h).symm
  rw [e, ← Measure.map_map mT mR, Measure.map_apply mT hF] at h0
  have h1 := ac_real (unitTest shellTen) shellTen_free.1 shellTen_sampled hne hσ h0
  have h2 := (P35.ordinary_free _ (mT hF)).1 h1
  have h3 := P53.reference_comp_ac (D := diskWindow 10 5) (E := diskWindow 0 5) (f := fun z : ℂ => z - 10)
    (back_onto fun z => by
      change dist z 10 < 5 ↔ dist (z - 10) 0 < 5
      rw [dist_zero_right, dist_eq_norm])
    (P53.disk_greenian 10 (by norm_num)) (P53.disk_greenian 0 (by norm_num))
    ⟨shellTen_free.1, shellTen_closure.trans (Metric.closedBall_subset_ball (by norm_num))⟩
    ⟨ring_compact, ring_ball⟩ hne ten_onto ρ hρ (unitTest shellTen) hσ
  have h4 := ae_of_ae_map ((P50.measurable_pin _).comp mB).aemeasurable (h3.ae_le h2)
  refine (P35.ordinary_free ρ hF).2 (h4.mono fun k hk => ?_)
  have h5 : ∀ᵐ c : ℝ, shift (MoT.S03F1.comp shellTen (fun z : ℂ => z - 10) k) c ∉
      MoT.S03F1.comp shellWindow move ⁻¹' F := (P35.pin_absorb _ _ _).1 hk
  refine h5.mono fun c hc hcF => hc ?_
  change MoT.S03F1.comp shellWindow move (shift _ c) ∈ F
  rw [P53.comp_shift move_conf, move_back]
  exact hcF

/-- The auxiliary field in the chart of the prototype. -/
theorem aux_move : S10.auxiliaryLaw.map (fun J => S10.scalarPullback ⊤ shellWindow move (S10.localField ⊤ J)) =
    S10.auxiliaryLaw.map (S10.localField shellWindow) := by
  have h1 : ((1 : ℝ) : ℂ) ≠ 0 := by simp
  obtain ⟨m, hl⟩ := P705.affine_field 10 h1
  have ht : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have hT : MoT.Conf move (⊤ : Window) ⊤ :=
    ⟨by unfold move; fun_prop, fun x _ y _ h => by rw [← move_sub x, h, move_sub], fun _ _ => trivial⟩
  have hr : MoT.Conf move shellWindow ⊤ := ⟨move_conf.diff, move_conf.inj, fun _ _ => trivial⟩
  conv_rhs => rw [← hl]
  rw [Measure.map_map (P203.measurable_localField _) m]
  congr 1
  funext J
  change S10.scalarPullback ⊤ shellWindow move (reduceField S10.commonPeriod (restrictField ⊤ J.rep)) =
    (S10.scalarPullback ⊤ ⊤ move (reduceField S10.commonPeriod (restrictField ⊤ J.rep))).part shellWindow
  rw [P348.pull_red ring_nonempty hr, P348.pull_red ht hT, Lib.N43_3Fin.Mir.part_red S10.commonPeriod_pos,
    P53.rest_comp hT le_top]

theorem prototype_eq : prototype = Prod.map (MoT.S03F1.comp shellWindow move)
    (fun J => S10.scalarPullback ⊤ shellWindow move (S10.localField ⊤ J)) := by
  funext F
  refine Prod.ext ?_ rfl
  change shift (MoT.S03F1.comp shellWindow move F.1) (2 * Real.log 1 + 0) = _
  rw [Real.log_one, mul_zero, add_zero, Lib.N21_2Fin.shift_zero]
  rfl

theorem proto_ac : prototypePairLaw shellWindow 5 ≪ (real.prod S10.auxiliaryLaw).map prototype := by
  have hρ : (∫ z, unitTest shellWindow z) = 1 := Lib.N25_2Pin.mass_unitTest ring_nonempty
  have h1 := (P342.U8_2_localclass_of shellWindow 5 (unitTest shellWindow) ring_compact ring_ball hρ).2.2.1
  have hmt : MoT.Conf move shellWindow ⊤ := ⟨move_conf.diff, move_conf.inj, fun _ _ => trivial⟩
  have mC : Measurable (MoT.S03F1.comp (U := ⊤) shellWindow move) := MoT.S03F1.measurable_comp hmt
  have mJ : Measurable fun J : S10.AuxiliaryField => S10.scalarPullback ⊤ shellWindow move (S10.localField ⊤ J) :=
    (P519.pull_measurable hmt).comp (P203.measurable_localField ⊤)
  rw [prototype_eq, ← Measure.map_prod_map _ _ mC mJ, aux_move]
  exact h1.trans ((ring_ac _ hρ).prod Measure.AbsolutelyContinuous.rfl)

end CriticalFK.P1451
#print axioms CriticalFK.P1451.proto_ac
