import CriticalFK.P1747Ring
import CriticalFK.P1602Fields

/-! P1747: the fields in the trial window around 10, read around 0 and at their place; a shell seen from the prototype. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1747
open CriticalFK.S15 CriticalFK.S10 CriticalFK.I01 CriticalFK.P546 CriticalFK.P348 MoT.S03S2
open P1602 (inMap outMap pull_comp shift_nil local_top)

theorem trial_ne : (points trialWindow).Nonempty := ring_nonempty

theorem ten_ne : (points tenWindow).Nonempty := ⟨11, by
  change 1/2 < ‖(11:ℂ) - 10‖ ∧ ‖(11:ℂ) - 10‖ < 5
  norm_num⟩

theorem in_sub (w : ℂ) : inMap w - 10 = w := by simp [inMap]

theorem in_conf : MoT.Conf inMap trialWindow tenWindow := by
  refine ⟨by unfold inMap; fun_prop, fun a _ b _ h => by simpa [inMap] using h, fun w hw => ?_⟩
  change 1/2 < ‖inMap w - 10‖ ∧ ‖inMap w - 10‖ < 5
  rw [in_sub]; exact hw

theorem out_conf : MoT.Conf outMap tenWindow trialWindow :=
  ⟨by unfold outMap; fun_prop, fun a _ b _ h => by simpa [outMap] using h, fun w hw => hw⟩

/-- The fields at their place, read from the pair around 0. -/
def toPlace (p : LocalPair trialWindow) : LocalPair tenWindow :=
  (MoT.S03F1.comp tenWindow outMap p.1, scalarPullback trialWindow tenWindow outMap p.2)

def fromPlace (p : LocalPair tenWindow) : LocalPair trialWindow :=
  (MoT.S03F1.comp trialWindow inMap p.1, scalarPullback tenWindow trialWindow inMap p.2)

theorem toPlace_measurable : Measurable toPlace :=
  ((MoT.S03F1.measurable_comp out_conf).comp measurable_fst).prodMk
    ((measurable_pull ten_ne out_conf).comp measurable_snd)

theorem proto_measurable : Measurable proto := P519.zoomPair_measurable trialWindow 10 one_pos 0

theorem proto_place (F : PlaneField × AuxiliaryField) : proto F = fromPlace (S16.localFields tenWindow F) := by
  refine Prod.ext ?_ ?_
  · change shift (MoT.S03F1.comp trialWindow inMap F.1) (2 * Real.log 1 + 0) =
      MoT.S03F1.comp trialWindow inMap (restrictField tenWindow F.1)
    rw [shift_nil, comp_rest in_conf le_top]
  · exact P348.pull_local trial_ne in_conf F.2

theorem to_from (p : LocalPair tenWindow) : toPlace (fromPlace p) = p := by
  have e : inMap ∘ outMap = id := by funext w; simp [inMap, outMap]
  have hid : ∀ h : Fld tenWindow, MoT.S03F1.comp tenWindow id h = h := fun h => by
    unfold MoT.S03F1.comp
    rw [Lib.N21_2.pullAdd_id_restrict le_rfl, Lib.N21_2.restrictField_self]
  refine Prod.ext ?_ ?_
  · change MoT.S03F1.comp tenWindow outMap (MoT.S03F1.comp trialWindow inMap p.1) = p.1
    rw [comp_comp in_conf out_conf, e, hid]
  · change scalarPullback trialWindow tenWindow outMap (scalarPullback tenWindow trialWindow inMap p.2) = p.2
    rw [pull_comp trial_ne ten_ne in_conf out_conf, e]
    obtain ⟨h, hh⟩ := Quot.exists_rep p.2
    rw [← hh]
    change scalarPullback tenWindow tenWindow id (reduceField commonPeriod h) = reduceField commonPeriod h
    rw [pull_red ten_ne ⟨differentiableOn_id, injOn_id _, fun _ h => h⟩, hid]

theorem toPlace_proto (F : PlaneField × AuxiliaryField) : toPlace (proto F) = S16.localFields tenWindow F := by
  rw [proto_place, to_from]

/-- The ball in which prototype and shells are compared. -/
def bigBall : Window := ⟨Metric.ball 10 5, Metric.isOpen_ball⟩

theorem ten_le : tenWindow ≤ bigBall := fun z hz => by
  change dist z 10 < 5
  rw [dist_eq_norm]; exact hz.2

theorem proto_congr {F F' : PlaneField × AuxiliaryField}
    (h : S16.localFields bigBall F = S16.localFields bigBall F') : proto F = proto F' := by
  have hc : MoT.Conf inMap trialWindow bigBall := ⟨in_conf.diff, in_conf.inj, fun w hw => ten_le (in_conf.maps hw)⟩
  have e : ∀ F : PlaneField × AuxiliaryField, proto F = (MoT.S03F1.comp trialWindow inMap (S16.localFields bigBall F).1,
      scalarPullback bigBall trialWindow inMap (S16.localFields bigBall F).2) := fun F => by
    refine Prod.ext ?_ (P348.pull_local trial_ne hc F.2)
    change shift (MoT.S03F1.comp trialWindow inMap F.1) (2 * Real.log 1 + 0) =
      MoT.S03F1.comp trialWindow inMap (restrictField bigBall F.1)
    rw [shift_nil, comp_rest hc le_top]
  rw [e F, e F', h]

/-- The centre of the similarity w ↦ centre + r (w - 10). -/
def shellShift (c : GridCode) : ℂ := (actualShell c).center - (actualShell c).radius * 10

/-- The zoomed fields near the prototype are the fields near the shell. -/
theorem proto_zoom (c : GridCode) (F : PlaneField × AuxiliaryField) :
    proto (zoomFields (shellShift c) ((actualShell c).radius : ℂ) ((actualShell c).label * Real.log 2) F) = trialPair c F := by
  have hr := P546.radius_pos c
  let f : ℂ → ℂ := fun w => shellShift c + ((actualShell c).radius : ℂ) * w
  have hf : MoT.Conf f ⊤ ⊤ := P519.zoom_conf ⊤ _ hr
  have hin : MoT.Conf inMap trialWindow ⊤ := ⟨in_conf.diff, in_conf.inj, fun _ _ => trivial⟩
  have e : f ∘ inMap = fun w => (actualShell c).center + ((actualShell c).radius : ℂ) * w := by
    funext w; simp only [f, inMap, Function.comp, shellShift]; push_cast; ring
  refine Prod.ext ?_ ?_
  · change shift (MoT.S03F1.comp trialWindow inMap (shift (MoT.S03F1.comp ⊤ f F.1) _)) (2 * Real.log 1 + 0) =
      shift (MoT.S03F1.comp trialWindow _ F.1) (2 * Real.log (actualShell c).radius + (actualShell c).label * Real.log 2)
    rw [shift_nil, P53.comp_shift hin, comp_comp hf hin, e]
    congr 1
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  · change scalarPullback ⊤ trialWindow inMap (localField ⊤ (scalarPullback ⊤ ⊤ f (localField ⊤ F.2))) =
      scalarPullback ⊤ trialWindow _ (localField ⊤ F.2)
    rw [local_top (scalarPullback ⊤ ⊤ f (localField ⊤ F.2)), pull_comp (V := ⊤) ⟨(0:ℂ), trivial⟩ trial_ne hf hin, e]

/-! The geometry of the compact band. -/

theorem band_compact : IsCompact trialBand := by
  refine (isCompact_closedBall (10:ℂ) (9/2)).of_isClosed_subset ?_ fun z hz => hz.2
  have hd : Continuous fun z : ℂ => dist z 10 := by fun_prop
  exact (isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const)

theorem band_ten : trialBand ⊆ (tenWindow : Set ℂ) := fun z hz => by
  obtain ⟨h1, h2⟩ := hz
  rw [dist_eq_norm] at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem band_ball : trialBand ⊆ Metric.ball 10 5 := fun z hz => by
  have := hz.2
  rw [Metric.mem_ball]; linarith

theorem band_patches : IsPatches (fun _ : Fin 1 => trialBand) fun _ => tenWindow := by
  refine ⟨fun _ => ⟨band_compact, band_ten, Metric.ball 10 (1/2), Metric.isOpen_ball,
    ⟨10, Metric.mem_ball_self (by norm_num)⟩, ?_⟩, fun a b h => absurd (Subsingleton.elim a b) h⟩
  rw [Set.disjoint_left]
  intro z hz h2
  rw [Metric.mem_ball, dist_eq_norm] at hz
  exact lt_asymm hz h2.1

theorem chart_free {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ (prototypeChart.1 : Set ℂ)) : MarkFree K := by
  have hs : K ⊆ ({0, 1} : Set ℂ)ᶜ := h.trans interior_subset
  exact ⟨hK, fun h0 => hs h0 (by simp), fun h1 => hs h1 (by simp)⟩

theorem shell_free {c : GridCode} (hc : Clear prototypeChart.1 c) :
    FreeDisk (shellShift c) ((actualShell c).radius : ℂ) 10 5 := by
  have hr := P546.radius_pos c
  constructor
  · refine ⟨isCompact_closedBall _ _, fun h => ?_, fun h => ?_⟩ <;>
    · rw [Metric.mem_closedBall, dist_eq_norm] at h; norm_num at h
  · refine chart_free ((isCompact_closedBall _ _).image (by fun_prop)) (Subset.trans ?_ hc)
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    have e : shellShift c + ((actualShell c).radius : ℂ) * w - (actualShell c).center =
        ((actualShell c).radius : ℂ) * (w - 10) := by unfold shellShift; ring
    change ‖shellShift c + ((actualShell c).radius : ℂ) * w - (actualShell c).center‖ ≤ _
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm]
    gcongr

end CriticalFK.P1747
