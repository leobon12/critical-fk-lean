import CriticalFK.P1602Gaps
import CriticalFK.P701Zoom
import CriticalFK.P348Loc
import CriticalFK.P348Pair

/-! P1602: the fields near the prototype ring, seen around 0 and at their place. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1602
open CriticalFK.S15 CriticalFK.S10 CriticalFK.I01 CriticalFK.P557 CriticalFK.P348 MoT.S03S2

theorem ring_ne : (points ringWindow).Nonempty := ⟨1, by
  change 1/2 < ‖(1:ℂ)‖ ∧ ‖(1:ℂ)‖ < 3
  norm_num⟩

theorem proto_ne : (points protoWindow).Nonempty := ⟨11, by
  change 1/2 < ‖(11:ℂ) - 10‖ ∧ ‖(11:ℂ) - 10‖ < 3
  norm_num⟩

def inMap (w : ℂ) : ℂ := 10 + ((1 : ℝ) : ℂ) * w
def outMap (w : ℂ) : ℂ := w - 10

theorem in_conf : MoT.Conf inMap ringWindow protoWindow := by
  refine ⟨by unfold inMap; fun_prop, fun a _ b _ h => ?_, fun w hw => ?_⟩
  · simpa [inMap] using h
  · have h : 1/2 < ‖w‖ ∧ ‖w‖ < 3 := hw
    have e : inMap w - 10 = w := by simp [inMap]
    change 1/2 < ‖inMap w - 10‖ ∧ ‖inMap w - 10‖ < 3
    rwa [e]

theorem out_conf : MoT.Conf outMap protoWindow ringWindow :=
  ⟨by unfold outMap; fun_prop, fun a _ b _ h => by simpa [outMap] using h, fun w hw => hw⟩

theorem pull_comp {U V W : Window} (hV : (points V).Nonempty) (hW : (points W).Nonempty) {f g : ℂ → ℂ}
    (hf : MoT.Conf f V U) (hg : MoT.Conf g W V) (J : LocalAuxiliaryField U) :
    scalarPullback V W g (scalarPullback U V f J) = scalarPullback U W (f ∘ g) J := by
  obtain ⟨h, rfl⟩ := Quot.exists_rep J
  change scalarPullback V W g (scalarPullback U V f (reduceField commonPeriod h)) =
    scalarPullback U W (f ∘ g) (reduceField commonPeriod h)
  rw [pull_red hV hf, pull_red hW hg, pull_red hW (conf_comp hf hg), comp_comp hf hg]

/-- The fields at the place of the ring, read from the pair around 0. -/
def toPlace (p : LocalPair ringWindow) : LocalPair protoWindow :=
  (MoT.S03F1.comp protoWindow outMap p.1, scalarPullback ringWindow protoWindow outMap p.2)

def fromPlace (p : LocalPair protoWindow) : LocalPair ringWindow :=
  (MoT.S03F1.comp ringWindow inMap p.1, scalarPullback protoWindow ringWindow inMap p.2)

theorem toPlace_measurable : Measurable toPlace :=
  ((MoT.S03F1.measurable_comp out_conf).comp measurable_fst).prodMk
    ((measurable_pull proto_ne out_conf).comp measurable_snd)

theorem shift_nil {U : Window} (h : Fld U) : shift h (2 * Real.log 1 + 0) = h := by
  refine fext fun φ => ?_
  rw [P50.shift_apply]; simp

theorem protoPair_eq (F : PlaneField × AuxiliaryField) : protoPair F = fromPlace (S16.localFields protoWindow F) := by
  refine Prod.ext ?_ ?_
  · change shift (MoT.S03F1.comp ringWindow inMap F.1) (2 * Real.log 1 + 0) =
      MoT.S03F1.comp ringWindow inMap (restrictField protoWindow F.1)
    rw [shift_nil, comp_rest in_conf le_top]
  · exact pull_local ring_ne in_conf F.2

theorem to_from (p : LocalPair protoWindow) : toPlace (fromPlace p) = p := by
  have e : inMap ∘ outMap = id := by funext w; simp [inMap, outMap]
  have hid : ∀ h : Fld protoWindow, MoT.S03F1.comp protoWindow id h = h := fun h => by
    unfold MoT.S03F1.comp
    rw [Lib.N21_2.pullAdd_id_restrict le_rfl, Lib.N21_2.restrictField_self]
  refine Prod.ext ?_ ?_
  · change MoT.S03F1.comp protoWindow outMap (MoT.S03F1.comp ringWindow inMap p.1) = p.1
    rw [comp_comp in_conf out_conf, e, hid]
  · change scalarPullback ringWindow protoWindow outMap (scalarPullback protoWindow ringWindow inMap p.2) = p.2
    rw [pull_comp ring_ne proto_ne in_conf out_conf, e]
    obtain ⟨h, hh⟩ := Quot.exists_rep p.2
    rw [← hh]
    change scalarPullback protoWindow protoWindow id (reduceField commonPeriod h) = reduceField commonPeriod h
    rw [pull_red proto_ne ⟨differentiableOn_id, injOn_id _, fun _ h => h⟩, hid]

theorem toPlace_proto (F : PlaneField × AuxiliaryField) : toPlace (protoPair F) = S16.localFields protoWindow F := by
  rw [protoPair_eq, to_from]

theorem local_top (J : AuxiliaryField) : localField ⊤ J = J := by
  change reduceField _ (restrictField ⊤ J.rep) = _
  rw [P701.restrict_top]; exact Lib.N21_2Fin.reduce_rep commonPeriod_pos _

/-- The zoomed fields near the prototype ring are the fields near the shell. -/
theorem protoPair_zoom (c : GridCode) (F : PlaneField × AuxiliaryField) (i : ℕ) (hi : (ringAt c).label = i) :
    protoPair (zoomFields (shellShift c) ((ringAt c).radius : ℂ) (i * Real.log 2) F) = shellPair c F := by
  have hr := radius_pos c
  let f : ℂ → ℂ := fun w => shellShift c + ((ringAt c).radius : ℂ) * w
  have hf : MoT.Conf f ⊤ ⊤ := P519.zoom_conf ⊤ _ hr
  have hin : MoT.Conf inMap ringWindow ⊤ := ⟨in_conf.diff, in_conf.inj, fun _ _ => trivial⟩
  have e : f ∘ inMap = fun w => (ringAt c).center + ((ringAt c).radius : ℂ) * w := by
    funext w; simp only [f, inMap, Function.comp, shellShift]; push_cast; ring
  refine Prod.ext ?_ ?_
  · change shift (MoT.S03F1.comp ringWindow inMap (shift (MoT.S03F1.comp ⊤ f F.1) _)) (2 * Real.log 1 + 0) =
      shift (MoT.S03F1.comp ringWindow _ F.1) (2 * Real.log (ringAt c).radius + labelHeight 0 (ringAt c).label)
    rw [shift_nil, P53.comp_shift hin, comp_comp hf hin, e]
    congr 1
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le, labelHeight, hi]
    push_cast; ring
  · change scalarPullback ⊤ ringWindow inMap (localField ⊤ (scalarPullback ⊤ ⊤ f (localField ⊤ F.2))) =
      scalarPullback ⊤ ringWindow _ (localField ⊤ F.2)
    rw [local_top (scalarPullback ⊤ ⊤ f (localField ⊤ F.2)), pull_comp (V := ⊤) ⟨(0:ℂ), trivial⟩ ring_ne hf hin, e]

theorem shell_of_local (c : GridCode) {F F' : PlaneField × AuxiliaryField} {i : ℕ} (hi : (ringAt c).label = i)
    (h : S16.localFields protoWindow F' = S16.localFields protoWindow
      (zoomFields (shellShift c) ((ringAt c).radius : ℂ) (i * Real.log 2) F)) : protoPair F' = shellPair c F := by
  rw [protoPair_eq, h, ← protoPair_eq, protoPair_zoom c F i hi]

end CriticalFK.P1602
