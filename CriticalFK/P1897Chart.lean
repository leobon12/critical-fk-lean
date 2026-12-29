import CriticalFK.P1897Sweep
import CriticalFK.P1917Move
import CriticalFK.P223Length
import CriticalFK.P223GoodDisk
import CriticalFK.P231Unique
import CriticalFK.P1901Shift
import CriticalFK.P65Observables

/-! P1897: a chart of a caller, moved by a similarity, is a chart of the moved caller; fields and boundary lengths. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric MoT
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1897
open S11 P223
open S10 (heightGap)

variable {z a : ℂ} {q : QuantumChart} {D : Window}

/-- The chart q followed by the inverse similarity, with another disk. -/
def mvC (z : ℂ) (ha : a ≠ 0) (d : S04.DiskState) (q : QuantumChart) : QuantumChart :=
  ⟨d, ⟨fun x => (P1917.aff z a ha).symm (q.chart x), (P1917.aff z a ha).symm.continuous.comp q.chart.continuous⟩⟩

theorem mvC_embed (z : ℂ) (ha : a ≠ 0) (d : S04.DiskState) (q : QuantumChart) (w : ℂ) :
    (mvC z ha d q).embed w = (P1917.aff z a ha).symm (q.embed w) := rfl

theorem symm_pt (z : ℂ) (ha : a ≠ 0) (w : ℂ) : (P1917.aff z a ha).symm (pt w) = pt ((afH z ha).symm w) := by
  rw [Homeomorph.symm_apply_eq, P1917.aff_pt]
  exact congrArg pt ((afH z ha).apply_symm_apply w).symm

theorem symm_pole (z : ℂ) (ha : a ≠ 0) : (P1917.aff z a ha).symm pole = pole := by
  rw [Homeomorph.symm_apply_eq]; exact (P1917.aff_infty z ha).symm

theorem symm_ne (z : ℂ) (ha : a ≠ 0) {x : Sph} : (P1917.aff z a ha).symm x ≠ pole ↔ x ≠ pole := by
  rw [Ne, Homeomorph.symm_apply_eq]
  rw [show P1917.aff z a ha pole = pole from P1917.aff_infty z ha]

theorem value_symm (z : ℂ) (ha : a ≠ 0) {x : Sph} (hx : x ≠ pole) :
    value ((P1917.aff z a ha).symm x) = (afH z ha).symm (value x) := by
  obtain ⟨u, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  exact congrArg value (symm_pt z ha u)

theorem mvC_poles (z : ℂ) (ha : a ≠ 0) (d : S04.DiskState) (q : QuantumChart) : (mvC z ha d q).poles = q.poles := by
  ext w
  exact and_congr Iff.rfl (not_iff_not.1 (symm_ne z ha))

theorem mvC_off (z : ℂ) (ha : a ≠ 0) (d : S04.DiskState) (q : QuantumChart) : offPole (mvC z ha d q) = offPole q := by
  unfold offPole; rw [mvC_poles]

/-- The coordinate of q is the coordinate of the moved chart, moved forward. -/
theorem mvC_coord (z : ℂ) (ha : a ≠ 0) (d : S04.DiskState) (q : QuantumChart) {w : ℂ} (hw : w ∈ points (offPole q)) :
    af z a ((mvC z ha d q).coord w) = q.coord w := by
  rw [points_offPole, poles_closed] at hw
  have h : (mvC z ha d q).coord w = (afH z ha).symm (q.coord w) := value_symm z ha hw.2
  rw [h]; exact (afH z ha).apply_symm_apply _

theorem symm_diff (z : ℂ) (ha : a ≠ 0) : Differentiable ℂ (afH z ha).symm := by
  have : ((afH z ha).symm : ℂ → ℂ) = fun w => a⁻¹ * (-z + w) := rfl
  rw [this]; fun_prop

theorem mvC_fits (z : ℂ) (ha : a ≠ 0) (d : S04.DiskState) (h : Fits q D) : Fits (mvC z ha d q) (bk z a D) := by
  obtain ⟨⟨R, h1, u1, u2, u3, u4, u5⟩, h2⟩ := h
  refine ⟨⟨(P1917.aff z a ha).symm '' R, ?_, u1, ?_, ?_, ?_, fun w hw hp => ?_⟩, fun x hx y hy e => h2 hx hy ((P1917.aff z a ha).symm.injective e)⟩
  · ext w
    rw [mem_preimage, Homeomorph.image_symm, mem_preimage]
    show P1917.aff z a ha (pt w) ∈ R ↔ af z a w ∈ points D
    rw [P1917.aff_pt, ← h1]; rfl
  · exact ⟨(P1917.aff z a ha).symm.isOpenMap _ u2.1, u2.2.image _ (P1917.aff z a ha).symm.continuous.continuousOn⟩
  · exact (((P1917.aff z a ha).symm.injective.injOn (s := R)).bijOn_image).comp u3
  · exact (P1917.aff z a ha).symm.continuous.comp_continuousOn u4
  · have hq : q.sphereMap (pt w) ≠ pole := (symm_ne z ha).1 hp
    have hU : disc ∈ 𝓝 (pt w) := u1.1.mem_nhds hw
    have hc : ContinuousAt (fun v : ℂ => q.sphereMap (pt v)) w :=
      (u4.continuousAt hU).comp (f := fun v : ℂ => pt v) OnePoint.continuous_coe.continuousAt
    have he : ∀ᶠ v in 𝓝 w, q.sphereMap (pt v) ≠ pole := hc.eventually (isClosed_singleton.isOpen_compl.mem_nhds hq)
    have hd := (symm_diff z ha _).comp w (u5 w hw hq)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [he] with v hv using value_symm z ha hv

/-- **The reading of the moved field in the moved chart is the old reading.** -/
theorem mvC_pulls (z : ℂ) (ha : a ≠ 0) (d : S04.DiskState) (h : Fits q D) (γ : ℝ) {L : PlaneField} {k : Fld dWin} (τ : ℝ)
    (hp : q.Pulls (Q γ) L k) :
    (mvC z ha d q).Pulls (Q γ) (shift (S03F1.comp ⊤ (af z a) L) (Q γ * Real.log ‖a‖ + τ)) (shift k τ) := by
  have h' := mvC_fits z ha d h
  have hc := h'.coord_conf
  have hle : offPole q ≤ dWin := fun w hw => by
    have hw : w ∈ points (offPole q) := hw
    rw [points_offPole] at hw; exact P88.mem_disk.2 (mem_D.1 hw.1)
  refine ⟨?_, fun w hw => P230.noPointPart_shift (hp.2 w (by rwa [mvC_poles] at hw)) τ⟩
  show PullAdd _ (corr γ (mvC z ha d q).coord) _ (restrictField (offPole (mvC z ha d q)) (shift k τ))
  have key : restrictField (offPole (mvC z ha d q)) (shift k τ) = chg γ (offPole (mvC z ha d q)) (mvC z ha d q).coord
      (shift (S03F1.comp ⊤ (af z a) L) (Q γ * Real.log ‖a‖ + τ)) := by
    have e0 : restrictField (offPole q) k = chg γ (offPole q) q.coord L := by
      have h1 := h.coord_conf
      exact P11.pullAdd_of_relation (b := corr γ q.coord) h1 (h1.corr_cont γ) hp.1
    have e1 : shift (S03F1.comp ⊤ (af z a) L) (Q γ * Real.log ‖a‖ + τ) = shift (chg γ ⊤ (af z a) L) τ := by
      have hd : ∀ w, deriv (af z a) w = a := fun w => by
        have : HasDerivAt (af z a) a w := by
          have h0 := ((hasDerivAt_id w).const_mul a).const_add z
          rw [mul_one] at h0; exact h0
        exact this.deriv
      have hr : regular (⊤ : Window) (corr γ (af z a)) = regular ⊤ fun _ => Q γ * Real.log ‖a‖ :=
        S03S2.reg_congr fun w _ => by unfold corr; rw [hd]
      rw [S03S2.chg_eq γ (af_conf z ha), hr]
      show _ = shift (shift _ (Q γ * Real.log ‖a‖)) τ
      rw [P356.shift_shift]
    rw [e1, P65.chg_shift γ hc, chg_comp γ (af_conf z ha) hc, Lib.N21_2.restrict_shift (by rw [mvC_off]; exact hle)]
    congr 1
    have e2 : chg γ (offPole (mvC z ha d q)) (af z a ∘ (mvC z ha d q).coord) L = chg γ (offPole (mvC z ha d q)) q.coord L :=
      S03S2.chg_congr' γ (fun w hw => mvC_coord z ha d q (by rw [← mvC_off z ha d q]; exact hw)) L
    rw [e2, mvC_off]; exact e0
  intro φ
  obtain ⟨P, s1, s2, -, s4⟩ := Lib.N4_6FieldCompose.pullAdd_rule hc.diff hc.inj hc.maps (hc.corr_cont γ)
  exact ⟨P φ, s1 φ, s4 φ, by rw [key]; exact s2 _ φ⟩

/-- A reading of the restriction to the caller is a reading of the whole field, and conversely. -/
theorem pulls_res (h : Fits q D) (γ : ℝ) {L : PlaneField} {k : Fld dWin} :
    q.Pulls (Q γ) (restrictField D L) k ↔ q.Pulls (Q γ) L k := by
  have h1 := P231.coord_into h
  have h2 := h.coord_conf
  have e := S03S2.chg_rest γ h1 (le_top : D ≤ ⊤) L
  constructor
  · intro hp
    refine ⟨?_, hp.2⟩
    have e0 : restrictField (offPole q) k = chg γ (offPole q) q.coord L :=
      (P11.pullAdd_of_relation (b := corr γ q.coord) h1 (h1.corr_cont γ) hp.1).trans e
    intro φ
    obtain ⟨P, s1, s2, -, s4⟩ := Lib.N4_6FieldCompose.pullAdd_rule h2.diff h2.inj h2.maps (h2.corr_cont γ)
    exact ⟨P φ, s1 φ, s4 φ, (congrArg (fun T : Fld (offPole q) => T φ) e0).trans (s2 _ φ)⟩
  · intro hp
    refine ⟨?_, hp.2⟩
    have e0 : restrictField (offPole q) k = chg γ (offPole q) q.coord (restrictField D L) :=
      (P11.pullAdd_of_relation (b := corr γ q.coord) h2 (h2.corr_cont γ) hp.1).trans e.symm
    intro φ
    obtain ⟨P, s1, s2, -, s4⟩ := Lib.N4_6FieldCompose.pullAdd_rule h1.diff h1.inj h1.maps (h1.corr_cont γ)
    exact ⟨P φ, s1 φ, s4 φ, (congrArg (fun T : Fld (offPole q) => T φ) e0).trans (s2 _ φ)⟩

theorem shift_nil {U : Window} (h : Fld U) : shift h 0 = h :=
  DFunLike.ext _ _ fun φ => by rw [Lib.N25_2Pin.shift_apply]; ring

/-- **The mean of the moved caller**: if the second field is the first one, moved and raised by k gaps, the mean rises by k. -/
theorem mean_moved {q' : QuantumChart} (ha : a ≠ 0) (h : Fits q D) (h' : Fits q' (bk z a D)) {g : PlaneField} {t t' : Fld dWin} {m m' k : ℝ}
    (p : q.Pulls 0 (restrictField D g) t) (p' : q'.Pulls 0 (restrictField (bk z a D) (mvP z a k g)) t')
    (r : P231.Tr (shift t (-(m * heightGap)))) (r' : P231.Tr (shift t' (-(m' * heightGap)))) : m' = m + k := by
  have h0 := P231.Q_nil
  rw [← h0] at p
  have p1 := mvC_pulls z ha q.disk h 0 0 ((pulls_res h 0).1 p)
  have p2 := (pulls_res (mvC_fits z ha q.disk h) 0).2 p1
  rw [h0, zero_mul, zero_add, shift_nil, shift_nil] at p2
  have h3 := P1901.mean_shift (mvC_fits z ha q.disk h) h' p2 p' (c := k * heightGap)
    (P02.restrictField_shift_general le_top _ _) r r'
  have hg := P202.heightGap_pos'
  exact mul_right_cancel₀ hg.ne' (by rw [h3]; ring)

/-! ### The boundary length -/

/-- A disk whose field is raised by τ. -/
def upD (τ : ℝ) (d : S04.DiskState) : S04.DiskState := (shift d.1 τ, d.2.1, S04.finiteVersion (ENNReal.ofReal (Real.exp τ) • (d.2.2 : Measure ℂ)))

theorem upD_len (τ : ℝ) (d : S04.DiskState) : ((upD τ d).2.2 : Measure ℂ) = ENNReal.ofReal (Real.exp τ) • (d.2.2 : Measure ℂ) := by
  have : IsFiniteMeasure (ENNReal.ofReal (Real.exp τ) • (d.2.2 : Measure ℂ)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  exact P91.finiteVersion_coe _

theorem upD_unit (τ : ℝ) (d : S04.DiskState) : S05.unitField 2 (upD τ d) = shift (S05.unitField 2 d) τ := by
  rw [unit_eq, unit_eq]
  unfold hfield upD
  rw [P65.chg_shift 2 S06P9.conf_log, P65.chg_shift 2 P88.conf_uncayley]

theorem upD_good (τ : ℝ) {d : S04.DiskState} (g : GoodDisk d) : GoodDisk (upD τ d) := by
  have e : hfield (upD τ d) = shift (hfield d) τ := P65.chg_shift 2 S06P9.conf_log _ _
  have hp : ENNReal.ofReal (Real.exp τ) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos τ)).ne'
  refine ⟨?_, ?_, by rw [e]; exact crit_shift g.crit τ⟩
  · rw [upD_len, e, half_shift, Measure.map_smul _ P91.measurable_bd.aemeasurable, g.len]
  · obtain ⟨s, hs, c1, c2, c3, c4⟩ := g.circle
    refine ⟨Real.exp τ * s, mul_pos (Real.exp_pos τ) hs, ?_⟩
    rw [upD_len]
    refine ⟨by rw [Measure.smul_apply, c1, smul_zero], ?_, fun w => by rw [Measure.smul_apply, c3, smul_zero], fun O hO hn => ?_⟩
    · rw [Measure.smul_apply, c2, smul_eq_mul, ENNReal.ofReal_mul (Real.exp_pos τ).le]
    · rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_pos hp (c4 O hO hn).ne'

/-- **The length in the moved window**, multiplied by the exponential of the constant. -/
theorem length_moved {q' : QuantumChart} {D' O : Window} (ha : a ≠ 0) (h : Fits q D) (h' : Fits q' D') (hD : D' = bk z a D) {L L' : PlaneField} (τ : ℝ)
    (p : q.Pulls 2 L (S05.unitField 2 q.disk)) (p' : q'.Pulls 2 L' (S05.unitField 2 q'.disk))
    (hL : restrictField O L' = restrictField O (shift (S03F1.comp ⊤ (af z a) L) (2 * Real.log ‖a‖ + τ)))
    (g : GoodDisk q.disk) (g' : GoodDisk q'.disk) :
    (((q'.disk.2.2 : Measure ℂ).map q'.embed).restrict (onSphere O)).map (P1917.aff z a ha) =
      ENNReal.ofReal (Real.exp τ) • ((q.disk.2.2 : Measure ℂ).map q.embed).restrict (P1917.aff z a ha '' onSphere O) := by
  have hQ : Q 2 = 2 := by unfold Q QuantumZipper.Qc; norm_num
  subst hD
  have p2 := mvC_pulls z ha (upD τ q.disk) h 2 τ (by rw [hQ]; exact p)
  rw [hQ] at p2
  have h3 := length_local h' (mvC_fits z ha (upD τ q.disk) h) (O := O) rfl p' (by rw [show (mvC z ha (upD τ q.disk) q).disk = upD τ q.disk from rfl, upD_unit]; exact p2)
    hL g' (upD_good τ g)
  have me := (P1917.aff z a ha).symm.continuous.measurable
  have mf := (P1917.aff z a ha).continuous.measurable
  have hO : MeasurableSet (onSphere O) := (open_on O).measurableSet
  have hq : Measurable q.embed := q.continuous_embed.measurable
  rw [h3, show ((mvC z ha (upD τ q.disk) q).disk.2.2 : Measure ℂ) = _ from upD_len τ q.disk,
    show (mvC z ha (upD τ q.disk) q).embed = (P1917.aff z a ha).symm ∘ q.embed from rfl,
    Measure.map_smul _ (me.comp hq).aemeasurable, Measure.restrict_smul, Measure.map_smul _ mf.aemeasurable]
  congr 1
  rw [← Measure.map_map me hq, Measure.restrict_map me hO, Measure.map_map mf me]
  have e1 : (P1917.aff z a ha : Sph → Sph) ∘ (P1917.aff z a ha).symm = id := funext fun x => (P1917.aff z a ha).apply_symm_apply x
  rw [e1, Measure.map_id, Homeomorph.image_eq_preimage_symm]

end CriticalFK.P1897
#print axioms CriticalFK.P1897.mvC_pulls
#print axioms CriticalFK.P1897.length_moved
