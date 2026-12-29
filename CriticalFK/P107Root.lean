import CriticalFK.P104Arc
import CriticalFK.P88Fields

/-! P107: a disk with one boundary mark is moved to a representative which depends on its class
only: the mark goes to `1`, the two real parameters left are fixed by two centres of the area
(P104), and field, area and length are carried along. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal ComplexConjugate
namespace CriticalFK.P107
open S04 P104
open P88 (autM autI)
open MoT.Sk26 (rootAt)
open MoT.S26TR4 (measurable_rootAt₂)

/-! ### The automorphism -/

def pa (s b : ℝ) (y : ℂ) : ℂ := S04.cayley (((Real.exp s : ℝ) : ℂ) * rootAt y 0 + b)
def pl (s b : ℝ) (y : ℂ) : ℂ := y * (1 - conj (pa s b y)) / (1 - pa s b y)

theorem aut_param {y : ℂ} (hy : ‖y‖ = 1) (s b : ℝ) {g : DiskAut}
    (h1 : ∀ w ∈ points hWin, P104.back s b y w = autMap g (S04.cayley w)) (h2 : autMap g 1 = y) :
    g.1 = (pa s b y, pl s b y) := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hw : (((Real.exp s : ℝ) : ℂ) * rootAt y 0 + b) ∈ points hWin := by
    show 0 < Complex.im _
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    exact mul_pos (Real.exp_pos _) (rootAt_pos hy h0)
  have h3 := h1 _ hw
  rw [back_rootAt hy h0] at h3
  have hc : ‖pa s b y‖ ≤ 1 := (P88.mem_disk.1 (P88.conf_cayley.maps hw)).le
  have ha : g.1.1 = pa s b y := by
    have h4 : autMap g (pa s b y) = 0 := h3.symm
    rw [P88.autMap_def, div_eq_zero_iff] at h4
    rcases h4 with h4 | h4
    · exact (sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (P88.unit_ne g))).symm
    · exact absurd h4 (P88.one_sub_ne g.2.1 hc)
  refine Prod.ext ha ?_
  have h5 : (1 : ℂ) - g.1.1 ≠ 0 := fun h => by
    have := g.2.1; rw [← sub_eq_zero.1 h, norm_one] at this; exact lt_irrefl _ this
  have h6 := P88.one_sub_ne g.2.1 (z := 1) (by simp)
  rw [P88.autMap_def, div_eq_iff h6, mul_one] at h2
  show g.1.2 = y * (1 - conj (pa s b y)) / (1 - pa s b y)
  rw [← ha, eq_div_iff h5, h2]

theorem param_ok {y : ℂ} (hy : ‖y‖ = 1) (s b : ℝ) : ‖pa s b y‖ < 1 ∧ ‖pl s b y‖ = 1 := by
  obtain ⟨g, h1, h2⟩ := back_aut hy s b
  have := aut_param hy s b h1 h2
  exact ⟨by have h := g.2.1; rwa [this] at h, by have h := g.2.2; rwa [this] at h⟩

/-- The automorphism which carries the canonical chart to the disk. -/
def G (d : S05.D) : DiskAut :=
  ⟨(pa (gs d.1.2.1 (mk1 d.2)) (gb d.1.2.1 (mk1 d.2)) (mk1 d.2), pl (gs d.1.2.1 (mk1 d.2)) (gb d.1.2.1 (mk1 d.2)) (mk1 d.2)),
    param_ok (mk1_norm _) _ _⟩

theorem G_spec (d : S05.D) : (∀ w ∈ points hWin, P104.back (gs d.1.2.1 (mk1 d.2)) (gb d.1.2.1 (mk1 d.2)) (mk1 d.2) w =
    autMap (G d) (S04.cayley w)) ∧ autMap (G d) 1 = mk1 d.2 := by
  obtain ⟨g, h1, h2⟩ := back_aut (mk1_norm d.2) (gs d.1.2.1 (mk1 d.2)) (gb d.1.2.1 (mk1 d.2))
  have : G d = g := Subtype.ext (aut_param (mk1_norm d.2) _ _ h1 h2).symm
  rw [this]; exact ⟨h1, h2⟩

theorem measurable_G : Measurable G := by
  have hy : Measurable fun d : S05.D => mk1 d.2 := measurable_mk1.comp measurable_snd
  have hm : Measurable fun d : S05.D => d.1.2.1 := measurable_fst.snd.fst
  have hs := measurable_gs hm hy
  have hb := measurable_gb hm hy
  have ha : Measurable fun d : S05.D => pa (gs d.1.2.1 (mk1 d.2)) (gb d.1.2.1 (mk1 d.2)) (mk1 d.2) := by
    unfold pa
    exact P88.measurable_cayley.comp (((Complex.measurable_ofReal.comp hs.exp).mul
      (measurable_rootAt₂.comp (hy.prodMk measurable_const))).add (Complex.measurable_ofReal.comp hb))
  have hl : Measurable fun d : S05.D => pl (gs d.1.2.1 (mk1 d.2)) (gb d.1.2.1 (mk1 d.2)) (mk1 d.2) := by
    unfold pl
    exact (hy.mul (measurable_const.sub (Complex.continuous_conj.measurable.comp ha))).div (measurable_const.sub ha)
  exact (ha.prodMk hl).subtype_mk

theorem measurable_I : Measurable autI := by
  have h1 : Measurable fun g : DiskAut => g.1.1 := measurable_subtype_coe.fst
  have h2 : Measurable fun g : DiskAut => g.1.2 := measurable_subtype_coe.snd
  exact ((h2.mul h1).neg.prodMk (Complex.continuous_conj.measurable.comp h2)).subtype_mk

/-! ### The representative -/

/-- The disks which are moved. -/
def Ok (d : S05.D) : Prop := GoodD (d, d.2) ∧ (d.1.2.2 : Measure ℂ) boundaryCircleᶜ = 0

def move (d : S05.D) (z : ℂ) : ℂ := autMap (autI (G d)) z

theorem mvA : Measurable fun p : S05.D × ℂ => G p.1 := measurable_G.comp measurable_fst
theorem mvB : Measurable fun p : S05.D × ℂ => autI (G p.1) := measurable_I.comp mvA
theorem mvC : Measurable fun p : S05.D × ℂ => (autI (G p.1), p.2) := mvB.prodMk measurable_snd
theorem mvD : Measurable ((fun p : DiskAut × ℂ => autMap p.1 p.2) ∘ (fun p : S05.D × ℂ => (autI (G p.1), p.2))) :=
  P88.measurable_autMap2.comp mvC
theorem measurable_move : Measurable fun p : S05.D × ℂ => move p.1 p.2 := mvD

theorem measurable_move1 (d : S05.D) : Measurable (move d) := P88.measurable_autMap _

def rep (γ : ℝ) (d : S05.D) : S05.D :=
  ((chg γ quantumStrip Complex.exp (canon γ (S05.unitField γ d.1) (d.1.2.1 : Measure ℂ) (mk1 d.2)),
    d.1.2.1.map (move d), d.1.2.2.map (move d)), 1)

open Classical in
def root (γ : ℝ) (d : S05.D) : S05.D := if Ok d then rep γ d else ((0, 0, 0), 1)

theorem measurable_moved {m : S05.D → FiniteMeasure ℂ} (hm : Measurable m) :
    Measurable fun d => (m d).map (move d) := by
  refine Measurable.subtype_mk (h := fun d => ((m d).map (move d)).2) ?_
  exact P88.measurable_map_family (κ := fun d : S05.D => (m d : Measure ℂ)) (φ := move)
    (measurable_subtype_coe.comp hm) (fun d => (m d).2) measurable_move

theorem measurable_rep (γ : ℝ) : Measurable (rep γ) := by
  have h1 : Measurable fun d : S05.D => canon γ (S05.unitField γ d.1) (d.1.2.1 : Measure ℂ) (mk1 d.2) :=
    measurable_canon_fam γ (u := fun d : S05.D => S05.unitField γ d.1) (m := fun d => d.1.2.1) (y := fun d => mk1 d.2)
      ((measurable_unitField γ).comp measurable_fst) measurable_fst.snd.fst (measurable_mk1.comp measurable_snd) fun _ => mk1_norm _
  exact (((measurable_chg γ S06O2.conf_exp).comp h1).prodMk
    ((measurable_moved measurable_fst.snd.fst).prodMk (measurable_moved measurable_fst.snd.snd))).prodMk measurable_const

theorem measurableSet_ok : MeasurableSet {d : S05.D | Ok d} := by
  have h1 : MeasurableSet {d : S05.D | GoodD (d, d.2)} :=
    (measurable_id.prodMk measurable_snd : Measurable fun d : S05.D => ((d, d.2) : S05.MarkedD)) measurableSet_good
  exact h1.inter (measurableSet_eq_fun ((Measure.measurable_coe P88.meas_circle.compl).comp
    (measurable_subtype_coe.comp measurable_fst.snd.snd)) measurable_const)

theorem measurable_root (γ : ℝ) : Measurable (root γ) := by
  classical exact Measurable.ite measurableSet_ok (measurable_rep γ) measurable_const

/-! ### A good disk is equivalent to its representative -/

theorem ok_supported {d : S05.D} (h : Ok d) : S05.DiskDataSupported d.1 :=
  ⟨measure_mono_null (compl_subset_compl.2 Metric.ball_subset_closedBall) h.1.2.1, h.2⟩

theorem cont_aut (g : DiskAut) : ContinuousOn (autMap g) (Metric.closedBall 0 1) := fun z hz => by
  have h2 := P88.one_sub_ne (a := g.1.1) g.2.1 (mem_closedBall_zero_iff.1 hz)
  have : ContinuousAt (autMap g) z := by
    unfold autMap
    exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) h2
  exact this.continuousWithinAt

theorem aut_onto (g : DiskAut) : ConfOnto (autMap g) dWin dWin :=
  ⟨(P88.conf_aut g).diff, (P88.conf_aut g).maps, (P88.conf_aut g).inj, fun w hw =>
    ⟨autMap (autI g) w, (P88.conf_aut _).maps hw, P88.autMap_autI g (P88.mem_disk.1 hw).le⟩⟩

theorem mark_aut (g : DiskAut) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    bdryMark dWin x = (bdryMark dWin (autMap g x)).comap (autMap g) ⊓ 𝓟 (points dWin) := by
  have e : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; rw [P88.mem_disk, mem_ball_zero_iff]
  have hc : ∀ (k : DiskAut) {z : ℂ}, ‖z‖ ≤ 1 → Tendsto (autMap k) (𝓝 z ⊓ 𝓟 (points dWin)) (𝓝 (autMap k z)) :=
    fun k z hz => ((cont_aut k) z (mem_closedBall_zero_iff.2 hz)).mono_left
      (inf_le_inf_left _ (principal_mono.2 (e ▸ Metric.ball_subset_closedBall)))
  unfold bdryMark
  refine le_antisymm (le_inf ?_ inf_le_right) (le_inf ?_ inf_le_right)
  · rw [← tendsto_iff_comap]
    refine tendsto_inf.2 ⟨hc g hx, ?_⟩
    exact (tendsto_principal_principal.2 (P88.conf_aut g).maps).mono_left inf_le_right
  · have h1 := hc (autI g) (P88.autMap_le g hx)
    rw [P88.autI_autMap g hx] at h1
    have h2 : Tendsto (fun z => autMap (autI g) (autMap g z)) (Filter.comap (autMap g) (𝓝 (autMap g x) ⊓ 𝓟 (points dWin)) ⊓ 𝓟 (points dWin)) (𝓝 x) :=
      h1.comp (tendsto_comap.mono_left inf_le_left)
    refine (tendsto_id'.1 (h2.congr' ?_))
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    exact P88.autI_autMap g (P88.mem_disk.1 hz).le

theorem moved_back {d : S05.D} {m : Measure ℂ} (h : ∀ᵐ z ∂m, ‖z‖ ≤ 1) : (m.map (move d)).map (autMap (G d)) = m := by
  rw [Measure.map_map (P88.measurable_autMap _) (measurable_move1 d)]
  conv_rhs => rw [← Measure.map_id (μ := m)]
  exact Measure.map_congr (h.mono fun z hz => P88.autMap_autI (G d) hz)

theorem move_le {d : S05.D} {z : ℂ} (h : ‖z‖ ≤ 1) : ‖move d z‖ ≤ 1 := P88.autMap_le _ h

theorem ae_closed {m : Measure ℂ} (h : m (Metric.closedBall 0 1)ᶜ = 0) : ∀ᵐ z ∂m, ‖z‖ ≤ 1 := by
  rw [ae_iff]; convert h using 2; ext z; simp

theorem ae_circle {m : Measure ℂ} (h : m boundaryCircleᶜ = 0) : ∀ᵐ z ∂m, ‖z‖ = 1 := by
  rw [ae_iff]; exact h

theorem rep_supported {γ : ℝ} {d : S05.D} (h : Ok d) : S05.DiskDataSupported (rep γ d).1 := by
  constructor
  · show ((d.1.2.1.map (move d) : FiniteMeasure ℂ) : Measure ℂ) _ = 0
    rw [FiniteMeasure.toMeasure_map, Measure.map_apply (measurable_move1 d) Metric.isClosed_closedBall.measurableSet.compl]
    have := ae_closed (ok_supported h).1
    refine measure_mono_null (fun z hz => ?_) (ok_supported h).1
    exact fun k => hz (mem_closedBall_zero_iff.2 (move_le (mem_closedBall_zero_iff.1 k)))
  · show ((d.1.2.2.map (move d) : FiniteMeasure ℂ) : Measure ℂ) _ = 0
    rw [FiniteMeasure.toMeasure_map, Measure.map_apply (measurable_move1 d) P88.meas_circle.compl]
    refine measure_mono_null (fun z hz => ?_) h.2
    exact fun k => hz (P88.autMap_circle _ k)

/-- **A good disk is equivalent to its representative.** -/
theorem root_equiv {γ : ℝ} {d : S05.D} (h : Ok d) {V : Type} {F : S05.D → V} (hF : S05.RootInvariant γ F) :
    F (root γ d) = F d := by
  have hr : root γ d = rep γ d := by classical exact ite_eq_left h
  have hx : mk1 d.2 = d.2 := mk1_eq h.1.1
  obtain ⟨g1, g2⟩ := G_spec d
  rw [hx] at g2
  rw [hr]
  refine (hF d (rep γ d) (autMap (G d)) (ok_supported h) (rep_supported h) (aut_onto _) (cont_aut _) ?_ ?_ ?_).symm
  · unfold S05.rootSurface Srf.pull
    have e1 : S05.unitField γ (rep γ d).1 = chg γ dWin (autMap (G d)) (S05.unitField γ d.1) := by
      show chg γ dWin (Complex.log ∘ uncayley) (chg γ quantumStrip Complex.exp _) = _
      rw [chg_comp γ S06O2.conf_exp (S06P9.conf_log.comp P88.conf_uncayley)]
      unfold canon
      rw [chg_comp γ (conf_back (mk1_norm _) _ _) (S06O2.conf_exp.comp (S06P9.conf_log.comp P88.conf_uncayley))]
      refine S03S2.chg_congr' γ (fun w hw => ?_) _
      have hu : uncayley w ∈ points hWin := P88.conf_uncayley.maps hw
      have hu0 : uncayley w ≠ 0 := fun k => by
        have h0 : 0 < (uncayley w).im := hu
        rw [k] at h0; simp at h0
      show P104.back _ _ _ (Complex.exp (Complex.log (uncayley w))) = _
      rw [Complex.exp_log hu0, g1 _ hu, P88.cayley_uncayley (P88.ne_one_of (P88.mem_disk.1 hw))]
    have e2 : bdryMark dWin (rep γ d).2 = (bdryMark dWin d.2).comap (autMap (G d)) ⊓ 𝓟 (points dWin) := by
      have := mark_aut (G d) (x := 1) norm_one.le
      rwa [g2] at this
    simp only
    rw [e1, e2]
  · show (d.1.2.1 : Measure ℂ) = ((d.1.2.1.map (move d) : FiniteMeasure ℂ) : Measure ℂ).map _
    rw [FiniteMeasure.toMeasure_map, moved_back (ae_closed (ok_supported h).1)]
  · show (d.1.2.2 : Measure ℂ) = ((d.1.2.2.map (move d) : FiniteMeasure ℂ) : Measure ℂ).map _
    rw [FiniteMeasure.toMeasure_map, moved_back ((ae_circle h.2).mono fun z hz => hz.le)]

/-! ### Equivalent disks have the same representative -/

theorem back_aut_eq (g : DiskAut) {y : ℂ} (hy : ‖y‖ = 1) {m : Measure ℂ} [IsFiniteMeasure m]
    (h0 : m ≠ 0) (hb : ∀ᵐ z ∂m, ‖z‖ < 1) {w : ℂ} (hw : w ∈ points hWin) :
    P104.back (gs (m.map (autMap g)) (autMap g y)) (gb (m.map (autMap g)) (autMap g y)) (autMap g y) w =
      autMap g (P104.back (gs m y) (gb m y) y w) := by
  obtain ⟨A, T, hA, hAT⟩ := rootAt_aut g hy
  have hgy : ‖autMap g y‖ = 1 := P88.autMap_circle g hy
  have hgm := (P88.measurable_autMap g).aemeasurable (μ := m)
  have hA' : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA.ne'
  have e1 : gs (m.map (autMap g)) (autMap g y) = gs m y - Real.log A := by
    unfold gs
    rw [cen_map hgm (mlog _).aestronglyMeasurable, ← cen_add h0 (mlog y).aestronglyMeasurable]
    refine cen_congr (hb.mono fun z hz => ?_)
    have hp := rootAt_pos hy hz
    simp only
    rw [hAT z hz, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero, Real.log_mul hA.ne' hp.ne', add_comm]
  have e2 : Real.exp (gs m y - Real.log A) = Real.exp (gs m y) / A := by rw [Real.exp_sub, Real.exp_log hA]
  have e3 : gb (m.map (autMap g)) (autMap g y) = gb m y - Real.exp (gs m y) * T / A := by
    unfold gb
    rw [e1, cen_map hgm (mre _ _).aestronglyMeasurable, ← cen_add h0 (mre y _).aestronglyMeasurable]
    refine cen_congr (hb.mono fun z hz => ?_)
    simp only
    rw [hAT z hz, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, e2]
    field_simp
  have hw' : 0 < w.im := hw
  set z := P104.back (gs m y) (gb m y) y w with hz
  have hz1 : ‖z‖ < 1 := back_lt hy _ _ hw'
  have h1 : rootAt y z = ((Real.exp (-gs m y) : ℝ) : ℂ) * (w - gb m y) := rootAt_back hy _ _ hw'
  have h2 := back_rootAt hgy (P88.autMap_lt g hz1) (gs (m.map (autMap g)) (autMap g y)) (gb (m.map (autMap g)) (autMap g y))
  rw [← h2]
  congr 1
  rw [hAT z hz1, h1, e1, e3, e2]
  have h3 := exp_cancel (gs m y)
  push_cast at h3 ⊢
  field_simp
  linear_combination (-(A : ℂ)) * (w - gb m y) * h3

/-- **The representative depends on the class only.** -/
theorem root_inv (γ : ℝ) : S05.RootInvariant γ (root γ) := by
  intro d d' f s1 s2 hf hc hs ha hl
  have hms : S05.markedSurface γ (d', d'.2) = (S05.markedSurface γ (d, d.2)).pull γ dWin f := by
    unfold S05.rootSurface Srf.pull at hs
    injection hs with _ h2 h3
    have h4 := congrFun h3 0
    unfold S05.markedSurface Srf.pull
    simp only at h2 h4 ⊢
    rw [h2]
    congr 1
    funext i; fin_cases i <;> exact h4
  obtain ⟨g, hg⟩ := exists_aut hf hc
  obtain ⟨i1, i2⟩ := canonD_inv (d := (d, d.2)) (d' := (d', d'.2)) s2 hf hc hms ha
  have hok : Ok d ↔ Ok d' := by
    unfold Ok; rw [i1]; exact and_congr_right fun _ => ⟨fun _ => s2.2, fun _ => s1.2⟩
  classical
  by_cases h' : Ok d'
  swap
  · unfold root; rw [ite_eq_right h', ite_eq_right (mt hok.1 h')]
  have h := hok.2 h'
  have r1 : root γ d = rep γ d := ite_eq_left h
  have r2 : root γ d' = rep γ d' := ite_eq_left h'
  have m1 := mk1_eq h.1.1
  have m2 := mk1_eq h'.1.1
  dsimp only at m1 m2
  have hy : d.2 = autMap g d'.2 := by
    obtain ⟨-, q2, -⟩ := surf_field hms
    obtain ⟨h2, h3⟩ := mark_map hf hc q2 (Or.inr h'.1.1.le)
    exact h3.trans (hg (mem_closedBall_zero_iff.2 h2))
  have hA : (d.1.2.1 : Measure ℂ) = (d'.1.2.1 : Measure ℂ).map (autMap g) :=
    ha.trans (Measure.map_congr ((ae_closed s2.1).mono fun z hz => hg (mem_closedBall_zero_iff.2 hz)))
  have hL : (d.1.2.2 : Measure ℂ) = (d'.1.2.2 : Measure ℂ).map (autMap g) :=
    hl.trans (Measure.map_congr ((ae_circle s2.2).mono fun z hz => hg (mem_closedBall_zero_iff.2 hz.le)))
  have hb : ∀ᵐ z ∂(d'.1.2.1 : Measure ℂ), ‖z‖ < 1 := by
    have := h'.1.2.1; rw [ae_iff]; convert this using 2; ext z; simp
  -- the two automorphisms
  have hG : ∀ z : ℂ, ‖z‖ ≤ 1 → autMap (G d) z = autMap g (autMap (G d') z) := by
    have o : EqOn (autMap (G d)) (autMap g ∘ autMap (G d')) (Metric.ball 0 1) := fun z hz => by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      have hu : uncayley z ∈ points hWin := P88.conf_uncayley.maps (P88.mem_disk.2 hz1)
      have a1 := (G_spec d).1 _ hu
      have a2 := (G_spec d').1 _ hu
      rw [P88.cayley_uncayley (P88.ne_one_of hz1)] at a1 a2
      rw [← a1, Function.comp_apply, ← a2, m1, m2, hy, hA]
      exact back_aut_eq g h'.1.1 h'.1.2.2 hb hu
    have hmap : MapsTo (autMap (G d')) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun z hz =>
      mem_closedBall_zero_iff.2 (P88.autMap_le _ (mem_closedBall_zero_iff.1 hz))
    have := o.of_subset_closure (cont_aut _) ((cont_aut g).comp (cont_aut _) hmap) Metric.ball_subset_closedBall
      (by rw [closure_ball _ one_ne_zero])
    exact fun z hz => this (mem_closedBall_zero_iff.2 hz)
  have hM : ∀ z : ℂ, ‖z‖ ≤ 1 → move d (autMap g z) = move d' z := fun z hz => by
    have k1 : autMap (G d) (move d' z) = autMap g z := by
      rw [hG _ (move_le hz)]; unfold move; rw [P88.autMap_autI _ hz]
    unfold move at k1 ⊢
    rw [← k1, P88.autI_autMap _ (P88.autMap_le _ hz)]
  rw [r1, r2]
  unfold rep
  have q1 : canon γ (S05.unitField γ d.1) (d.1.2.1 : Measure ℂ) (mk1 d.2) =
      canon γ (S05.unitField γ d'.1) (d'.1.2.1 : Measure ℂ) (mk1 d'.2) := by
    rw [m1, m2]; exact i2 h'.1
  have q2 : d.1.2.1.map (move d) = d'.1.2.1.map (move d') := by
    refine FiniteMeasure.toMeasure_injective ?_
    rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map, hA,
      Measure.map_map (measurable_move1 d) (P88.measurable_autMap g)]
    exact Measure.map_congr ((ae_closed s2.1).mono hM)
  have q3 : d.1.2.2.map (move d) = d'.1.2.2.map (move d') := by
    refine FiniteMeasure.toMeasure_injective ?_
    rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map, hL,
      Measure.map_map (measurable_move1 d) (P88.measurable_autMap g)]
    exact Measure.map_congr ((ae_circle s2.2).mono fun z hz => hM z hz.le)
  rw [q1, q2, q3]

end CriticalFK.P107
#print axioms CriticalFK.P107.root_inv
#print axioms CriticalFK.P107.root_equiv
