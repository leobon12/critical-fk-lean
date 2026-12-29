import CriticalFK.S44StatementsField
import CriticalFK.S44StatementsMap
import CriticalFK.S44Bridge
import CriticalFK.P101Chart
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.PullAddCongr
import CriticalFK.P431Coupling
import CriticalFK.P88Fields
import CriticalFK.P112Pinch
import CriticalFK.P227Transfer
import IGBlueprint.Lib.N14_2Null

/-! P466, almost sure facts about the exploration, for marks independent of the field: a property of the half-plane field passes to the disk; the
loops do not touch the circle; a fixed point of the circle is not visited. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S07 S44
open P110 (Mo Mi)

/-! ### The field of `crit`, jointly measurable (as in P463) -/

theorem chart_value {x y : ℂ} (hd : GoodMarks x y) {z : ℂ} (hz : 0 ≤ z.im) :
    localCoord (S05.parentChart (geometricMarks x y)) z = Mo x (P101.mid x y) z := by
  have h := P101.unitChart_eq (d := geometricMarks x y) hd.1 hd.2.1 hd.2.2 hz
  unfold S05.unitParentChart at h
  rwa [ite_eq_right (P101.cayley_ne_one _), P101.uncayley_cayley hz] at h

theorem mo_conf {x y : ℂ} (hd : GoodMarks x y) : MoT.Conf (Mo x (P101.mid x y)) hWin dWin :=
  P101.conf_mo hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2)

theorem chord_eq (c : ℝ) {x y : ℂ} (hd : GoodMarks x y) (J : Fld dWin) :
    chordField c x y J = pullAdd hWin (Mo x (P101.mid x y)) (fun _ => -c) J :=
  IGBlueprint.Lib.PullAddCongr.pullAdd_congr (V := hWin) (fun z hz => chart_value hd (le_of_lt (show 0 < z.im from hz))) _ _

theorem measurableSet_good : MeasurableSet {q : ℂ × ℂ | GoodMarks q.1 q.2} :=
  (P91.measurableSet_circle.preimage measurable_fst).inter ((P91.measurableSet_circle.preimage measurable_snd).inter
    (measurableSet_eq_fun measurable_fst measurable_snd).compl)

theorem good_std : GoodMarks (1 : ℂ) (-1) := by
  refine ⟨by simp [S04.boundaryCircle], by simp [S04.boundaryCircle], fun h => ?_⟩
  have := congrArg Complex.re h
  norm_num at this

/-- The marks, or fixed ones where the marks are not good. -/
def mk (q : ℂ × ℂ) : ℂ × ℂ := if GoodMarks q.1 q.2 then q else (1, -1)

theorem mk_good (q : ℂ × ℂ) : GoodMarks (mk q).1 (mk q).2 := by
  unfold mk; split_ifs with h
  · exact h
  · exact good_std

theorem measurable_mk : Measurable mk := Measurable.ite measurableSet_good measurable_id measurable_const

/-- The field, with good marks everywhere. -/
def fld (c : ℝ) (p : (ℂ × ℂ) × Fld dWin) : HField := chordField c (mk p.1).1 (mk p.1).2 p.2

theorem fld_eq (c : ℝ) {x y : ℂ} (h : GoodMarks x y) (J : Fld dWin) : fld c ((x, y), J) = chordField c x y J := by
  have e : mk (x, y) = (x, y) := ite_eq_left h
  unfold fld; rw [e]

theorem measurable_fld (c : ℝ) : Measurable (fld c) := by
  have h := IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (Ω := ℂ × ℂ) (U := dWin) (V := hWin)
    (fun q => Mo (mk q).1 (P101.mid (mk q).1 (mk q).2)) (fun _ _ => -c)
    (fun q => (mo_conf (mk_good _)).diff) (fun q => (mo_conf (mk_good _)).inj) (fun q => (mo_conf (mk_good _)).maps)
    (fun z _ => by
      have h2 : Measurable fun q : ℂ × ℂ => P101.mid (mk q).1 (mk q).2 := P101.measurable_mid.comp measurable_mk
      have h3 : Measurable fun q : ℂ × ℂ => (mk q).1 := measurable_mk.fst
      unfold P110.Mo
      fun_prop)
    (fun q => continuousOn_const) (fun z _ => measurable_const)
  convert h.comp measurable_swap using 1
  funext p
  exact chord_eq _ (mk_good _) _

/-- The first two clauses of `Q13_transport`. -/
abbrev Fair (c : ℝ) : Prop := ∀ x y, GoodMarks x y →
  Measurable (chordField c x y) ∧ (levelLaw c).map (chordField c x y) = gffLaw hWin (fun _ => 0)

section Transfer
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {X Y : Ω → ℂ} {c : ℝ}

instance level_prob (c : ℝ) : IsProbabilityMeasure (levelLaw c) :=
  P202.isProbability_gff P227.disc_greenian.2 _

/-- **Transfer.** -/
theorem ae_field (hc : Fair c) (hX : Measurable X) (hY : Measurable Y) (hg : ∀ᵐ ω ∂ν, GoodMarks (X ω) (Y ω))
    {R : Ω → HField → Prop} (hR : MeasurableSet {p : Ω × HField | R p.1 p.2})
    (h : ∀ᵐ ω ∂ν, ∀ᵐ k ∂zeroLaw, R ω k) : ∀ᵐ w ∂ν.prod (levelLaw c), R w.1 (chordField c (X w.1) (Y w.1) w.2) := by
  have h0 : Measurable fun w : Ω × Fld dWin => (((X w.1, Y w.1), w.2) : (ℂ × ℂ) × Fld dWin) := by fun_prop
  have hm : Measurable fun w : Ω × Fld dWin => fld c ((X w.1, Y w.1), w.2) := (measurable_fld c).comp h0
  have hs : MeasurableSet {w : Ω × Fld dWin | R w.1 (fld c ((X w.1, Y w.1), w.2))} := hR.preimage (measurable_fst.prodMk hm)
  have h1 : ∀ᵐ w ∂ν.prod (levelLaw c), R w.1 (fld c ((X w.1, Y w.1), w.2)) := by
    refine (Measure.ae_prod_iff_ae_ae hs).2 ?_
    filter_upwards [h, hg] with ω hω hgω
    obtain ⟨m1, m2⟩ := hc _ _ hgω
    have hω' : ∀ᵐ k ∂(levelLaw c).map (chordField c (X ω) (Y ω)), R ω k := by rw [m2]; exact hω
    filter_upwards [ae_of_ae_map m1.aemeasurable hω'] with J hJ
    rw [fld_eq c hgω]; exact hJ
  have h2 : ∀ᵐ w ∂ν.prod (levelLaw c), GoodMarks (X w.1) (Y w.1) := Measure.quasiMeasurePreserving_fst.ae hg
  filter_upwards [h1, h2] with w hw hw'
  rwa [fld_eq c hw'] at hw

/-- The same for a property without marks; no measurability is asked. -/
theorem ae_field' (hc : Fair c) (hX : Measurable X) (hY : Measurable Y) (hg : ∀ᵐ ω ∂ν, GoodMarks (X ω) (Y ω))
    {R : HField → Prop} (h : ∀ᵐ k ∂zeroLaw, R k) : ∀ᵐ w ∂ν.prod (levelLaw c), R (chordField c (X w.1) (Y w.1) w.2) := by
  obtain ⟨S, hS, hSm, hSR⟩ := h.exists_measurable_mem
  refine (ae_field hc hX hY hg (R := fun _ k => k ∈ S) (hSm.preimage measurable_snd) (ae_of_all _ fun _ => hS)).mono fun w hw => hSR _ hw

end Transfer

/-! ### Loops are off the real line, fixed points are missed -/

theorem toHalf_conf' : MoT.Conf toHalf dWin hWin := by
  have e : toHalf = fun w => ((2 : ℝ) : ℂ) * S04.uncayley w := by
    funext w; unfold toHalf S04.uncayley; push_cast; ring
  have c := P88.conf_uncayley
  rw [e]
  refine ⟨c.diff.const_mul _, fun z hz w hw h => c.inj hz hw (mul_left_cancel₀ (by norm_num) h), fun z hz => ?_⟩
  have h1 : 0 < (S04.uncayley z).im := c.maps hz
  show 0 < (((2 : ℝ) : ℂ) * S04.uncayley z).im
  rw [Complex.im_ofReal_mul]; linarith

theorem ring_im {h : HField} {n : ℕ} (hn : closure (points (S10.cell dWin (loopLayer h) n)) ⊆ IGBlueprint.D) {z : ℂ}
    (hz : z ∈ ring h n) : 0 < z.im := by
  set P := points (S10.cell dWin (loopLayer h) n) with hP
  have hc : IsCompact (closure P) := ((Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset (subset_closure.trans hn)).isCompact_closure
  rw [show IGBlueprint.D = points dWin from Metric.isOpen_ball.interior_eq.symm] at hn
  have hK : IsCompact (toHalf '' closure P) := hc.image_of_continuousOn (toHalf_conf'.diff.continuousOn.mono hn)
  have h1 : z ∈ closure (toHalf '' P) := frontier_subset_closure hz
  obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono subset_closure) hK.isClosed h1
  exact toHalf_conf'.maps (hn hw)

/-- During a loop the path is in the open half-plane. -/
theorem tour_im (h1 : CritMap_exists) (h2 : Q13_loops) : ∀ᵐ h ∂zeroLaw, ∀ j a b, (crit h).excursion j = some (a, b) →
    ∀ t ∈ Icc a b, 0 < ((crit h).full t).im := by
  filter_upwards [(crit_spec h1).2.2, h2.2] with h H L j a b hj t ht
  obtain ⟨n, hn, hT⟩ := H.tours j a b hj
  exact ring_im (L.2.1 n hn.1).2.2 (hT.onto ▸ mem_image_of_mem _ ht)

/-- **A fixed point of the line is not visited.** -/
theorem ae_miss (h1 : CritMap_exists) (h2 : Q13_loops) (h3 : Q13_trunk) {p : ℂ} (hp : p.im = 0) (hp0 : p ≠ 0) :
    ∀ᵐ h ∂zeroLaw, ∀ t, (crit h).full t ≠ p := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, p = r := ⟨p.re, Complex.ext rfl (by simpa using hp)⟩
  have hr : r ≠ 0 := by exact_mod_cast hp0
  have h4 : ∀ᵐ γ ∂zeroLaw.map line, r ∉ γ.realTrace := by
    rw [h3.2.2.1, P431.trunk_law]
    exact N14_2.ordinary_polar ⟨by norm_num, le_rfl⟩ P431.trunk_legal hr
  filter_upwards [(crit_spec h1).2.2, tour_im h1 h2, ae_of_ae_map h3.1.aemeasurable h4] with h H L hm t ht
  have hn : ¬ InTour (crit h) t := by
    rintro ⟨j, a, b, hj, hab⟩
    have := L j a b hj t (Ioo_subset_Icc_self hab)
    rw [ht, Complex.ofReal_im] at this
    exact lt_irrefl _ this
  rw [(H.off t hn).1, H.trunk] at ht
  refine hm ⟨((((crit h).clock t : ℝ≥0) : ℝ) / (1 + (crit h).clock t)), ?_, ?_⟩
  · have := ((crit h).clock t).coe_nonneg
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  · unfold trunkAt at ht
    generalize (line h).run _ = s at ht
    induction s using OnePoint.rec with
    | infty => exact absurd ht.symm hp0
    | coe z => exact congrArg pt ht

/-- The hitting of a moving point is Borel. -/
theorem measurable_miss {Ω : Type} [MeasurableSpace Ω] {p : Ω → ℂ} (hp : Measurable p) :
    MeasurableSet {q : Ω × HField | ∀ t, (crit q.2).full t ≠ p q.1} := by
  have hf : ∀ t : ℝ≥0, Measurable fun q : Ω × HField => (crit q.2).full t := fun t =>
    (measurable_pi_apply t).comp (P112.measurable_full.comp (measurable_crit.comp measurable_snd))
  let D := TopologicalSpace.denseSeq ℝ≥0
  have e : {q : Ω × HField | ∀ t, (crit q.2).full t ≠ p q.1} =
      ⋂ n : ℕ, ⋃ k : ℕ, ⋂ m : ℕ, {q | 1 / ((k : ℝ) + 1) ≤ dist ((crit q.2).full (min (D m) n)) (p q.1)} := by
    ext q
    have hc : Continuous fun t => dist ((crit q.2).full t) (p q.1) := (steady_crit q.2).1.dist continuous_const
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h n
      obtain ⟨t, ht, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := n)).exists_isMinOn ⟨0, le_rfl, zero_le⟩ hc.continuousOn
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.2 (h t))
      exact ⟨k, fun m => hk.le.trans (hmin ⟨zero_le, min_le_right _ _⟩)⟩
    · intro h t ht
      obtain ⟨n, hn⟩ := exists_nat_ge t
      obtain ⟨k, hk⟩ := h n
      have h1 : ∀ s : ℝ≥0, 1 / ((k : ℝ) + 1) ≤ dist ((crit q.2).full (min s n)) (p q.1) := by
        have hcl : IsClosed {s : ℝ≥0 | 1 / ((k : ℝ) + 1) ≤ dist ((crit q.2).full (min s n)) (p q.1)} :=
          isClosed_le continuous_const (hc.comp (continuous_id.min continuous_const))
        intro s
        exact hcl.closure_subset_iff.2 (by rintro _ ⟨m, rfl⟩; exact hk m) (TopologicalSpace.denseRange_denseSeq ℝ≥0 s)
      have h2 := h1 t
      rw [min_eq_left hn, ht, dist_self] at h2
      exact absurd h2 (not_le.2 (by positivity))
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun m =>
    measurableSet_le measurable_const ((hf _).dist (hp.comp measurable_fst))

end CriticalFK.P466
