import CriticalFK.P107Past
import CriticalFK.P106Unique
import CriticalFK.P112Pinch
import CriticalFK.P88Fields

/-! P107: for one branch, the cuts made before a time `r` lie before a level of the strip which does
not depend on the field. So the quantum clock up to `r` is a function of the field before this level. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal
namespace CriticalFK.P107
open CriticalFK.S05

variable {g : Geometry}

/-- What is used of a branch. -/
def Fair (g : Geometry) : Prop := P103.Tame g ∧ g.full 0 = 0

theorem marks (h : S04.StripField) : P112.Marks (fieldParent h) :=
  ⟨show ‖(-1 : ℂ)‖ = 1 by simp, show ‖(1 : ℂ)‖ = 1 by simp, show (-1 : ℂ) ≠ 1 by norm_num⟩

theorem compact_exp (u : ℂ) : S04.compactify u = S04.cayley (Complex.exp u) := rfl

theorem conf_compactify : Conf S04.compactify quantumStrip dWin := P88.conf_cayley.comp S06P9.conf_exp
theorem conf_expand : Conf (Complex.log ∘ S04.uncayley) dWin quantumStrip := S06P9.conf_log.comp P88.conf_uncayley

theorem expand_compactify {u : ℂ} (hu : u ∈ points quantumStrip) :
    (Complex.log ∘ S04.uncayley) (S04.compactify u) = u := by
  have h := P106.exp_mem hu
  show Complex.log (S04.uncayley (S04.cayley (Complex.exp u))) = u
  rw [P88.uncayley_cayley (le_of_lt h), P106.log_exp hu]

theorem compactify_expand {z : ℂ} (hz : z ∈ points dWin) :
    S04.compactify ((Complex.log ∘ S04.uncayley) z) = z := by
  have h1 : S04.uncayley z ∈ QuantumZipper.H := P88.conf_uncayley.maps hz
  show S04.cayley (Complex.exp (Complex.log (S04.uncayley z))) = z
  rw [P106.exp_log h1, P88.cayley_uncayley (P88.ne_one_of (P88.mem_disk.1 hz))]

/-- The far part of the strip in the disk. -/
def far (N : ℝ) : Set ℂ := S04.compactify '' {u | u ∈ points quantumStrip ∧ N < u.re}

theorem far_conn (N : ℝ) : IsPreconnected (far N) := by
  refine IsPreconnected.image ?_ _ (conf_compactify.diff.continuousOn.mono fun u hu => hu.1)
  have e : {u : ℂ | u ∈ points quantumStrip ∧ N < u.re} =
      {u : ℂ | 0 < u.im} ∩ {u : ℂ | u.im < Real.pi} ∩ {u : ℂ | N < u.re} := by
    ext u; exact and_congr_left fun _ => P106.mem_strip
  rw [e]
  exact (((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt Real.pi)).inter
    (convex_halfSpace_re_gt N)).isPreconnected

theorem far_off (hg : P103.Tame g) (r : ℝ≥0) : ∃ N : ℝ, ∀ h : S04.StripField, ∀ s ≤ r,
    far N ⊆ complementAt (fieldParent h) g s := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hg.1 : IsCompact (g.full '' Icc 0 r)).isBounded.exists_norm_le
  refine ⟨Real.log (max M 1), fun h s hs => ?_⟩
  rintro _ ⟨u, ⟨hu, hN⟩, rfl⟩
  refine ⟨mem_ball_zero_iff.2 (P88.mem_disk.1 (conf_compactify.maps hu)), ?_⟩
  rintro ⟨t, ht, he⟩
  rw [P106.trace_half h hg t] at he
  have h1 := congrArg S04.uncayley he
  rw [P88.uncayley_cayley (hg.2 t), compact_exp, P88.uncayley_cayley (le_of_lt (P106.exp_mem hu))] at h1
  have h2 := hM _ ⟨t, ⟨ht.1, ht.2.trans hs⟩, rfl⟩
  rw [h1, Complex.norm_exp] at h2
  have h3 := (Real.log_lt_iff_lt_exp (lt_max_of_lt_right one_pos)).1 hN
  exact absurd (h2.trans (le_max_left M 1)) (not_le.2 h3)

/-- The far part lies in the target component. -/
theorem far_target (hg : P103.Tame g) (h : S04.StripField) {s : ℝ≥0} {N : ℝ}
    (hN : far N ⊆ complementAt (fieldParent h) g s) : far N ⊆ targetComponent (fieldParent h) g s := by
  obtain ⟨hT, ε, hε, hb⟩ := P112.target_spec (marks h) hg s
  have t : Tendsto (fun x : ℝ => S04.compactify (x + Real.pi / 2 * Complex.I)) atTop (𝓝[<] (1 : ℝ) |>.map ((↑) : ℝ → ℂ)) := by
    have e : ∀ x : ℝ, S04.compactify (x + Real.pi / 2 * Complex.I) = ((1 - 2 / (Real.exp x + 1) : ℝ) : ℂ) := fun x => by
      have h1 : (Real.exp x : ℂ) + 1 ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.2 (by positivity)
      rw [compact_exp, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
      unfold S04.cayley
      have h2 : (Complex.exp x * Complex.I + Complex.I) ≠ 0 := by
        rw [← add_one_mul, ← Complex.ofReal_exp]; exact mul_ne_zero h1 Complex.I_ne_zero
      push_cast
      rw [div_eq_iff h2]
      rw [Complex.ofReal_exp] at h1
      field_simp
      ring
    refine Tendsto.congr (fun x => (e x).symm) (tendsto_map.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · have : Tendsto (fun x : ℝ => 2 / (Real.exp x + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ Real.tendsto_exp_atTop)
      simpa using this.const_sub 1
    · exact Eventually.of_forall fun x => by
        have : 0 < 2 / (Real.exp x + 1) := by positivity
        show 1 - 2 / (Real.exp x + 1) < 1
        linarith
  have hc : ∀ᶠ z in (𝓝[<] (1 : ℝ)).map ((↑) : ℝ → ℂ), z ∈ targetComponent (fieldParent h) g s := by
    refine eventually_map.2 ?_
    filter_upwards [Ioo_mem_nhdsLT (show max 0 (1 - ε) < 1 from max_lt one_pos (by linarith))] with r hr
    have := hb r hr
    rwa [show (fieldParent h).2 = 1 from rfl, mul_one] at this
  obtain ⟨x, hx1, hx2⟩ := ((t.eventually hc).and (eventually_gt_atTop N)).exists
  have hx3 : S04.compactify (x + Real.pi / 2 * Complex.I) ∈ far N :=
    ⟨_, ⟨P106.mem_strip.2 ⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩, by simpa using hx2⟩, rfl⟩
  exact P112.comp_max hT (far_conn N) hN hx3 hx1

/-- The data of a cut. -/
theorem cut_data {γ : ℝ} {d : MarkedD} {n : ℕ} {c : PinchDisk S05.D} (h : rawCut γ d g n = some c) :
    (rationalPoint n ∈ IGBlueprint.D ∧ birthTime d g (rationalPoint n) < ⊤ ∧
      rationalPoint n ∈ bornRegion d g (rationalPoint n) ∧
      bornRegion d g (rationalPoint n) ≠ targetComponent d g (birthTime d g (rationalPoint n)).toNNReal) ∧
    c.time = (birthTime d g (rationalPoint n)).toNNReal := by
  unfold rawCut at h
  dsimp only at h
  split_ifs at h with h2
  all_goals
    refine ⟨⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.2⟩, ?_⟩
    rw [← Option.some.inj h]

/-- **Cuts made before `r` lie before a level which depends on the branch only.** -/
def Before (g : Geometry) (r : ℝ≥0) (N : ℝ) : Prop :=
  ∀ (γ : ℝ) (h : S04.StripField) (n : ℕ) (c : PinchDisk S05.D), rawCut γ (fieldParent h) g n = some c → c.time ≤ r →
    ∀ u ∈ points quantumStrip, S04.compactify u ∈ bornRegion (fieldParent h) g (rationalPoint n) → u.re < N

theorem Before.mono {r : ℝ≥0} {N M : ℝ} (h : Before g r N) (hNM : N ≤ M) : Before g r M :=
  fun γ k n c h1 h2 u hu h3 => (h γ k n c h1 h2 u hu h3).trans_le hNM

theorem exists_before (hg : P103.Tame g) (r : ℝ≥0) : ∃ N, Before g r N := by
  obtain ⟨N, hN⟩ := far_off hg r
  refine ⟨N + 1, fun γ h n c hc ht u hu hU => ?_⟩
  by_contra k
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := cut_data hc
  rw [h5] at ht
  have hF := far_target hg h (hN h _ ht)
  have hu' : S04.compactify u ∈ far N := ⟨u, ⟨hu, by linarith [not_lt.1 k]⟩, rfl⟩
  exact h4 (P112.comp_eq ⟨_, connectedComponentIn_subset _ _ h3, rfl⟩ (P112.target_spec (marks h) hg _).1 hU (hF hu'))

/-- A cut is a function of the field before the level. -/
theorem cut_congr (hg : Fair g) {γ : ℝ} {r : ℝ≥0} {N : ℝ} (hN : Before g r N) {h h' : S04.StripField}
    (e : restrictField (low N) h' = restrictField (low N) h) {n : ℕ} {c : PinchDisk S05.D}
    (hc : rawCut γ (fieldParent h) g n = some c) (ht : c.time ≤ r) : rawCut γ (fieldParent h') g n = some c := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := cut_data hc
  have hb := hN γ h n c hc ht
  set σ := (birthTime (fieldParent h) g (rationalPoint n)).toNNReal
  set U := bornRegion (fieldParent h) g (rationalPoint n) with hU
  have cut := P112.birth_cut (marks h) hg.1 hg.2 h1 h3 h4
  have hF : P112.Cht U (componentChart U) := by
    refine P112.comp_chart (P103.pathTo (fieldParent h) hg.1 σ) ?_ (by rw [P103.range_pathTo]; exact cut.hU)
    show ‖parentTrace (fieldParent h) g (0 * σ)‖ = 1
    rw [zero_mul]; exact P112.trace_zero (marks h) hg.1 hg.2
  have hUD : U ⊆ IGBlueprint.D := fun z hz => (connectedComponentIn_subset _ _ hz).1
  have cF : Conf (componentChart U) dWin dWin := by
    have e : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; rw [P88.mem_disk, mem_ball_zero_iff]
    refine ⟨e ▸ hF.diff, e ▸ hF.bij.injOn, fun z hz => ?_⟩
    rw [e] at hz ⊢; exact hUD (hF.bij.mapsTo hz)
  set Θ : ℂ → ℂ := (Complex.log ∘ S04.uncayley) ∘ (componentChart U ∘ S04.compactify) with hΘ
  have c0 := cF.comp conf_compactify
  have cΘ : Conf Θ quantumStrip (low N) := by
    have := conf_expand.comp c0
    refine ⟨this.diff, this.inj, fun z hz => mem_low.2 ⟨this.maps hz, ?_⟩⟩
    refine hb _ (this.maps hz) ?_
    show S04.compactify ((Complex.log ∘ S04.uncayley) _) ∈ U
    rw [compactify_expand (c0.maps hz)]
    refine hF.bij.mapsTo ?_
    have := conf_compactify.maps hz
    rwa [P88.mem_disk, ← mem_ball_zero_iff] at this
  have hp : ∀ k : S04.StripField, pulledDisk γ (k, 0, 0) (componentChart U) =
      S04.diskState γ (chg γ quantumStrip Θ (restrictField (low N) k)) := fun k => by
    unfold pulledDisk unitField
    show S04.diskState γ (chg γ quantumStrip _ (chg γ dWin (Complex.log ∘ S04.uncayley) k)) = _
    rw [chg_comp γ conf_expand c0, S03S2.chg_rest γ cΘ (low_le N)]
  have hpp : pulledDisk γ (fieldParent h').1.1 (componentChart U) = pulledDisk γ (fieldParent h).1.1 (componentChart U) := by
    show pulledDisk γ (h', 0, 0) _ = pulledDisk γ (h, 0, 0) _
    rw [hp, hp, e]
  have key : rawCut γ (fieldParent h') g n = rawCut γ (fieldParent h) g n := by
    classical
    unfold rawCut
    change (if _ then some _ else none) = (if _ then some _ else none)
    have hU' : bornRegion (fieldParent h') g (rationalPoint n) = U := rfl
    simp only [hU', ← hU, hpp]
    rfl
  rw [key, hc]

/-- **The clock up to `r` is a function of the field before the level.** -/
theorem clock_congr (hg : Fair g) {γ : ℝ} {r : ℝ≥0} {N : ℝ} (hN : Before g r N) {h h' : S04.StripField}
    (e : restrictField (low N) h' = restrictField (low N) h) {s : ℝ≥0} (hs : s ≤ r) :
    quantumClock γ (fieldParent h') g s = quantumClock γ (fieldParent h) g s := by
  unfold quantumClock recoveredClock
  congr 1
  funext n
  congr 1
  unfold positiveCount
  congr 2
  ext k
  constructor
  · rintro ⟨c, h1, h2, h3⟩
    exact ⟨c, cut_congr hg hN e.symm h1 (h3.1.2.trans hs), h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩
    exact ⟨c, cut_congr hg hN e h1 (h3.1.2.trans hs), h2, h3⟩

theorem complete_congr (hg : Fair g) {γ : ℝ} {r : ℝ≥0} {N : ℝ} (hN : Before g r N) {h h' : S04.StripField}
    (e : restrictField (low N) h' = restrictField (low N) h) {t : ℝ≥0} (ht : (t : ℝ) < quantumClock γ (fieldParent h) g r) :
    completeAt γ (fieldParent h') g t = completeAt γ (fieldParent h) g t := by
  have key : ∀ {k k' : S04.StripField}, restrictField (low N) k' = restrictField (low N) k →
      (t : ℝ) < quantumClock γ (fieldParent k) g r →
      completeAt γ (fieldParent k') g t ≤ completeAt γ (fieldParent k) g t := by
    intro k k' e' ht'
    unfold completeAt
    refine le_csInf ⟨r, ht'⟩ fun s hs => ?_
    rcases le_total s r with h1 | h1
    · refine csInf_le (OrderBot.bddBelow _) ?_
      show (t : ℝ) < quantumClock γ (fieldParent k') g s
      rw [clock_congr hg hN e' h1]; exact hs
    · refine (csInf_le (OrderBot.bddBelow _) ?_).trans h1
      show (t : ℝ) < quantumClock γ (fieldParent k') g r
      rw [clock_congr hg hN e' le_rfl]; exact ht'
  exact le_antisymm (key e ht) (key e.symm (by rw [clock_congr hg hN e le_rfl]; exact ht))

open Classical in
theorem pick_congr {P Q : (ℂ → ℂ) → Prop} (h : P = Q) :
    (if hx : ∃ F, P F then hx.choose else id) = if hx : ∃ F, Q F then hx.choose else id := by
  subst h; rfl

/-- The tail chart is a function of the branch and the time. -/
theorem chart_congr {γ : ℝ} {h h' : S04.StripField} {t : ℝ≥0}
    (e : completeAt γ (fieldParent h') g t = completeAt γ (fieldParent h) g t) :
    tailChart γ h' g t = tailChart γ h g t := by
  have k : ∀ s, (fun F => TailChart (targetComponent (fieldParent h') g s) F ∧ TipEnd (fieldParent h') g s F) =
      fun F => TailChart (targetComponent (fieldParent h) g s) F ∧ TipEnd (fieldParent h) g s F := fun s => rfl
  unfold tailChart
  dsimp only
  refine pick_congr ?_
  rw [e]
  exact k _

theorem conf_tail (γ : ℝ) (h : S04.StripField) (g : Geometry) (t : ℝ≥0) :
    Conf (tailChart γ h g t) quantumStrip quantumStrip := by
  unfold tailChart
  dsimp only
  split_ifs with hx
  · obtain ⟨h1, h2, -⟩ := hx.choose_spec.1
    exact ⟨h1, h2.injOn, fun z hz => (h2.mapsTo hz).2⟩
  · exact ⟨differentiableOn_id, injOn_id _, fun z hz => hz⟩

/-- **The remaining field on a slab** which the chart sends before the level. -/
theorem remaining_congr (hg : Fair g) {γ : ℝ} {r : ℝ≥0} {N a b : ℝ} (hN : Before g r N) {h h' : S04.StripField}
    (e : restrictField (low N) h' = restrictField (low N) h) {t : ℝ≥0} (ht : (t : ℝ) < quantumClock γ (fieldParent h) g r)
    (hF : ∀ z ∈ points (slab a b), (tailChart γ h g t z).re < N) :
    restrictField (slab a b) (remainingStrip γ h' g t) = restrictField (slab a b) (remainingStrip γ h g t) := by
  have c := conf_tail γ h g t
  have c1 : Conf (tailChart γ h g t) (slab a b) (low N) :=
    ⟨c.diff.mono (slab_le a b), c.inj.mono (slab_le a b), fun z hz => ⟨c.maps hz.1, hF z hz⟩⟩
  have k : ∀ f : S04.StripField, restrictField (slab a b) (chg γ quantumStrip (tailChart γ h g t) f) =
      chg γ (slab a b) (tailChart γ h g t) (restrictField (low N) f) := fun f => by
    rw [S03S2.rest_chg γ c (slab_le a b), S03S2.chg_rest γ c1 (low_le N)]
  unfold remainingStrip
  rw [chart_congr (complete_congr hg hN e ht), k, k, e]

end CriticalFK.P107
#print axioms CriticalFK.P107.remaining_congr
