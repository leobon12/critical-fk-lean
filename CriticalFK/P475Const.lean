import CriticalFK.P475Nodes
import CriticalFK.P465Const
import CriticalFK.S44StatementsContacts

/-! P475, part 15: **the regular inputs.** Disk regular, exploration good, children regular, and the constants of the children are the
constants `cutConst` (return of the clock at the end of a loop: `S44.Q17_return`). This holds at all nodes. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (diskState DiskAut)
open S07 (freshMarked Node RecursiveInput LaunchState cutReadout)
open S44 (levelLaw critLaw signedSample cutConst inheritedConstant initialLaunch cutLaw cutMix SplitLaw)
open P231 (mv gm Twin regap)
open MoT.Anc6 (ofStrip)

/-! ## Mixtures of critical cuts -/

theorem cut_apply {l u : ℝ} (hl : 0 < l) {N : Set Cs} (mN : MeasurableSet N) :
    cutLaw (l * u, l * (1 - u)) N = ∫⁻ d, critLaw (Prod.mk (freshMarked d u) ⁻¹' N) ∂S05.K 2 l := by
  have := S44.critLaw_prob
  have mf : Measurable fun d : MarkedD => critLaw (Prod.mk d ⁻¹' N) := measurable_measure_prodMk_left mN
  have mm : Measurable fun d : S05.D => freshMarked d u := P229.measurable_fresh.comp (measurable_id.prodMk measurable_const)
  have e : S05.J 2 (l * u, l * (1 - u)) = (S05.K 2 l).map fun d => freshMarked d u := by
    have e1 : S05.total (l * u, l * (1 - u)) = l := by show l * u + l * (1 - u) = l; ring
    show S04.prescribedTargetLaw 2 (S05.total (l * u, l * (1 - u))) (l * u / S05.total (l * u, l * (1 - u))) = _
    rw [e1, mul_div_cancel_left₀ _ hl.ne']; rfl
  unfold S44.cutLaw
  rw [Measure.prod_apply mN, e, lintegral_map mf mm]

/-- The split with the length `l` and the fraction `u`. -/
def sp (q : ℝ × ℝ) : ℝ × ℝ := (q.1 * q.2, q.1 * (1 - q.2))

theorem measurable_sp : Measurable sp := by unfold sp; fun_prop

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

theorem mix_eq (hρ : ∀ᵐ l ∂ρ, 0 < l) : (mkd (ρ.bind (S05.K 2))).prod critLaw = ((ρ.prod un).map sp).bind cutLaw := by
  have := S44.critLaw_prob
  ext N mN
  have mf : Measurable fun d : MarkedD => critLaw (Prod.mk d ⁻¹' N) := measurable_measure_prodMk_left mN
  have mg : Measurable fun w : S05.D × ℝ => critLaw (Prod.mk (freshMarked w.1 w.2) ⁻¹' N) := mf.comp P229.measurable_fresh
  have mc : Measurable fun z => cutLaw z N := (Measure.measurable_coe mN).comp S44.measurable_cutLaw
  rw [Measure.prod_apply mN]
  unfold mkd
  have mc' : Measurable fun q : ℝ × ℝ => cutLaw (sp q) N := mc.comp measurable_sp
  rw [lintegral_map mf P229.measurable_fresh, lintegral_prod_symm _ mg.aemeasurable, Measure.bind_apply mN S44.measurable_cutLaw.aemeasurable,
    lintegral_map mc measurable_sp, lintegral_prod_symm _ mc'.aemeasurable]
  refine lintegral_congr fun u => ?_
  have mu : Measurable fun d : S05.D => critLaw (Prod.mk (freshMarked d u) ⁻¹' N) := mg.comp (measurable_id.prodMk measurable_const)
  show ∫⁻ d, critLaw (Prod.mk (freshMarked d u) ⁻¹' N) ∂(ρ.bind (S05.K 2)) = ∫⁻ l, cutLaw (l * u, l * (1 - u)) N ∂ρ
  rw [Measure.lintegral_bind meas_K.aemeasurable mu.aemeasurable]
  exact lintegral_congr_ae (hρ.mono fun l hl => (cut_apply hl mN).symm)

/-- Almost sure properties of the critical cut for random splits hold for random lengths with a uniform fraction. -/
theorem ae_mixed (hρ : ∀ᵐ l ∂ρ, 0 < l) {q : Cs → Prop} (h : ∀ σ, SplitLaw σ → ∀ᵐ p ∂cutMix σ, q p) :
    ∀ᵐ p ∂(mkd (ρ.bind (S05.K 2))).prod critLaw, q p := by
  rw [mix_eq hρ]
  set σ := (ρ.prod un).map sp with hσ
  have h1 : ∀ᵐ z ∂σ, z ∈ F04.positiveQuadrant := by
    refine (ae_map_iff measurable_sp.aemeasurable ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))).2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρ, Measure.quasiMeasurePreserving_snd.ae un_ae] with z a b
    exact ⟨mul_pos a b.1, mul_pos a (by linarith [b.2])⟩
  by_cases h0 : σ = 0
  · rw [h0, Measure.bind_zero_left]; exact ae_zero.symm ▸ Filter.eventually_bot
  have : NeZero σ := ⟨h0⟩
  have hc0 : σ univ ≠ 0 := by rwa [Ne, Measure.measure_univ_eq_zero]
  have hct : σ univ ≠ ⊤ := measure_ne_top _ _
  have h2 := h ((σ univ)⁻¹ • σ) ⟨inferInstance, Measure.ae_smul_measure h1 _⟩
  have e : σ.bind cutLaw = σ univ • cutMix ((σ univ)⁻¹ • σ) := by
    ext N mN
    unfold S44.cutMix
    rw [Measure.smul_apply, Measure.bind_apply mN S44.measurable_cutLaw.aemeasurable, Measure.bind_apply mN S44.measurable_cutLaw.aemeasurable,
      lintegral_smul_measure, smul_eq_mul, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
  rw [e]
  exact Measure.ae_smul_measure h2 _

/-! ## The return of the clock does not depend on the chart -/

/-- The quantum time of the end of a loop belongs to this raw time. -/
def Ret (d : MarkedD) (g : Geometry) : Prop := ∀ j ch, rawCut 2 d g j = some ch → ch.positive = true →
  completeAt 2 d g (quantumClock 2 d g ch.time).toNNReal = ch.time

variable {θ : DiskAut} {b u : ℝ} {d d' : S05.D} {J : Fld dWin}

/-- The twins behind `partner`. -/
theorem twin (h : OK d) (h' : OK d') (r : Rel θ d d') (hu : u ∈ Ioo (0 : ℝ) 1) (g1 : Gd b d J u) (g2 : Gd b d' (mv θ J) u)
    (hk : ∀ n ch, kid b d J u n = some ch → OK ch.disk) :
    ∃ c, Twin θ c (freshMarked d u) (freshMarked d' u) (regap (gm b (freshMarked d u) J)) (regap (gm b (freshMarked d' u) (mv θ J))) := by
  obtain ⟨c, k, sim⟩ := geom_similar h h' r hu g1 g2
  obtain ⟨f1, p1⟩ := gm_fine h hu g1
  obtain ⟨f2, p2⟩ := gm_fine h' hu g2
  have go : ∀ {D : MarkedD} {g : Geometry}, P231.Proper g → (∀ n ch, (rawCut 2 D g n).map (pinchChild 2 D g) = some ch → OK ch.disk) →
      P231.AllIntr D (regap g) := by
    intro D g p hO n x hx
    rw [P231.cut_regap p] at hx
    have := (hO n (pinchChild 2 D g x) (by rw [hx]; rfl)).fld
    refine intr_state this ?_
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
    rfl
  exact ⟨c, k, sim.scaled, fine_regap f1, fine_regap f2, go p1 hk, go p2 fun n ch hc => ((partner h h' r hu g1 g2 hk).1 n ch hc).1⟩

theorem Ret.move {c : ℝ≥0} {D D' : MarkedD} {g g' : Geometry} (t : Twin θ c D D' g g') (h : Ret D g) : Ret D' g' := by
  intro j ch' hc hp
  obtain ⟨n, ch, hc', -, M⟩ := t.back hc
  have h1 := h n ch hc' (by rw [M.positive]; exact hp)
  rw [M.time, t.clock, t.complete] at h1
  exact mul_left_cancel₀ t.scl.pos.ne' h1

theorem ret_regap {D : MarkedD} {g : Geometry} (p : P231.Proper g) : Ret D (regap g) ↔ Ret D g := by
  unfold Ret; rw [P231.cut_regap p, P231.complete_regap p, P231.clock_regap p]

/-! ## Regular inputs -/

/-- The regular inputs. -/
structure Reg (b : ℝ) (d : S05.D) (u : ℝ) (J : Fld dWin) : Prop where
  ok : OK d
  frac : u ∈ Ioo (0 : ℝ) 1
  good : Gd b d J u
  kids : ∀ n ch, kid b d J u n = some ch → OK ch.disk
  const : ∀ n ch, kid b d J u n = some ch → inheritedConstant (initialLaunch (freshMarked d u) b J) ch = cutConst b ch

/-- **Almost all inputs near the critical disks are regular.** -/
theorem always_reg (h1 : S43.U6_1a) (ht : S44.Q13_trunk) (he : S44.CritMap_exists) (hu : S44.TourUnique) (hq : S44.Q13_transport)
    (hl : S44.Q13_loops) (h5 : S44.P5_3) (hr : S44.Q17_return) : Always Reg := by
  intro ρ _ hρ μ _ hn b
  have := level_prob b
  obtain ⟨R, mR, R1, R2⟩ := exists_goodQuad h1 ht he hu hq
  have mf : Measurable fun w : S05.D × (ℝ × Fld dWin) => freshMarked w.1 w.2.1 := P229.measurable_fresh.comp (measurable_fst.prodMk measurable_snd.fst)
  have m0 : Measurable fun w : S05.D × (ℝ × Fld dWin) => ((freshMarked w.1 w.2.1, w.2.2) : MarkedD × Fld dWin) := mf.prodMk measurable_snd.snd
  have mq : Measurable fun w : S05.D × (ℝ × Fld dWin) => (b, w.1.2, (freshMarked w.1 w.2.1).2, w.2.2) :=
    measurable_const.prodMk (measurable_fst.snd.prodMk (mf.snd.prodMk measurable_snd.snd))
  let N : Set (S05.D × (ℝ × Fld dWin)) := {w | w.2.1 ∈ Ioo (0 : ℝ) 1} ∩ {w | (b, w.1.2, (freshMarked w.1 w.2.1).2, w.2.2) ∈ R}
  have mN : MeasurableSet N := (measurable_snd.fst measurableSet_Ioo).inter (mq mR)
  have hN : ∀ d, OK d → ∀ᵐ v ∂un.prod (levelLaw b), (d, v) ∈ N := fun d hd => by
    have m1 : MeasurableSet {v : ℝ × Fld dWin | (d, v) ∈ N} := measurable_prodMk_left mN
    refine (Measure.ae_prod_iff_ae_ae m1).2 (un_ae.mono fun u hu => ?_)
    exact (R1 b _ _ (ok_marks hd hu)).mono fun J hJ => ⟨hu, hJ⟩
  have gd : ∀ d u J, OK d → (d, u, J) ∈ N → u ∈ Ioo (0 : ℝ) 1 ∧ Gd b d J u := fun d u J hd h =>
    ⟨h.1, R2 _ _ _ _ (ok_marks hd h.1) h.2⟩
  let P : S05.D → ℝ → Fld dWin → Prop := fun d u J => (∀ n ch, kid b d J u n = some ch → OK ch.disk) ∧
    Ret (freshMarked d u) (gm b (freshMarked d u) J)
  have hi : ∀ d d' θ u J, OK d → OK d' → Rel θ d d' → (d, u, J) ∈ N → (d', u, mv θ J) ∈ N → P d u J → P d' u (mv θ J) := by
    intro d d' θ u J h h' r n1 n2 hP
    obtain ⟨hu, g1⟩ := gd _ _ _ h n1
    obtain ⟨-, g2⟩ := gd _ _ _ h' n2
    obtain ⟨c, t⟩ := twin h h' r hu g1 g2 hP.1
    refine ⟨fun n ch hc => ((partner h h' r hu g1 g2 hP.1).1 n ch hc).1, ?_⟩
    exact (ret_regap (gm_fine h' hu g2).2).1 (((ret_regap (gm_fine h hu g1).2).2 hP.2).move t)
  have hP : ∀ᵐ w ∂(ρ.bind (S05.K 2)).prod (un.prod (levelLaw b)), P w.1 w.2.1 w.2.2 := by
    obtain ⟨ρ', f1, f2, f3⟩ := kids_null h1 ht he hu hq h5 hρ
    have h0 : Tst fun _ => 0 := ⟨measurable_const, fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ => zero_le_one, fun _ _ _ _ _ => rfl⟩
    have a1 := ae_pull m0 (fresh_map _ b) (f3 _ (near_mix hρ) b _ h0 (ae_of_all _ fun _ => rfl))
    have a2 : ∀ᵐ p ∂(mkd (ρ.bind (S05.K 2))).prod critLaw, Ret p.1 p.2 := ae_mixed hρ hr
    have a3 := ae_pull m0 (fresh_map _ b) (ae_pull (sample_meas hq b) (sample_law hq b _ (mkd_marks (ae_OK_bind hρ))) a2)
    filter_upwards [a1, a3] with w c1 c2
    exact ⟨fun n ch hc => (c1 n ch hc).1, c2⟩
  have key := near_joint hρ hn b mN hN hi hP
  -- the constants
  have hTV : P201.TV := ⟨h1.1, h1.2.1⟩
  have hm := mkd_marks (hn.ok hρ)
  have c0 := P465.ae_random (c := b) hTV hq he ht hl (ν := mkd μ) (q := fun d => (d.1.2, d.2)) (measurable_fst.snd.prodMk measurable_snd) hm
  filter_upwards [key, ae_pull m0 (fresh_map μ b) c0] with w a1 a2
  obtain ⟨hO, hw, k1, k2⟩ := a1
  obtain ⟨hu, g1⟩ := gd _ _ _ hO hw
  refine ⟨hO, hu, g1, k1, fun n ch hc => ?_⟩
  refine S44.inherited_of_raw (freshMarked w.1 w.2.1) b w.2.2 (fun j x hx _ => ?_) k2 n ch hc
  obtain ⟨x', e, e1, e2, e3, e4⟩ := raw_marks _ hx
  have h7 := P465.cut_revealed (c := b) a2.2 a2.1 e
  rw [P465.revealed_eq a2.1 w.2.2, ← e1, ← e2]
  refine h7.trans ?_
  unfold S44.cutConst
  rw [e3, e4]

end CriticalFK.P475
