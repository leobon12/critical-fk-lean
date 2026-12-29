import CriticalFK.P170PairImage
import CriticalFK.P170Reparam
import CriticalFK.P170LoopPairs
import CriticalFK.P170Geom
import CriticalFK.P170Loops

/-! P170: conformal invariance of the Brownian loop measure. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal Classical
namespace CriticalFK.P170
open CriticalFK.ST3

variable {ρ : ℂ → ℝ} {c C : ℝ}

/-- The weight of a real function, as an extended number. -/
def wtE (ρ : ℂ → ℝ) (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (ρ z)

theorem ar_ck (h : Weight ρ c C) (t : ℝ≥0) (ω : PathC) : ar (wtE ρ) (t, ω) = ENNReal.ofReal (ck ρ ω t) := by
  have hc := path_cont h.cont ω
  rw [ck, intervalIntegral.integral_of_le t.coe_nonneg, ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ fun r => h.pos.le.trans (h.mem _).1), ar, ← setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume))]
  rfl

theorem one_weight : Weight (fun _ => 1) 1 1 := ⟨continuous_const, one_pos, fun _ => ⟨le_rfl, le_rfl⟩⟩

theorem ck_one (t : ℝ≥0) (ω : PathC) : ck (fun _ => 1) ω t = t := by simp [ck]

/-- The functional of the two-point formula. -/
def tpf (ρ : ℂ → ℝ) (F : Loop → ℝ≥0∞) (p : ℝ≥0 × PathC) : ℝ≥0∞ := F (lp p) / ar (wtE ρ) p ^ 2

theorem mem_trace_lp {t : ℝ≥0} (ht : 0 < t) {ω : PathC} (hcl : ω t = ω 0) {s : ℝ≥0} (hs : s ≤ t) :
    OnePoint.some (ω s) ∈ (lp (t, ω)).trace := by
  rw [lp, trace_loopOf]
  refine ⟨(((s : ℝ) / t : ℝ) : LoopCircle), ?_⟩
  have ht' : (0 : ℝ) < t := ht
  have h1 : (s : ℝ) / t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one ht').2 (NNReal.coe_le_coe.2 hs)⟩
  rw [cyc_eval hcl h1]
  congr 2
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, Real.coe_toNNReal _ h1.1, div_mul_cancel₀ _ ht'.ne']

/-- The two-piece functional as an integral over the pair. -/
theorem BB_eq {V : Set ℂ} (hV : IsOpen V) {R : Piece × Piece → ℝ≥0∞} (hR : Measurable R) {T : ℝ≥0 × PathC → ℝ≥0∞} {b d : ℝ≥0}
    {z u : ℂ} (h1 : ∀ w w', Stay V (b, br z u b w) → Stay V (d, br u z d w') →
      T (b + d, ps b (br z u b w) (br u z d w')) = R ((b, br z u b w), (d, br u z d w')))
    (h2 : ∀ w w', ¬ (Stay V (b, br z u b w) ∧ Stay V (d, br u z d w')) →
      T (b + d, ps b (br z u b w) (br u z d w')) = 0) :
    pairIntT T b d z u = BB V V R b d z u u z := by
  have e (w : PathC) : {p | Stay V p}.indicator (fun p => brV V (fun q => R (p, q)) d u z) (b, br z u b w) =
      gd d (z - u) * ∫⁻ w', T (b + d, ps b (br z u b w) (br u z d w')) ∂wienerC := by
    by_cases hs : Stay V (b, br z u b w)
    · rw [indicator_of_mem (show (b, br z u b w) ∈ {p | Stay V p} from hs), brV]
      congr 1
      refine lintegral_congr fun w' => ?_
      by_cases hs' : Stay V (d, br u z d w')
      · rw [indicator_of_mem (show (d, br u z d w') ∈ {p | Stay V p} from hs'), h1 w w' hs hs']
      · rw [indicator_of_notMem (show (d, br u z d w') ∉ {p | Stay V p} from hs'), h2 w w' fun h => hs' h.2]
    · rw [indicator_of_notMem (show (b, br z u b w) ∉ {p | Stay V p} from hs)]
      simp only [h2 w _ fun h => hs h.1, lintegral_zero, mul_zero]
  have m1 : Measurable fun p : Piece => brV V (fun q => R (p, q)) d u z :=
    measurable_brV hV hR measurable_const measurable_const measurable_const
  have m2 : Measurable fun w => {p | Stay V p}.indicator (fun p => brV V (fun q => R (p, q)) d u z) (b, br z u b w) :=
    (m1.indicator (measurable_stay hV)).comp (measurable_const.prodMk
      (measurable_br measurable_const measurable_const measurable_const measurable_id))
  rw [BB, brV, pairIntT, pairE, mul_assoc]
  congr 1
  simp only [e]
  rw [lintegral_const_mul' _ _ (by unfold gd; exact ENNReal.ofReal_ne_top)]

variable {φ Φ ψ : ℂ → ℂ} {V D : Set ℂ}

theorem measurable_loop_map (g : Sphere ≃ₜ Sphere) : Measurable fun a : Loop => a.map g := by
  have h : Continuous fun a : Loop => a.map g :=
    (P12.Curve.map_uniformContinuous (X := LoopCircle) g).continuous
  exact h.measurable

/-- **Conformal invariance of the Brownian loop measure**, for a chart on a bounded open set. -/
theorem Chart.loops (h : Chart φ Φ ψ ρ c C V D) (g : Sphere ≃ₜ Sphere)
    (hg : ∀ z ∈ V, g (OnePoint.some z) = OnePoint.some (φ z)) {f : Loop → ℝ≥0∞} (hf : Measurable f) :
    brownianLoopIntegral (OnePoint.some '' V) (fun a => f (a.map g)) =
      brownianLoopIntegral (OnePoint.some '' (φ '' V)) f := by
  have hgV : g '' (OnePoint.some '' V) = OnePoint.some '' (φ '' V) := by
    rw [image_image, image_image]; exact image_congr hg
  let F : Loop → ℝ≥0∞ := fun a => if a.trace ⊆ OnePoint.some '' (φ '' V) then f a else 0
  have hO : IsOpen (OnePoint.some '' (φ '' V) : Set Sphere) := OnePoint.isOpenMap_coe _ h.opU
  have hmO : MeasurableSet {a : Loop | a.trace ⊆ OnePoint.some '' (φ '' V)} := by
    have e : {a : Loop | a.trace ⊆ OnePoint.some '' (φ '' V)} = {a : Loop | Disjoint a.trace (OnePoint.some '' (φ '' V))ᶜ} := by
      ext a; exact disjoint_compl_right_iff_subset.symm
    rw [e]; exact (isOpen_miss hO.isClosed_compl.isCompact).measurableSet
  have hF : Measurable F := Measurable.ite hmO hf measurable_const
  have hF' : Measurable fun a : Loop => F (a.map g) := hF.comp (measurable_loop_map g)
  have hsub (a : Loop) : (a.map g).trace ⊆ OnePoint.some '' (φ '' V) ↔ a.trace ⊆ OnePoint.some '' V := by
    rw [trace_map, ← hgV, image_subset_image_iff g.injective]
  have p1 := loopIntegral_pairs (OnePoint.some '' V) (f := fun a => f (a.map g)) hF' (fun a =>
    ⟨fun ha => ite_eq_left ((hsub a).2 ha), fun ha => ite_eq_right fun h1 => ha ((hsub a).1 h1)⟩)
    h.wt.cont h.wt.pos h.wt.mem
  have p2 := loopIntegral_pairs (OnePoint.some '' (φ '' V)) (f := f) hF (fun a =>
    ⟨fun ha => ite_eq_left ha, fun ha => ite_eq_right ha⟩)
    (one_weight.cont) one_pos one_weight.mem
  rw [p1, p2]
  congr 1
  -- the functional of a pair of pieces
  let Q : Piece × Piece → ℝ≥0∞ := fun q => tpf (fun _ => 1) F (q.1.1 + q.2.1, ps q.1.1 q.1.2 q.2.2)
  have mT (ρ : ℂ → ℝ) (hρ : Continuous ρ) {F : Loop → ℝ≥0∞} (hF : Measurable F) : Measurable (tpf ρ F) :=
    (hF.comp measurable_lp).div ((measurable_ar (ENNReal.measurable_ofReal.comp hρ.measurable)).pow_const 2)
  have a1 : Measurable fun q : Piece × Piece => q.1.1 := measurable_fst.comp measurable_fst
  have a2 : Measurable fun q : Piece × Piece => q.2.1 := measurable_fst.comp measurable_snd
  have a3 : Measurable fun q : Piece × Piece => q.1.2 := measurable_snd.comp measurable_fst
  have a4 : Measurable fun q : Piece × Piece => q.2.2 := measurable_snd.comp measurable_snd
  have hQ : Measurable Q := (mT _ continuous_const hF).comp ((a1.add a2).prodMk (measurable_ps a1 a3 a4))
  have hI := h.mIm
  have hQ2 : Measurable fun q : Piece × Piece => Q (Im Φ ρ q.1, Im Φ ρ q.2) :=
    hQ.comp ((hI.comp measurable_fst).prodMk (hI.comp measurable_snd))
  -- closed pasted paths
  have hcl {b d : ℝ≥0} (hb : 0 < b) (hd : 0 < d) (z u : ℂ) (w w' : PathC) :
      ps b (br z u b w) (br u z d w') (b + d) = ps b (br z u b w) (br u z d w') 0 := by
    rw [ps_right (by rw [br_end _ _ hb le_rfl, br_zero]), ps_left zero_le, br_zero, br_end _ _ hd le_rfl]
  have hstay {W : Set ℂ} {b d : ℝ≥0} (hb : 0 < b) (z u : ℂ) (w w' : PathC)
      (h1 : Stay W (b, br z u b w)) (h2 : Stay W (d, br u z d w')) (s : ℝ≥0) (hs : s ≤ b + d) :
      ps b (br z u b w) (br u z d w') s ∈ W := by
    rcases le_total s b with hsb | hsb
    · rw [ps_left hsb]; exact h1 s hsb
    · obtain ⟨r, rfl⟩ := exists_add_of_le hsb
      rw [ps_right (by rw [br_end _ _ hb le_rfl, br_zero])]
      exact h2 r (le_of_add_le_add_left hs)
  have hstay' {W : Set ℂ} {b d : ℝ≥0} (hb : 0 < b) (z u : ℂ) (w w' : PathC)
      (h1 : ∀ s ≤ b + d, ps b (br z u b w) (br u z d w') s ∈ W) :
      Stay W (b, br z u b w) ∧ Stay W (d, br u z d w') := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have := h1 s (hs.trans le_self_add)
      rwa [ps_left hs] at this
    · have := h1 (b + s) (add_le_add_right hs b)
      rwa [ps_right (by rw [br_end _ _ hb le_rfl, br_zero])] at this
  have hzero {b d : ℝ≥0} (hb : 0 < b) (hd : 0 < d) (z u : ℂ) (w w' : PathC) (W : Set ℂ)
      (hn : ¬ (Stay W (b, br z u b w) ∧ Stay W (d, br u z d w'))) :
      ¬ (lp (b + d, ps b (br z u b w) (br u z d w'))).trace ⊆ OnePoint.some '' W := fun hs => by
    refine hn (hstay' hb z u w w' fun s hsb => ?_)
    obtain ⟨y, hy, hye⟩ := hs (mem_trace_lp (add_pos hb hd) (hcl hb hd z u w w') hsb)
    rwa [← OnePoint.coe_injective hye]
  have e1 (b d : ℝ≥0) (hb : 0 < b) (hd : 0 < d) (z u : ℂ) :
      pairIntT (tpf (fun _ => 1) F) b d z u = BB (φ '' V) (φ '' V) Q b d z u u z := by
    refine BB_eq h.opU hQ (fun w w' _ _ => rfl) fun w w' hn => ?_
    simp only [tpf, F, hzero hb hd z u w w' _ hn, ite_false, ENNReal.zero_div]
  have e2 (b d : ℝ≥0) (hb : 0 < b) (hd : 0 < d) (z u : ℂ) :
      pairIntT (tpf ρ fun a => F (a.map g)) b d z u = BB V V (fun q => Q (Im Φ ρ q.1, Im Φ ρ q.2)) b d z u u z := by
    refine BB_eq h.opV hQ2 (fun w w' h1 h2 => ?_) fun w w' hn => ?_
    · set ω := ps b (br z u b w) (br u z d w') with hω
      have hj : br z u b w b = br u z d w' 0 := by rw [br_end _ _ hb le_rfl, br_zero]
      have hck : ck ρ ω (b + d) = ck ρ (br z u b w) b + ck ρ (br u z d w') d := ck_ps h.wt hj d
      have hck' : (ck ρ ω (b + d)).toNNReal = (ck ρ (br z u b w) b).toNNReal + (ck ρ (br u z d w') d).toNNReal := by
        rw [hck, Real.toNNReal_add (ck_nonneg h.wt _ _) (ck_nonneg h.wt _ _)]
      have l1 : (lp (b + d, ω)).map g = lp ((ck ρ (br z u b w) b).toNNReal + (ck ρ (br u z d w') d).toNNReal,
          ps (ck ρ (br z u b w) b).toNNReal (im Φ ρ (br z u b w)) (im Φ ρ (br u z d w'))) := by
        rw [lp_im h.wt h.cont g (add_pos hb hd) (hcl hb hd z u w w') fun s hs => ?_, hck']
        · exact lp_congr fun s hs => im_ps h.wt h.cont hj s hs
        · have := hstay hb z u w w' h1 h2 s hs
          rw [hg _ this, h.ext' this]
      change F ((lp (b + d, ω)).map g) / ar (wtE ρ) (b + d, ω) ^ 2 = F (lp _) / ar (wtE fun _ => 1) _ ^ 2
      rw [l1, ar_ck h.wt, ar_ck one_weight, ck_one]
      congr 3
      change ck ρ ω (b + d) = (((ck ρ (br z u b w) b).toNNReal + (ck ρ (br u z d w') d).toNNReal : ℝ≥0) : ℝ)
      rw [← hck', Real.coe_toNNReal _ (ck_nonneg h.wt _ _)]
    · have h3 := hzero hb hd z u w w' _ hn
      rw [← hsub] at h3
      simp only [tpf, F, h3, ite_false, ENNReal.zero_div]
  have e3 := h.pairs hQ
  have l1 : pairSum (wtE ρ) (tpf ρ fun a => F (a.map g)) = ∫⁻ z, ENNReal.ofReal (ρ z) *
      ∫⁻ b in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), ∫⁻ u, ENNReal.ofReal (ρ u) *
        BB V V (fun q => Q (Im Φ ρ q.1, Im Φ ρ q.2)) b.toNNReal d.toNNReal z u u z := by
    refine lintegral_congr fun z => congrArg _ (setLIntegral_congr_fun measurableSet_Ioi fun b hb =>
      setLIntegral_congr_fun measurableSet_Ioi fun d hd => lintegral_congr fun u => ?_)
    beta_reduce
    rw [e2 _ _ (Real.toNNReal_pos.2 hb) (Real.toNNReal_pos.2 hd)]; rfl
  have l2 : pairSum (wtE fun _ => 1) (tpf (fun _ => 1) F) =
      ∫⁻ z, ∫⁻ b in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), ∫⁻ u, BB (φ '' V) (φ '' V) Q b.toNNReal d.toNNReal z u u z := by
    refine lintegral_congr fun z => ?_
    rw [show wtE (fun _ => 1) z = 1 by simp [wtE], one_mul]
    refine setLIntegral_congr_fun measurableSet_Ioi fun b hb =>
      setLIntegral_congr_fun measurableSet_Ioi fun d hd => lintegral_congr fun u => ?_
    beta_reduce
    rw [e1 _ _ (Real.toNNReal_pos.2 hb) (Real.toNNReal_pos.2 hd), show wtE (fun _ => 1) u = 1 by simp [wtE], one_mul]
  exact l1.trans (e3.trans l2.symm)

end CriticalFK.P170
