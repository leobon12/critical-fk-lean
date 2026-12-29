import CriticalFK.P604Asm
import CriticalFK.P62BoundaryRandomWeights
import CriticalFK.P44CouplingPaths

/-! P849, part 2: the radial function of `below` tested against a smooth function is continuous in its parameters; subsequences;
measurability of `below` along a measurable map into the sample space. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P849
open S49 P604

/-- The function in `below`, with free parameters: constant `c`, drift `a`, time `T`, charge `q`. -/
def rad (w : Two) (x : ℝ × ℝ × ℝ × ℝ) (u : ℂ) : ℝ := x.1 - dfc x.2.1 w (Real.log ‖u‖ + x.2.2.1) - x.2.2.2 * Real.log ‖u‖

theorem dfc_joint {w : Two} (hc : ∀ a, Continuous (dfc a w)) (hL : ∀ a b t : ℝ, |dfc a w t - dfc b w t| ≤ |a - b| * |t|) :
    Continuous fun x : ℝ × ℝ => dfc x.1 w x.2 := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have h1 : Tendsto (fun x : ℝ × ℝ => dfc x₀.1 w x.2) (𝓝 x₀) (𝓝 (dfc x₀.1 w x₀.2)) := ((hc x₀.1).comp continuous_snd).tendsto x₀
  refine h1.congr_dist ?_
  have h2 : Tendsto (fun x : ℝ × ℝ => |x₀.1 - x.1| * |x.2|) (𝓝 x₀) (𝓝 0) := by
    have : Continuous fun x : ℝ × ℝ => |x₀.1 - x.1| * |x.2| := by fun_prop
    simpa using this.tendsto x₀
  exact squeeze_zero (fun _ => dist_nonneg) (fun x => by rw [Real.dist_eq]; exact hL _ _ _) h2

theorem log_cont : ContinuousOn (fun u : ℂ => Real.log ‖u‖) (points pWin) := fun _ hu =>
  (continuous_norm.continuousAt.log (P603.mem_p.1 hu).1.ne').continuousWithinAt

theorem rad_cont {w : Two} (hc : ∀ a, Continuous (dfc a w)) (x : ℝ × ℝ × ℝ × ℝ) : ContinuousOn (rad w x) (points pWin) :=
  (continuousOn_const.sub ((hc _).comp_continuousOn (log_cont.add continuousOn_const))).sub (continuousOn_const.mul log_cont)

/-- The test of the radial function is continuous in the four parameters. -/
theorem rad_test {w : Two} (hc : ∀ a, Continuous (dfc a w)) (hL : ∀ a b t : ℝ, |dfc a w t - dfc b w t| ≤ |a - b| * |t|) (φ : Test pWin) :
    Continuous fun x => regular pWin (rad w x) φ := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hsub : tsupport φ ⊆ points pWin := φ.tsupport_subset
  obtain ⟨δ, hδ, hd⟩ : ∃ δ > (0 : ℝ), ∀ u ∈ tsupport φ, δ ≤ ‖u‖ := by
    rcases (tsupport φ).eq_empty_or_nonempty with he | hn
    · exact ⟨1, one_pos, fun u hu => by rw [he] at hu; exact hu.elim⟩
    · obtain ⟨v, hv, hm⟩ := hK.exists_isMinOn hn continuous_norm.continuousOn
      exact ⟨‖v‖, (P603.mem_p.1 (hsub hv)).1, fun u hu => hm hu⟩
  have hJ := dfc_joint hc hL
  have hl : Continuous fun u : ℂ => Real.log (max ‖u‖ δ) :=
    (continuous_norm.max continuous_const).log fun u => (hδ.trans_le (le_max_right _ _)).ne'
  let F : (ℝ × ℝ × ℝ × ℝ) → ℂ → ℝ := fun x u =>
    (x.1 - dfc x.2.1 w (Real.log (max ‖u‖ δ) + x.2.2.1) - x.2.2.2 * Real.log (max ‖u‖ δ)) * φ u
  have hF : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun p : (ℝ × ℝ × ℝ × ℝ) × ℂ => Real.log (max ‖p.2‖ δ) := hl.comp continuous_snd
    have h2 : Continuous fun p : (ℝ × ℝ × ℝ × ℝ) × ℂ => dfc p.1.2.1 w (Real.log (max ‖p.2‖ δ) + p.1.2.2.1) :=
      hJ.comp ((by fun_prop : Continuous fun p : (ℝ × ℝ × ℝ × ℝ) × ℂ => p.1.2.1).prodMk (h1.add (by fun_prop)))
    have h3 : Continuous fun p : (ℝ × ℝ × ℝ × ℝ) × ℂ => φ p.2 := φ.continuous.comp continuous_snd
    exact (((by fun_prop : Continuous fun p : (ℝ × ℝ × ℝ × ℝ) × ℂ => p.1.1).sub h2).sub
      ((by fun_prop : Continuous fun p : (ℝ × ℝ × ℝ × ℝ) × ℂ => p.1.2.2.2).mul h1)).mul h3
  refine (continuous_parametric_integral_of_continuous (μ := volume) hF hK).congr fun x => ?_
  have h0 : ∫ u in tsupport φ, rad w x u * φ u = ∫ u, rad w x u * φ u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by rw [image_eq_zero_of_notMem_tsupport hu, mul_zero]
  rw [S03S2.reg_apply (S03S2.loc_cont (rad_cont hc x)), ← h0]
  refine setIntegral_congr_fun hK.measurableSet fun u hu => ?_
  simp only [F, rad, max_eq_left (hd u hu)]

/-- Convergence in measure from almost sure convergence on subsequences. -/
theorem inMeasure_of_subseq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ℝ} [l.IsCountablyGenerated]
    {f : ℝ → Ω → ℝ} {g : Ω → ℝ} (hm : ∀ᶠ γ in l, AEStronglyMeasurable (f γ) P)
    (h : ∀ u : ℕ → ℝ, Tendsto u atTop l → ∃ ns : ℕ → ℕ, Tendsto ns atTop atTop ∧
      ∀ᵐ x ∂P, Tendsto (fun i => f (u (ns i)) x) atTop (𝓝 (g x))) : TendstoInMeasure P f l g := by
  intro ε hε
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hm)
  obtain ⟨ns, h1, h2⟩ := h (fun n => u (n + N)) (hu.comp (tendsto_add_atTop_nat N))
  exact ⟨fun i => ns i + N, tendstoInMeasure_of_tendsto_ae (fun i => hN _ (Nat.le_add_left _ _)) h2 ε hε⟩

theorem below_eq (γ l : ℝ) (p : PolarSample) : below γ l p = p.2.1 + regular pWin (rad p.1
    (2 / γ * Real.log (l / (perim γ p.2.1).toReal) + p.2.2, dr γ, endT (dr γ) p.1 p.2.2, Q γ)) := rfl

/-- The deficit at a random time is measurable. -/
theorem dfc_meas (hU : S01.U2_2_Coupling) (a : ℝ) : Measurable fun p : Two × ℝ => dfc a p.1 p.2 := by
  have h : Measurable fun p : Two × ℝ => ((a, (p.1.1, p.1.2, 0), p.2) : ℝ × S01.ShapeSample × ℝ) := by fun_prop
  exact Measurable.comp (g := fun x : ℝ × S01.ShapeSample × ℝ => S01.radialDeficit x.1 x.2.1 x.2.2) hU.1 h

theorem rad_meas (hU : S01.U2_2_Coupling) (a q : ℝ) {Ω : Type} [MeasurableSpace Ω] {w : Ω → Two} {c T : Ω → ℝ}
    (hw : Measurable w) (hc : Measurable c) (hT : Measurable T) :
    Measurable fun p : Ω × ℂ => rad (w p.1) (c p.1, a, T p.1, q) p.2 := by
  have mL : Measurable fun p : Ω × ℂ => Real.log ‖p.2‖ := measurable_snd.norm.log
  have h : Measurable fun p : Ω × ℂ => (w p.1, Real.log ‖p.2‖ + T p.1) :=
    (hw.comp measurable_fst).prodMk (mL.add (hT.comp measurable_fst))
  have md := (dfc_meas hU a).comp h
  exact ((hc.comp measurable_fst).sub md).sub (mL.const_mul q)

theorem comp_pair {f : Two × ℝ → ℝ} (hf : Measurable f) {Ω : Type} [MeasurableSpace Ω] {w : Ω → Two} {M : Ω → ℝ}
    (hw : Measurable w) (hM : Measurable M) : Measurable fun x => f (w x, M x) := hf.comp (hw.prodMk hM)

/-- `below` is measurable along every measurable map into the sample space with good marginals. -/
theorem below_meas (hU : S01.U2_2_Coupling) (hT : ∀ a, Measurable fun p : Two × ℝ => endT a p.1 p.2) {γ l : ℝ}
    (hp : AEMeasurable (fun G : PField => perim γ G) halfLat) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → Two} {G : Ω → PField} {M : Ω → ℝ} (mw : Measurable w) (mM : Measurable M) (hG : Measure.QuasiMeasurePreserving G P halfLat)
    (hw : ∀ᵐ x ∂P, ∀ a, Continuous (dfc a (w x))) : AEMeasurable (fun x => below γ l (w x, G x, M x)) P := by
  obtain ⟨V, mV, hV⟩ := hp
  have mT : Measurable fun x => endT (dr γ) (w x) (M x) := comp_pair (hT (dr γ)) mw mM
  have mc : Measurable fun x => 2 / γ * Real.log (l / (V (G x)).toReal) + M x :=
    ((((mV.comp hG.measurable).ennreal_toReal.const_div l).log).const_mul _).add mM
  refine (P62.Boundary.aemeasurable_add_regular hG.measurable (w := fun x => rad (w x)
    (2 / γ * Real.log (l / (V (G x)).toReal) + M x, dr γ, endT (dr γ) (w x) (M x), Q γ)) (rad_meas hU (dr γ) (Q γ) mw mc mT)
    (hw.mono fun x hx => rad_cont hx _)).congr ?_
  filter_upwards [hG.ae hV] with x hx
  rw [below_eq, hx]

end CriticalFK.P849
