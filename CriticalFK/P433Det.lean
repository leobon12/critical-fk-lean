import CriticalFK.P433Cv
import CriticalFK.P433Zl
import CriticalFK.P433Near
import CriticalFK.P433Tag

/-! P433, part T: the test at the tag converges when the zoomed field is close to a convergent bead and the masses far away are small. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB
open CriticalFK.S04 (StripNoise)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

/-- The scaled measure of the limit. -/
def Lm (m : ℝ) (ω : StripNoise) : FiniteMeasure ℝ := (Real.exp m).toNNReal • fv (ln 2 (hl 0 2 ω))
def Am (m : ℝ) (ω : StripNoise) : FiniteMeasure ℂ := (Real.exp (2 * m)).toNNReal • fv (ar 2 (hl 0 2 ω))

/-- The value in the limit. -/
def Ob (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (m : ℝ) (ω : StripNoise) : ℝ≥0∞ :=
  χ (((Lm m ω : Measure ℝ) (Iio 0)).toReal, ((Lm m ω : Measure ℝ) (Ioi 0)).toReal) * G (GeoC 2 0 (shift (hl 0 2 ω) m) (Lm m ω) (Am m ω))

theorem shift_app {U : Window} (h : Fld U) (c : ℝ) (φ : Test U) : shift h c φ = h φ + c * ∫ z : ℂ, φ z := by
  change h φ + regular U (fun _ => c) φ = _
  rw [S03S2.reg_apply (S03S2.loc_cont continuousOn_const), integral_const_mul]

theorem Dif.smul {L : FiniteMeasure ℝ} (h : Dif (L : Measure ℝ)) {c : ℝ} (hc : 0 < c) : Dif ((c.toNNReal • L : FiniteMeasure ℝ) : Measure ℝ) := by
  have e : ∀ B, ((c.toNNReal • L : FiniteMeasure ℝ) : Measure ℝ) B = ENNReal.ofReal c * (L : Measure ℝ) B := fun B => by
    rw [FiniteMeasure.toMeasure_smul]; rfl
  exact ⟨inferInstance, fun x => by rw [e, h.atom, mul_zero], fun O hO hn => by
    rw [e]; exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne' (h.supp O hO hn).ne'⟩

theorem fv_scale {E : Type*} [MeasurableSpace E] {c : ℝ} (hc : 0 < c) {μ : Measure E} (h : μ univ < ⊤) : fv (ENNReal.ofReal c • μ) = c.toNNReal • fv μ := by
  have h1 : (ENNReal.ofReal c • μ) univ < ⊤ := by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h
  apply Subtype.ext
  show (fv (ENNReal.ofReal c • μ) : Measure E) = ((c.toNNReal • fv μ : FiniteMeasure E) : Measure E)
  rw [fv_coe h1, FiniteMeasure.toMeasure_smul, fv_coe h]; rfl

/-- The data of a converging sequence of beads with heights. -/
structure Bd (η d m : ℕ → ℝ) (m₀ : ℝ) (ω : StripNoise) : Prop where
  mem : ∀ n, η n ∈ Ioo (3 / 2 : ℝ) 2
  two : Tendsto η atTop (𝓝 2)
  cv : Cv η d 0 ω
  good : ∀ n, Sk03.EdgeGood (η n) {0}ᶜ (hl (d n) (η n) ω) ∧ Sk03.AreaGood (η n) (hl (d n) (η n) ω)
  hm : Tendsto m atTop (𝓝 m₀)

/-- The bead with its height. -/
def kp (η d m : ℕ → ℝ) (ω : StripNoise) (n : ℕ) : HField := shift (hl (d n) (η n) ω) (m n)

variable {η d m : ℕ → ℝ} {m₀ : ℝ} {ω : StripNoise}

theorem Bd.pos (B : Bd η d m m₀ ω) (n : ℕ) : η n ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [(B.mem n).1], (B.mem n).2⟩

theorem Bd.dif (B : Bd η d m m₀ ω) : Dif (Lm m₀ ω : Measure ℝ) := by
  have h := B.cv.dif
  refine Dif.smul ?_ (Real.exp_pos _)
  rw [fv_coe h.fin.1]; exact h

theorem Bd.lt (B : Bd η d m m₀ ω) (n : ℕ) : ln (η n) (kp η d m ω n) univ < ⊤ ∧ ar (η n) (kp η d m ω n) univ < ⊤ := by
  unfold kp
  rw [ln_shift (B.pos n) (B.good n).1, ar_shift (B.pos n) (B.good n).2, Measure.smul_apply, Measure.smul_apply]
  exact ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (B.cv.lnf n), ENNReal.mul_lt_top ENNReal.ofReal_lt_top (B.cv.aref n)⟩

/-- **The beads with their heights converge.** -/
theorem Bd.tend (B : Bd η d m m₀ ω) : Tendsto (fun n => fv (ln (η n) (kp η d m ω n))) atTop (𝓝 (Lm m₀ ω)) ∧
    Tendsto (fun n => fv (ar (η n) (kp η d m ω n))) atTop (𝓝 (Am m₀ ω)) ∧ P99.Conv (kp η d m ω) (shift (hl 0 2 ω) m₀) := by
  have t1 : Tendsto (fun n => (Real.exp (η n / 2 * m n)).toNNReal) atTop (𝓝 (Real.exp m₀).toNNReal) := by
    refine (continuous_real_toNNReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    simpa using (B.two.div_const 2).mul B.hm
  have t2 : Tendsto (fun n => (Real.exp (η n * m n)).toNNReal) atTop (𝓝 (Real.exp (2 * m₀)).toNNReal) :=
    (continuous_real_toNNReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (B.two.mul B.hm))
  refine ⟨(t1.smul B.cv.ln).congr fun n => ?_, (t2.smul B.cv.ar).congr fun n => ?_, fun φ => ?_⟩
  · unfold kp; rw [ln_shift (B.pos n) (B.good n).1, fv_scale (Real.exp_pos _) (B.cv.lnf n)]
  · unfold kp; rw [ar_shift (B.pos n) (B.good n).2, fv_scale (Real.exp_pos _) (B.cv.aref n)]
  · unfold kp
    simp only [shift_app]
    exact (B.cv.fld φ).add (B.hm.mul_const _)

/-- Values of tests from the convergence of the data. -/
theorem val_conv (hχ : Continuous χ) (hG : Continuous G) (fχ : ∀ p, χ p ≠ ⊤) (fG : ∀ y, G y ≠ ⊤) {x y : ℕ → ℝ≥0∞} {s : ℕ → S04.DiskState}
    {x₀ y₀ : ℝ≥0∞} {s₀ : S04.DiskState} (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) (hx₀ : x₀ ≠ ⊤) (hy₀ : y₀ ≠ ⊤) (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun n => χ ((x n).toReal, (y n).toReal) * G (s n)) atTop (𝓝 (χ (x₀.toReal, y₀.toReal) * G s₀)) := by
  have h1 := (hχ.tendsto _).comp (((ENNReal.tendsto_toReal hx₀).comp hx).prodMk_nhds ((ENNReal.tendsto_toReal hy₀).comp hy))
  exact ENNReal.Tendsto.mul h1 (Or.inr (fG _)) ((hG.tendsto _).comp hs) (Or.inr (fχ _))

theorem fr_iio (a : ℝ) : (frontier (Iio a)).Countable := by rw [frontier_Iio]; exact countable_singleton _
theorem fr_ioi (a : ℝ) : (frontier (Ioi a)).Countable := by rw [frontier_Ioi]; exact countable_singleton _

/-- The test of the beads without a tag. -/
theorem Bd.obs (B : Bd η d m m₀ ω) (hχ : Continuous χ) (hG : Continuous G) (fχ : ∀ p, χ p ≠ ⊤) (fG : ∀ y, G y ≠ ⊤) :
    Tendsto (fun n => obs χ G (η n) 0 (Iio 0) (kp η d m ω n)) atTop (𝓝 (Ob χ G m₀ ω)) := by
  obtain ⟨t1, t2, t3⟩ := B.tend
  have hd := B.dif
  have s1 := tendsto_set hd.atom t1 (fr_iio 0)
  have s2 := tendsto_set hd.atom t1 (fr_ioi 0)
  simp only [fun n => fv_coe (B.lt n).1] at s1 s2
  exact val_conv hχ hG fχ fG s1 s2 (measure_ne_top _ _) (measure_ne_top _ _) (tendsto_geoC B.two two_ne_zero tendsto_const_nhds t3 hd t1 t2)

end CriticalFK.P433
