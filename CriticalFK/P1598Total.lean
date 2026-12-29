import CriticalFK.P1598Mass

/-! P1598: the total mass of the codes of one class. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

variable {c : FiniteChartCode} {x y : PalmSample} {K P : ℝ} {m : MosaicMarks} {k : RawChartKey c} {s : List (ℕ × ℕ)} {κ : Skeleton}

def swB (c : FiniteChartCode) (x : PalmSample) (a : S12.Address) (t : ℕ) (i : Fin c.key.schema.sweeps) : ℝ≥0∞ :=
  if c.sweepRetained i.val then mk (stepAt c x a t) else move (stepAt c x a t)

def jumpB (D P : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2 * (D * ((F05.peelingTime P)⁻¹ * P⁻¹)))

/-- Bound of the sum over the item t of a. -/
def stB (c : FiniteChartCode) (x : PalmSample) (K P : ℝ) (m : MosaicMarks) (D D' : ℝ) (a : S12.Address) (t : ℕ) : ℝ≥0∞ :=
  if h : ∃ i, InSweep c x P m a t i then swB c x a t h.choose else
    if AtJump c x P m a t then jumpB D P * ∏ j ∈ ringAt c x P m a t, cv c x K P m j else
      if t ∈ entered c x a then ENNReal.ofReal D' else ENNReal.ofReal (18/25)

theorem step_sum {h : ℕ → ℝ} (hK : 1 ≤ K) {D₀ D₁ P₀ : ℝ} (hD : 0 < D₀) (hP₀ : 1 < P₀)
    (hJ : ∀ P ≥ P₀, ∀ j : ℕ, P / K ≤ j → j ≤ K * P → S03.cStar⁻¹ ^ 2 * S03.f j ≤ D₀ * ((F05.peelingTime P)⁻¹ * P⁻¹))
    (hE : ∀ s : ℕ, ∑' z : Item, (if Fit s z then mark z * pt z.2 * ENNReal.ofReal (h (nx s z) / h s) else 0) ≤ ENNReal.ofReal D₁)
    (hP : P ≥ P₀) (hx : x ∈ Cls c K P m k s κ) {a : S12.Address} (ha : a ∈ callers c) (t q : ℕ) :
    ∑' z, stW c x P m h (Cls c K P m k s κ) a t q z ≤ stB c x K P m D₀ D₁ a t := by
  unfold stW stB
  by_cases hs : ∃ i, InSweep c x P m a t i
  · simp only [hs, ite_true, dite_true]
    exact sweep_step_sum hx ha hs.choose_spec
  by_cases hj : AtJump c x P m a t
  · simp only [hs, hj, ite_true, ite_false, dite_false]
    exact jump_step_sum hK hD hP₀ hJ hP hx hj _
  by_cases he : t ∈ entered c x a
  · simp only [hs, hj, he, ite_true, ite_false, dite_false]
    exact hE q
  · simp only [hs, hj, he, ite_false, dite_false]
    exact bare_total

/-- Total mass of a class. -/
theorem class_sum {h : ℕ → ℝ} {C C₃ : ℝ} (hK : 1 ≤ K) {D₀ D₁ P₀ : ℝ} (hD : 0 < D₀) (hP₀ : 1 < P₀)
    (hJ : ∀ P ≥ P₀, ∀ j : ℕ, P / K ≤ j → j ≤ K * P → S03.cStar⁻¹ ^ 2 * S03.f j ≤ D₀ * ((F05.peelingTime P)⁻¹ * P⁻¹))
    (hE : ∀ s : ℕ, ∑' z : Item, (if Fit s z then mark z * pt z.2 * ENNReal.ofReal (h (nx s z) / h s) else 0) ≤ ENNReal.ofReal D₁)
    (hP : P ≥ P₀) (hKP : K ≤ P) (H : Pot h C C₃ K P) (hx : x ∈ Cls c K P m k s κ) :
    ∑' o : ((fun y => chartCode c y P m) '' Cls c K P m k s κ), chartMass P o ≤
      ENNReal.ofReal (K * P⁻¹) * ENNReal.ofReal (K / P) ^ c.key.marks.length * ENNReal.ofReal (C ^ 2 * C₃ ^ (rq c).length) ^ cn c *
        ((∏ j ∈ ringCentral c, cv c x K P m j) * ∏ i : Fin (cn c), ((∏ t ∈ Finset.range (stopStep c x P m (ad c i)),
          stB c x K P m D₀ D₁ (ad c i) t) * ∏ q ∈ atA c (ad c i), termVal c x P m q)) := by
  have hP0 : 0 < P := by linarith
  set S := Cls c K P m k s κ with hS
  set A := ENNReal.ofReal (K * P⁻¹) * ENNReal.ofReal (K / P) ^ c.key.marks.length * ENNReal.ofReal (C ^ 2 * C₃ ^ (rq c).length) ^ cn c
  have hpick : ∀ o : ChartOutcome, ∃ y, o ∈ (fun y => chartCode c y P m) '' S → y ∈ S ∧ chartCode c y P m = o := by
    intro o
    by_cases ho : o ∈ (fun y => chartCode c y P m) '' S
    · obtain ⟨y, h1, h2⟩ := ho; exact ⟨y, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨x, fun h => absurd h ho⟩
  choose pick hpk using hpick
  refine (tsum_le_of_inj _ _ (fun q => A * totalWeight (LL c x P m) (WW c x P m h S) (GG c x P m) (szOf c x) (rho c x P m S) q)
    (fun o => Phi c P m (pick o)) ?_ ?_).trans ?_
  · intro o ho o' ho' he
    obtain ⟨h1, h2⟩ := hpk o ho
    obtain ⟨h3, h4⟩ := hpk o' ho'
    rw [← h2, ← h4]
    exact phi_injective h1 h3 he
  · intro o ho
    obtain ⟨h1, h2⟩ := hpk o ho
    have := mass_le hK hP0 hKP H hx h1
    rw [h2] at this
    exact this
  · rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_right ?_ _
    exact tree_total (rk := fun i => (ad c i).length) (b := fun i t => stB c x K P m D₀ D₁ (ad c i) t)
      (τ := fun i => ∏ q ∈ atA c (ad c i), termVal c x P m q)
      (fun R o o' i hi => szOf_congr R o o' i hi)
      (fun i t _ q => step_sum hK hD hP₀ hJ hE hP hx (ad_mem i) t q)
      (fun i n => last_sum hx.1 _ n) (rho_sum hK hP0 hx)

end CriticalFK.P1598
