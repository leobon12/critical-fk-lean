import CriticalFK.P432Swap

/-! P432, part 15 (first side): a mark on a bead of the left list, weighted by the event that the right list is short. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank chainLen chainBy D1 D3 afterBead beforeBead weldInt)
open CriticalFK.P291 (measurable_mass)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField}

theorem swap₂ {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A) (ν : Measure B) (ρ : Measure C) [SFinite μ]
    [SFinite ν] [SFinite ρ] {f : A × B × C → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, f (a, b, c) ∂ρ ∂ν ∂μ = ∫⁻ b, ∫⁻ a, ∫⁻ c, f (a, b, c) ∂ρ ∂μ ∂ν :=
  lintegral_lintegral_swap (f := fun a b => ∫⁻ c, f (a, b, c) ∂ρ) (Measurable.lintegral_prod_right' (f := fun p : (A × B) × C => f (p.1.1, p.1.2, p.2))
      (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).aemeasurable

theorem rl_dil (hG : Ok3 G) (s : Side) {h : HField} (hh : h ∈ G) {a : ℝ} (ha : 0 < a) : rl s (chg 2 hWin (mulChart (a : ℂ)) h) = rl s h := by
  unfold rl; rw [P291.len_dil (hG.inv.nice h hh) s ha]

/-- Mass of the chains `D_1(T, ·)` with right length less than `M t`. -/
def mx (hG : Ok3 G) (M : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ := P291.mass .left (fun y => if tl hG .right y < M * q.2 then 1 else 0) q.1

theorem measurable_mx (hG : Ok3 G) (M : ℝ) : Measurable (mx hG M) :=
  measurable_mass₂ (Y := ℝ) .left (H := fun q => if tl hG .right q.2 < M * q.1 then 1 else 0)
    (Measurable.ite (measurableSet_lt ((measurable_tl hG .right).comp measurable_snd) (measurable_const.mul measurable_fst)) measurable_const measurable_const)

/-- The factor of the first side. -/
def Ax (hG : Ok3 G) (M t : ℝ) : ℝ≥0∞ :=
  ∫⁻ r, ∫⁻ r', mx hG M (tl hG .right (plainBeads 2 r) + t + tl hG .right (plainBeads 2 r'), t) ∂D1 ∂D1

variable {Φ : HField → ℝ≥0∞}

def EX (G : Set HField) (M : ℝ) (Φ : HField → ℝ≥0∞) (q : ℝ × Cn × HField × Cn) : ℝ≥0∞ :=
  if q.2.2.1 ∈ G ∧ q.1 < M * rl .right q.2.2.1 then Φ q.2.2.1 else 0

theorem measurable_EX (hG : Ok3 G) (M : ℝ) (hΦ : Measurable Φ) : Measurable (EX G M Φ) := by
  have h1 : Measurable fun q : ℝ × Cn × HField × Cn => q.2.2.1 := measurable_snd.snd.fst
  exact Measurable.ite ((h1 hG.inv.meas).inter (measurableSet_lt measurable_fst (((measurable_rl .right).comp h1).const_mul M))) (hΦ.comp h1) measurable_const

theorem inv_EX (hG : Ok3 G) (M : ℝ) (hd : ∀ a : ℝ, 0 < a → ∀ h, Φ (chg 2 hWin (mulChart (a : ℂ)) h) = Φ h) : DInv (EX G M Φ) := by
  intro y A B a ha h
  have h1 := hG.inv.dil a ha h
  unfold EX
  by_cases hh : h ∈ G
  · simp only [h1, hh, rl_dil hG .right hh ha, hd a ha h]
  · simp only [h1, hh, false_and]
    exact (ite_eq_right id).trans (ite_eq_right id).symm

/-- The function of the two lists. -/
def UX (hG : Ok3 G) (M : ℝ) (Φ : HField → ℝ≥0∞) (p : Cn × Cn) : ℝ≥0∞ := pal (EX G M Φ) (tl hG .right p.2, p.1)

theorem measurable_UX (hG : Ok3 G) (M : ℝ) (hΦ : Measurable Φ) : Measurable (UX hG M Φ) :=
  (measurable_pal (measurable_EX hG M hΦ)).comp (((measurable_tl hG .right).comp measurable_snd).prodMk measurable_fst)

instance (s : Side) (T : ℝ) : SFinite (chainBy 2 1 s T) := by unfold S41.chainBy; infer_instance

/-- **First side.** -/
theorem x_side (hG : Ok3 G) (M : ℝ) (hΦ : Measurable Φ) (hd : ∀ a : ℝ, 0 < a → ∀ h, Φ (chg 2 hWin (mulChart (a : ℂ)) h) = Φ h) :
    weldInt (chainBy 2 1 .right) (chainBy 2 1 .left) (fun r r' => UX hG M Φ (plainBeads 2 r, plainBeads 2 r')) =
      ∫⁻ h, Φ h * Ax hG M (rl .right h) ∂D3 := by
  have mE := measurable_EX hG M hΦ
  let E' : (ℝ × Unit) × Cn × HField × Cn → ℝ≥0∞ := fun q => if q.2.2.1 ∈ G then Φ q.2.2.1 * mx hG M (q.1.1, rl .right q.2.2.1) else 0
  have h1 : Measurable fun q : (ℝ × Unit) × Cn × HField × Cn => q.2.2.1 := measurable_snd.snd.fst
  have mE' : Measurable E' := by
    refine Measurable.ite (h1 hG.inv.meas) ((hΦ.comp h1).mul ((measurable_mx hG M).comp ?_)) measurable_const
    exact measurable_fst.fst.prodMk ((measurable_rl .right).comp h1)
  have dE' : DInv E' := by
    intro y A B a ha h
    have h1 := hG.inv.dil a ha h
    by_cases hh : h ∈ G
    · simp only [E', h1, hh, rl_dil hG .right hh ha, hd a ha h]
    · simp only [E', h1, hh]
      exact (ite_eq_right id).trans (ite_eq_right id).symm
  have key : ∀ T (x : Cn), ∫⁻ r', UX hG M Φ (x, plainBeads 2 r') ∂chainBy 2 1 .left T = pal E' ((T, ()), x) := fun T x => by
    have mt : Measurable fun q : (Unit × RawChain HField) × Cn × HField × Cn => (tl hG .right (plainBeads 2 q.1.2), q.2) :=
      ((measurable_tl hG .right).comp ((measurable_plainBeads 2).comp measurable_fst.snd)).prodMk measurable_snd
    have h := pal_int (Y := Unit) (chainBy 2 1 .left T) (E := fun q => EX G M Φ (tl hG .right (plainBeads 2 q.1.2), q.2)) (mE.comp mt) () x
    refine h.trans (tsum_congr fun n => ?_)
    refine congrArg (fun f => Option.elim _ 0 f) (funext fun p => ?_)
    show ∫⁻ z, EX G M Φ (tl hG .right (plainBeads 2 z), _) ∂chainBy 2 1 .left T = E' _
    unfold EX
    by_cases hh : p.2 ∈ G
    · simp only [E', hh, true_and, if_true]
      unfold mx P291.mass
      rw [← lintegral_const_mul]
      · refine lintegral_congr fun z => ?_
        by_cases hz : tl hG .right (plainBeads 2 z) < M * rl .right p.2
        · rw [ite_eq_left hz]; exact (mul_one _).symm.trans (congrArg _ (ite_eq_left hz).symm)
        · rw [ite_eq_right hz]; exact (mul_zero _).symm.trans (congrArg _ (ite_eq_right hz).symm)
      · exact (Measurable.ite (measurableSet_lt (measurable_tl hG .right) measurable_const) measurable_const measurable_const).comp (measurable_plainBeads 2)
    · simp only [E', hh, false_and, if_false, lintegral_zero]
  unfold weldInt
  simp only [key]
  have h2 := disint_len hG .right (H := fun q => pal E' ((q.1, ()), q.2)) ((measurable_pal mE').comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  refine h2.trans ((palm_len hG .right mE' dE' ()).trans ?_)
  have m3 : Measurable fun q : RawChain HField × HField × RawChain HField =>
      E' ((tl hG .right (plainBeads 2 q.1) + rl .right q.2.1 + tl hG .right (plainBeads 2 q.2.2), ()), plainBeads 2 q.1, q.2.1, plainBeads 2 q.2.2) := by
    have k1 : Measurable fun q : RawChain HField × HField × RawChain HField => plainBeads 2 q.1 := (measurable_plainBeads 2).comp measurable_fst
    have k2 : Measurable fun q : RawChain HField × HField × RawChain HField => plainBeads 2 q.2.2 := (measurable_plainBeads 2).comp measurable_snd.snd
    exact mE'.comp ((((((measurable_tl hG .right).comp k1).add ((measurable_rl .right).comp measurable_snd.fst)).add ((measurable_tl hG .right).comp k2)).prodMk
      measurable_const).prodMk (k1.prodMk (measurable_snd.fst.prodMk k2)))
  refine (swap₂ D1 D3 D1 m3).trans ?_
  · refine lintegral_congr_ae (hG.three.mono fun h hh => ?_)
    simp only [E', hh, if_true]
    have m4 : Measurable fun q : RawChain HField × RawChain HField =>
        mx hG M (tl hG .right (plainBeads 2 q.1) + rl .right h + tl hG .right (plainBeads 2 q.2), rl .right h) := by
      have k1 : Measurable fun q : RawChain HField × RawChain HField => tl hG .right (plainBeads 2 q.1) :=
        (measurable_tl hG .right).comp ((measurable_plainBeads 2).comp measurable_fst)
      have k2 : Measurable fun q : RawChain HField × RawChain HField => tl hG .right (plainBeads 2 q.2) :=
        (measurable_tl hG .right).comp ((measurable_plainBeads 2).comp measurable_snd)
      exact (measurable_mx hG M).comp (((k1.add measurable_const).add k2).prodMk measurable_const)
    unfold Ax
    rw [← lintegral_const_mul _ m4.lintegral_prod_right']
    refine lintegral_congr fun r => ?_
    rw [← lintegral_const_mul]
    exact m4.comp (measurable_const.prodMk measurable_id)

end CriticalFK.P432
