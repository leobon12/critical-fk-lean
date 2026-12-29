import CriticalFK.P348ChainC

/-! P348: the two bounds for one cell: many levels not met well, and a large jump or a large profile. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348

namespace Env
variable (e : Env)

/-- Two fields of the disk and the seeds of all scales. -/
abbrev Sp := (Fld e.D × Fld e.D) × (ℕ → Seeds)
def spLaw : Measure e.Sp := ((S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ)).prod (Measure.infinitePi fun _ : ℕ => seedLaw)

instance : IsProbabilityMeasure e.spLaw := by
  have := P53.disk_probability 0 e.hϱ
  unfold spLaw; infer_instance

def hd (x : e.Sp) : e.Z := ((e.w x.1.1, e.w x.1.2), x.2 0)
def tl (x : e.Sp) : e.Sp := ((e.i x.1.1, e.i x.1.2), fun n => x.2 (n + 1))

theorem measurable_hd : Measurable e.hd :=
  ((e.patch.mw.comp (measurable_fst.comp measurable_fst)).prodMk (e.patch.mw.comp (measurable_snd.comp measurable_fst))).prodMk
    ((measurable_pi_apply 0).comp measurable_snd)
theorem measurable_tl : Measurable e.tl :=
  ((e.patch.mi.comp (measurable_fst.comp measurable_fst)).prodMk (e.patch.mi.comp (measurable_snd.comp measurable_fst))).prodMk
    (measurable_pi_iff.2 fun n => (measurable_pi_apply (n + 1)).comp measurable_snd)

theorem split_sp : e.spLaw.map (fun x => (e.hd x, e.tl x)) = e.nu.prod e.spLaw := by
  have hP := P53.disk_probability 0 e.hϱ
  have := e.prob_w
  have h1 := split_prod e.patch.mw e.patch.mi e.patch.mw e.patch.mi e.patch.law e.patch.law
  have h2 := infinitePi_head_tail seedLaw
  exact split_prod (f₁ := fun p : Fld e.D × Fld e.D => (e.w p.1, e.w p.2)) (g₁ := fun p : Fld e.D × Fld e.D => (e.i p.1, e.i p.2))
    (f₂ := fun ω : ℕ → Seeds => ω 0) (g₂ := fun (ω : ℕ → Seeds) n => ω (n + 1))
    ((e.patch.mw.comp measurable_fst).prodMk (e.patch.mw.comp measurable_snd))
    ((e.patch.mi.comp measurable_fst).prodMk (e.patch.mi.comp measurable_snd))
    (measurable_pi_apply 0) (measurable_pi_iff.2 fun n => measurable_pi_apply (n + 1)) h1 h2

/-- The noises of a sample. -/
abbrev zz (x : e.Sp) : ℕ → e.Z := CriticalFK.P348.noise e.hd e.tl x
end Env

theorem Par.path_x (P : Par) (s : St) (ξ Y : ℕ → ℝ) (k : ℕ) : (P.path s ξ Y k).x = s.x + ∑ j ∈ Finset.range k, ξ j := by
  induction k with
  | zero => simp [Par.path]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    change (P.next _ _ _).x = _
    unfold Par.next; split_ifs <;> rfl

section Prod
variable {Q Z X : Type*} [MeasurableSpace Q] [MeasurableSpace Z] [MeasurableSpace X]
  {fac : ℕ → Q → Z → ℝ≥0∞} {nx : ℕ → Q → Z → Q} {V : ℕ → Q → ℝ≥0∞} {π : X → Z} {σ : X → X}

/-- The bound for an event, with a random initial state. -/
theorem event_le_prod {ν : Measure Z} {μ : Measure X} [SFinite ν] [SFinite μ] {Inv : ℕ → Q → Prop}
    (hf : ∀ j, Measurable fun p : Q × Z => fac j p.1 p.2) (hn : ∀ j, Measurable fun p : Q × Z => nx j p.1 p.2)
    (hV : ∀ j, Measurable (V j)) (hπ : Measurable π) (hσ : Measurable σ) (hs : μ.map (fun x => (π x, σ x)) = ν.prod μ)
    (hμ : μ univ = 1) (hi : ∀ j q, Inv j q → ∀ᵐ z ∂ν, Inv (j + 1) (nx j q z))
    (hstep : ∀ j q, Inv j q → ∫⁻ z, fac j q z * V (j + 1) (nx j q z) ∂ν ≤ V j q) (m : ℕ) {ρ : Measure Q} [SFinite ρ]
    (hq : ∀ᵐ q ∂ρ, Inv 0 q) {K : Q → ℝ≥0∞} (hK : Measurable K) {A : Set (Q × X)}
    (hA : ∀ q x, (q, x) ∈ A → 1 ≤ K q * ((∏ i ∈ Finset.range m, fac i (orbit nx q (noise π σ x) i) (noise π σ x i)) *
      V m (orbit nx q (noise π σ x) m))) : ρ.prod μ A ≤ ∫⁻ q, K q * V 0 q ∂ρ := by
  have hm := measurable_gain hf hn hV hπ hσ m 0
  have hm2 : Measurable fun p : Q × X => K p.1 * gain fac nx V π σ m 0 p.1 p.2 := (hK.comp measurable_fst).mul hm
  have h1 : ρ.prod μ A ≤ ρ.prod μ {p | 1 ≤ K p.1 * gain fac nx V π σ m 0 p.1 p.2} := by
    refine measure_mono fun p hp => ?_
    have := hA p.1 p.2 hp
    change 1 ≤ K p.1 * gain fac nx V π σ m 0 p.1 p.2
    rw [gain_eq]; simpa only [zero_add] using this
  refine h1.trans ?_
  have h2 := mul_meas_ge_le_lintegral hm2 (1 : ℝ≥0∞) (μ := ρ.prod μ)
  rw [one_mul] at h2
  refine h2.trans ?_
  rw [lintegral_prod _ hm2.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [hq] with q hq
  have hm3 : Measurable fun x => gain fac nx V π σ m 0 q x := hm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul _ hm3]
  exact mul_le_mul_right (gain_le hf hn hV hπ hσ hs hμ hi hstep m 0 q hq) _
end Prod

namespace Ch
open MoT.S03S2 S10 S15
variable {e : Env} {V : Type*} (C : Ch e V)

/-- The states along a sample. -/
abbrev orb (q : e.Q) (z : ℕ → e.Z) (j : ℕ) : e.Q := orbit C.nx q z j

/-- The sizes of the noises. -/
abbrev Ys (z : ℕ → e.Z) (j : ℕ) : ℝ := e.Nf (C.Vs j) (z j).1

theorem orb_fst (q : e.Q) (z : ℕ → e.Z) (j : ℕ) : (C.orb q z j).1 = C.P.path q.1 (fun j => ξ (z j)) (C.Ys z) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change C.P.next (C.orb q z j).1 _ _ = _
    rw [ih]; rfl

theorem prod_wt (q : e.Q) (z : ℕ → e.Z) (k : ℕ) :
    ∏ j ∈ Finset.range k, e.wt (z j) = Real.exp (2 * e.T * k - 2 * ((C.orb q z k).1.x - q.1.x)) := by
  rw [orb_fst, Par.path_x, add_sub_cancel_left, Finset.mul_sum]
  simp only [Env.wt]
  rw [← Real.exp_sum]
  congr 1
  have : ∀ j ∈ Finset.range k, 2 * e.a (z j).1.1 - 2 * (e.T : ℝ) = 2 * e.T - 2 * ξ (z j) := fun j _ => by unfold ξ; ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

variable {C} [MeasurableSpace V] {M' : ℝ → ℝ} {mm : ℝ} {δ : ℝ≥0∞}

/-- **Many levels not met well.** -/
theorem cell_B (O : C.Ok M' mm δ) {ρ : Measure e.Q} [SFinite ρ] (hρ : ∀ᵐ q ∂ρ, C.Inv 0 q) (k : ℕ) (Λ ζ : ℝ) :
    ρ.prod e.spLaw {p | C.P.Inv p.1.1 ∧ p.1.1.l = 0 ∧ p.1.1.a = 0 ∧ C.P.n ≤ (C.orb p.1 (e.zz p.2) k).1.l ∧
      (C.orb p.1 (e.zz p.2) k).1.x ≤ Λ ∧
      ζ ≤ (((Finset.range C.P.n).filter fun l => ¬ C.P.Hit p.1.1 (fun j => ξ (e.zz p.2 j)) (C.Ys (e.zz p.2))
        (fun j => C.φ j (C.orb p.1 (e.zz p.2) j) (e.zz p.2 j)) k l).card : ℝ)} ≤
      ∫⁻ q, ENNReal.ofReal (Real.exp (-(2 * e.T * k) + 2 * Λ - 2 * q.1.x - (C.P.κ * C.P.w * (ζ - 1) - C.P.n))) *
        ENNReal.ofReal (C.P.V q.1) ∂ρ := by
  have hOk := O.good.ok
  refine event_le_prod (fac := C.fac) (nx := C.nx) (V := fun _ q => ENNReal.ofReal (C.P.V q.1)) (Inv := C.Inv)
    (measurable_fac O) (measurable_nx O) (fun _ => (C.P.meas_V measurable_fst).ennreal_ofReal) e.measurable_hd e.measurable_tl
    e.split_sp measure_univ (inv_step O) (hstep O) k hρ
    (K := fun q => ENNReal.ofReal (Real.exp (-(2 * e.T * k) + 2 * Λ - 2 * q.1.x - (C.P.κ * C.P.w * (ζ - 1) - C.P.n))))
    (((((St.measurable_x.comp measurable_fst).const_mul 2).const_sub _).sub_const _).exp.ennreal_ofReal) fun q x hx => ?_
  · obtain ⟨hq, hl, ha, h1, h2, h3⟩ := hx
    have hYs : ∀ j, 0 ≤ C.Ys (e.zz x) j := fun j => (abs_nonneg _).trans ((e.noise O.M0 O.mom (O.Vs j)).le (e.zz x j))
    have h4 := orb_fst C q (e.zz x) k
    have h5 := Par.factors_large (P := C.P) (ξ := fun j => ξ (e.zz x j)) hOk hq hl ha hYs
      (fun j => C.φ j (C.orb q (e.zz x) j) (e.zz x j)) (m := k) (by rw [← h4]; exact h1) h3
    have h6 := prod_wt C q (e.zz x) k
    have h7 : ∏ j ∈ Finset.range k, C.fac j (C.orb q (e.zz x) j) (e.zz x j) = ENNReal.ofReal
        ((∏ j ∈ Finset.range k, e.wt (e.zz x j)) * ∏ j ∈ Finset.range k,
          (Real.exp (C.P.κ * C.P.w * C.P.ch (C.P.path q.1 (fun j => ξ (e.zz x j)) (C.Ys (e.zz x)) j) (ξ (e.zz x j)) (C.Ys (e.zz x) j)
            (C.φ j (C.orb q (e.zz x) j) (e.zz x j))) * C.P.pf (C.P.path q.1 (fun j => ξ (e.zz x j)) (C.Ys (e.zz x)) j) (ξ (e.zz x j)))) := by
      rw [← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg]
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [← orb_fst]; rfl
      · intro j _
        refine mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le ?_)
        unfold Par.pf; split_ifs <;> positivity
    change 1 ≤ ENNReal.ofReal (Real.exp (-(2 * e.T * k) + 2 * Λ - 2 * q.1.x - (C.P.κ * C.P.w * (ζ - 1) - C.P.n))) *
      ((∏ j ∈ Finset.range k, C.fac j (C.orb q (e.zz x) j) (e.zz x j)) *
      ENNReal.ofReal (C.P.V (C.orb q (e.zz x) k).1))
    have h8 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C.P.V (C.orb q (e.zz x) k).1) := ENNReal.one_le_ofReal.2 (Par.one_le_V hOk _)
    refine le_trans ?_ (mul_le_mul' le_rfl (mul_le_mul' le_rfl h8))
    rw [mul_one, h7, h6, mul_comm, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (le_trans (Real.exp_pos _).le h5))]
    refine ENNReal.one_le_ofReal.2 ?_
    set PP := ∏ j ∈ Finset.range k, (Real.exp (C.P.κ * C.P.w * C.P.ch (C.P.path q.1 (fun j => ξ (e.zz x j)) (C.Ys (e.zz x)) j)
      (ξ (e.zz x j)) (C.Ys (e.zz x) j) (C.φ j (C.orb q (e.zz x) j) (e.zz x j))) *
        C.P.pf (C.P.path q.1 (fun j => ξ (e.zz x j)) (C.Ys (e.zz x)) j) (ξ (e.zz x j)))
    set E := Real.exp (-(2 * e.T * k) + 2 * Λ - 2 * q.1.x - (C.P.κ * C.P.w * (ζ - 1) - C.P.n)) with hE
    calc (1 : ℝ) ≤ Real.exp (2 * e.T * k - 2 * ((C.orb q (e.zz x) k).1.x - q.1.x)) * Real.exp (C.P.κ * C.P.w * (ζ - 1) - C.P.n) * E := by
          rw [hE, ← Real.exp_add, ← Real.exp_add]
          refine Real.one_le_exp ?_
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le) (Real.exp_pos _).le

/-- One step of the exponential moment of the profile. -/
theorem prof_step {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {N : X → ℝ} {t p Mb : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (Real.exp (t * N x)) ∂ν ≤ ENNReal.ofReal Mb) (A : ℝ≥0∞) :
    ∫⁻ x, (ENNReal.ofReal (Real.exp (t * (p / 2 + N x))) + A) ∂ν ≤ ENNReal.ofReal (Real.exp (t * p)) + (ENNReal.ofReal (Mb ^ 2) + A) := by
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, ← add_assoc]
  refine add_le_add ?_ le_rfl
  have h1 : ∀ x, ENNReal.ofReal (Real.exp (t * (p / 2 + N x))) =
      ENNReal.ofReal (Real.exp (t * p / 2)) * ENNReal.ofReal (Real.exp (t * N x)) := fun x => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_add (Real.exp_pos _).le (sq_nonneg _)]
  refine (mul_le_mul_right h _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : Real.exp (t * p) = Real.exp (t * p / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e1]
  nlinarith [sq_nonneg (Real.exp (t * p / 2) - Mb), Real.exp_pos (t * p / 2), sq_nonneg (Real.exp (t * p / 2)), sq_nonneg Mb]

/-- **A large jump or a large profile.** -/
theorem cell_C (O : C.Ok M' mm δ) {ρ : Measure e.Q} [SFinite ρ] (k : ℕ) {b' β C₂ A : ℝ} (hC₂ : 0 ≤ C₂) (hA : 0 ≤ A) :
    ρ.prod e.spLaw {p | (C.orb p.1 (e.zz p.2) k).1.x ≤ b' + C₂ * (C.orb p.1 (e.zz p.2) (k + 1)).1.p ∧
      β ≤ C₂ * (C.orb p.1 (e.zz p.2) (k + 1)).1.p} ≤
      ∫⁻ q, ENNReal.ofReal (Real.exp (-(2 * e.T * k) + 2 * b' - 2 * q.1.x - A * β)) * (ENNReal.ofReal (Real.exp ((2 + A) * C₂ * q.1.p)) +
        (k + 1 : ℕ) * (ENNReal.ofReal (M' ((2 + A) * C₂ + 2) ^ 2) + ENNReal.ofReal (M' ((2 + A) * C₂) ^ 2))) ∂ρ := by
  set t : ℝ := (2 + A) * C₂ with ht
  have ht0 : 0 ≤ t := by positivity
  set c : ℝ≥0∞ := ENNReal.ofReal (M' (t + 2) ^ 2) + ENNReal.ofReal (M' t ^ 2) with hc
  let fc : ℕ → e.Q → e.Z → ℝ≥0∞ := fun j _ z => if j < k then ENNReal.ofReal (e.wt z) else if j = k then 1 else 0
  let W : ℕ → e.Q → ℝ≥0∞ := fun j q => ENNReal.ofReal (Real.exp (t * q.1.p)) + (k + 1 - j : ℕ) * c
  have mW : ∀ j, Measurable (W j) := fun j =>
    (((St.measurable_p.comp measurable_fst).const_mul t).exp.ennreal_ofReal).add_const _
  have mfc : ∀ j, Measurable fun p : e.Q × e.Z => fc j p.1 p.2 := fun j => by
    by_cases hj : j < k
    · simp only [fc, if_pos hj]; exact (e.measurable_wt.comp measurable_snd).ennreal_ofReal
    · simp only [fc, if_neg hj]; split_ifs <;> exact measurable_const
  have hmain := event_le_prod (ν := e.nu) (μ := e.spLaw) (fac := fc) (nx := C.nx) (V := W) (Inv := fun _ _ => True) (ρ := ρ)
    (K := fun q => ENNReal.ofReal (Real.exp (-(2 * e.T * k) + 2 * b' - 2 * q.1.x - A * β)))
    (A := {p | (C.orb p.1 (e.zz p.2) k).1.x ≤ b' + C₂ * (C.orb p.1 (e.zz p.2) (k + 1)).1.p ∧
      β ≤ C₂ * (C.orb p.1 (e.zz p.2) (k + 1)).1.p})
    mfc (measurable_nx O) mW e.measurable_hd e.measurable_tl e.split_sp measure_univ (fun _ _ _ => ae_of_all _ fun _ => trivial)
    (fun j q _ => ?_) (k + 1) (ae_of_all _ fun _ => trivial)
    ((((St.measurable_x.comp measurable_fst).const_mul 2).const_sub _).sub_const _).exp.ennreal_ofReal (fun q x hx => ?_)
  · exact hmain.trans (le_of_eq (by simp only [W, Nat.sub_zero]))
  · have N := e.noise O.M0 O.mom (O.Vs j)
    have hprob := N.prob
    have mN : Measurable fun z : e.Z => e.Nf (C.Vs j) z.1 := N.mY
    by_cases hj : j ≤ k
    swap
    · have h0 : ∀ z, fc j q z = 0 := fun z => by simp only [fc]; rw [if_neg (by omega), if_neg (by omega)]
      simp only [h0, zero_mul, lintegral_zero]; exact zero_le
    have hcnt : (k + 1 - j : ℕ) = (k + 1 - (j + 1) : ℕ) + 1 := by omega
    set B : ℝ≥0∞ := (k + 1 - (j + 1) : ℕ) * c with hB
    have e1 : W j q = ENNReal.ofReal (Real.exp (t * q.1.p)) + (c + B) := by
      simp only [W]; rw [hcnt, Nat.cast_add, Nat.cast_one, hB]; ring
    have e2 : ∀ z, W (j + 1) (C.nx j q z) = ENNReal.ofReal (Real.exp (t * (q.1.p / 2 + e.Nf (C.Vs j) z.1))) + B := fun z => by
      simp only [W]
      rw [show (C.nx j q z).1.p = q.1.p / 2 + e.Nf (C.Vs j) z.1 from Par.next_p _ _ _]
    rw [e1]
    simp only [e2]
    have mg : Measurable fun z : e.Z => ENNReal.ofReal (Real.exp (t * (q.1.p / 2 + e.Nf (C.Vs j) z.1))) + B :=
      (((mN.const_add _).const_mul t).exp.ennreal_ofReal).add_const _
    by_cases hj2 : j < k
    · have b1 : ∫⁻ z, ENNReal.ofReal (Real.exp (t * e.Nf (C.Vs j) z.1)) ∂e.nuT ≤ ENNReal.ofReal (M' (t + 2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (N.int t ht0) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (N.exp t ht0)
      have b2 := prof_step (p := q.1.p) b1 B
      have b3 : ∫⁻ z, fc j q z * (ENNReal.ofReal (Real.exp (t * (q.1.p / 2 + e.Nf (C.Vs j) z.1))) + B) ∂e.nu =
          ∫⁻ z, (ENNReal.ofReal (Real.exp (t * (q.1.p / 2 + e.Nf (C.Vs j) z.1))) + B) ∂e.nuT := by
        rw [Env.nuT, lintegral_withDensity_eq_lintegral_mul _ e.measurable_wt.ennreal_ofReal mg]
        refine lintegral_congr fun z => ?_
        simp only [fc, if_pos hj2, Pi.mul_apply]
      rw [b3]
      exact b2.trans (add_le_add le_rfl (add_le_add le_self_add le_rfl))
    · have b1 : ∫⁻ z, ENNReal.ofReal (Real.exp (t * e.Nf (C.Vs j) z.1)) ∂e.nu ≤ ENNReal.ofReal (M' t) := by
        rw [e.lint_nu (((e.measurable_Nf (C.Vs j)).const_mul t).exp.ennreal_ofReal)]
        exact O.mom t ht0 _ (O.Vs j)
      have b2 := prof_step (p := q.1.p) b1 B
      have hjk : j = k := by omega
      simp only [fc, if_neg hj2, if_pos hjk, one_mul]
      exact b2.trans (add_le_add le_rfl (add_le_add le_add_self le_rfl))
  · obtain ⟨h1, h2⟩ := hx
    change 1 ≤ ENNReal.ofReal (Real.exp (-(2 * e.T * k) + 2 * b' - 2 * q.1.x - A * β)) *
      ((∏ j ∈ Finset.range (k + 1), fc j (C.orb q (e.zz x) j) (e.zz x j)) * W (k + 1) (C.orb q (e.zz x) (k + 1)))
    rw [Finset.prod_range_succ]
    have h3 : ∏ j ∈ Finset.range k, fc j (C.orb q (e.zz x) j) (e.zz x j) = ENNReal.ofReal (∏ j ∈ Finset.range k, e.wt (e.zz x j)) := by
      rw [ENNReal.ofReal_prod_of_nonneg (f := fun j => e.wt (e.zz x j)) fun j _ => (Real.exp_pos _).le]
      exact Finset.prod_congr rfl fun j hj => if_pos (Finset.mem_range.1 hj)
    have h4 : fc k (C.orb q (e.zz x) k) (e.zz x k) = 1 := by simp [fc]
    rw [h3, h4, mul_one, prod_wt C q]
    simp only [W, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_)
    have h5 : A * β ≤ A * (C₂ * (C.orb q (e.zz x) (k + 1)).1.p) := mul_le_mul_of_nonneg_left h2 hA
    rw [ht]; linarith

end Ch
end CriticalFK.P348
