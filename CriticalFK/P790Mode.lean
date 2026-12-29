import CriticalFK.P605Modes
import MoT.S06P6E

/-! One folded Ornstein--Uhlenbeck mode: the past on `[0,1]` is independent of the
innovation after time `1`, and the innovation has the law `mixMode`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P790
open MoT CriticalFK.P605 MoT.S03F3 MoT.S03F5 MoT.S06P6

abbrev Past1 := C(Icc (0 : ℝ) 1, ℝ)

def pst (b : C(ℝ, ℝ)) : Past1 := ⟨fun t => b t, by fun_prop⟩
def tl (u : ℝ) (b : C(ℝ, ℝ)) : MoT.HalfPath := ⟨fun t => b (u + t), by fun_prop⟩

theorem measurable_pst : Measurable pst :=
  ContinuousMap.measurable_iff_eval.2 fun t => measurable_coord (t : ℝ)
theorem measurable_tl (u : ℝ) : Measurable (tl u) :=
  ContinuousMap.measurable_iff_eval.2 fun t => measurable_coord (u + (t : ℝ))
theorem measurable_foldMode : Measurable foldMode :=
  measurable_pathMap fun t => ((measurable_coord t).add (measurable_coord (-t))).div_const _

theorem exists_pre {A : Set Past1} (hA : MeasurableSet A) :
    ∃ A' : Set (Icc (0 : ℝ) 1 → ℝ), MeasurableSet A' ∧ (fun (w : Past1) t => w t) ⁻¹' A' = A := by
  set m := MeasurableSpace.comap (fun (w : Past1) (t : Icc (0 : ℝ) 1) => w t) MeasurableSpace.pi
  have h : @Measurable Past1 Past1 m ContinuousMap.measurableSpace id :=
    (@ContinuousMap.measurable_iff_eval (Icc (0 : ℝ) 1) ℝ _ _ _ _ _ _ _ _ Past1 m id).2 fun t =>
      (measurable_pi_apply t).comp (comap_measurable _)
  exact h hA

/-- Covariance of two-point combinations of a Gaussian path. -/
theorem cov_comb {μ : Measure C(ℝ, ℝ)} {c : ℝ → ℝ → ℝ} (H : GPath μ c)
    (p q a b s₁ s₂ t₁ t₂ : ℝ) :
    cov[fun Y : C(ℝ, ℝ) => p * Y s₁ + q * Y s₂, fun Y : C(ℝ, ℝ) => a * Y t₁ + b * Y t₂; μ] =
      p * a * c s₁ t₁ + p * b * c s₁ t₂ + q * a * c s₂ t₁ + q * b * c s₂ t₂ := by
  have := H.prob
  have m : ∀ (c u : ℝ), MemLp (fun Y : C(ℝ, ℝ) => c * Y u) 2 μ := fun c u => (H.memLp u).const_mul c
  have h12 : MemLp (fun Y : C(ℝ, ℝ) => a * Y t₁ + b * Y t₂) 2 μ := (m a t₁).add (m b t₂)
  rw [covariance_fun_add_left (m p s₁) (m q s₂) h12, covariance_fun_add_right (m p s₁) (m a t₁) (m b t₂),
    covariance_fun_add_right (m q s₂) (m a t₁) (m b t₂)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, H.cov]
  ring

/-- A path of two-point combinations is a Gaussian path. -/
theorem gpath_comb {μ : Measure C(ℝ, ℝ)} {c c' : ℝ → ℝ → ℝ} (H : GPath μ c)
    {F : C(ℝ, ℝ) → C(ℝ, ℝ)} (hF : Measurable F) (p q s₁ s₂ : ℝ → ℝ)
    (e : ∀ Y t, F Y t = p t * Y (s₁ t) + q t * Y (s₂ t))
    (hc : ∀ s t, p s * p t * c (s₁ s) (s₁ t) + p s * q t * c (s₁ s) (s₂ t) +
      q s * p t * c (s₂ s) (s₁ t) + q s * q t * c (s₂ s) (s₂ t) = c' s t)
    (hcont : Continuous fun p : ℝ × ℝ => c' p.1 p.2)
    (hgrow : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, c' t t ≤ (C * (1 + |t|)) ^ 2) : GPath (μ.map F) c' := by
  have := H.prob
  have i1 : ∀ s, Integrable (fun Y : C(ℝ, ℝ) => Y s) μ := fun s => (H.memLp s).integrable one_le_two
  refine gpath_map hF ?_ (fun t => ?_) (fun s t => ?_) hcont hgrow
  · exact (two_values H.gauss s₁ s₂ p q).congr fun t => Eventually.of_forall fun Y => (e Y t).symm
  · simp only [e]
    rw [integral_add ((i1 _).const_mul _) ((i1 _).const_mul _), integral_const_mul, integral_const_mul,
      H.mean, H.mean]; ring
  · simp only [e]; rw [cov_comb H]; exact hc s t

/-- Covariance of the folded mode. -/
def covF (n : ℕ) (s t : ℝ) : ℝ :=
  1 / n * (Real.exp (-(n * |s - t|)) + Real.exp (-(n * |s + t|)))

theorem inv_le {n : ℕ} (hn : 0 < n) : (1 : ℝ) / n ≤ 1 := by
  rw [div_le_one (Nat.cast_pos.2 hn)]; exact Nat.one_le_cast.2 hn

theorem gpath_fold {n : ℕ} (hn : 0 < n) : GPath ((S03F3.modeLaw 1 n).map foldMode) (covF n) := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
  refine gpath_comb (gpath_mode zero_le_one hn) measurable_foldMode (fun _ => (√2)⁻¹) (fun _ => (√2)⁻¹)
    (fun t => t) (fun t => -t) (fun Y t => ?_) (fun s t => ?_) ?_ ⟨2, zero_le_two, fun t => ?_⟩
  · show (Y t + Y (-t)) / √2 = _
    ring
  · unfold covO covF
    rw [h2, show s - -t = s + t by ring, show -s - t = -(s + t) by ring, show -s - -t = -(s - t) by ring,
      abs_neg, abs_neg]
    ring
  · unfold covF; fun_prop
  · unfold covF
    have h3 : ∀ x : ℝ, Real.exp (-(n * |x|)) ≤ 1 := fun x => by
      rw [Real.exp_le_one_iff]; have := abs_nonneg x; have : (0 : ℝ) ≤ n * |x| := by positivity
      linarith
    have h4 : (0 : ℝ) ≤ 1 / n := by positivity
    calc _ ≤ 1 * ((1 : ℝ) + 1) := by gcongr; exacts [inv_le hn, h3 _, h3 _]
      _ ≤ _ := by nlinarith [abs_nonneg t]

/-- The mode of rate one times `√2`. -/
def dil (b : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => √2 * b t, by fun_prop⟩
theorem measurable_dil : Measurable dil :=
  measurable_pathMap fun t => (measurable_coord t).const_mul _

theorem map_dil {n : ℕ} (hn : 0 < n) : (S03F3.modeLaw 1 n).map dil = S03F3.modeLaw 2 n := by
  have H := gpath_mode (v := 2) zero_le_two hn
  refine (gpath_comb (gpath_mode zero_le_one hn) measurable_dil (fun _ => √2) (fun _ => 0)
    (fun t => t) (fun t => t) (fun Y t => ?_) (fun s t => ?_) H.cont H.grow).ext H
  · show √2 * Y t = _
    ring
  · unfold covO
    rw [Real.mul_self_sqrt zero_le_two]; ring

/-- The innovation after the time `1`. -/
def inn (n : ℕ) (b : C(ℝ, ℝ)) : MoT.HalfPath := startMode n (sh 1 (dil b))
theorem measurable_inn (n : ℕ) : Measurable (inn n) :=
  (measurable_startMode n).comp ((measurable_sh 1).comp measurable_dil)

theorem inn_apply (n : ℕ) (b : C(ℝ, ℝ)) (t : ℝ≥0) :
    inn n b t = √2 * b (1 + t) + -(√2 * Real.exp (-(n * (t : ℝ)))) * b 1 := by
  show √2 * b (t + 1) - Real.exp (-(n * (t : ℝ))) * (√2 * b (0 + 1)) = _
  rw [zero_add, add_comm (t : ℝ) 1]; ring

/-- Symmetric extension of an innovation, on the whole line. -/
def ex (w : MoT.HalfPath) : C(ℝ, ℝ) := 
  ⟨fun t => w (Real.nnabs t), w.continuous.comp (continuous_induced_rng.2 continuous_abs)⟩
theorem measurable_ex : Measurable ex :=
  measurable_pathMap fun _ => ContinuousMap.measurable_eval _
theorem tl_ex (w : MoT.HalfPath) : tl 0 (ex w) = w := by
  ext t; show w (Real.nnabs (0 + t)) = w t
  rw [zero_add]; congr 1; ext; simp

def covI (n : ℕ) (s t : ℝ) : ℝ :=
  2 / n * (Real.exp (-(n * |(|s| - |t|)|)) - Real.exp (-(n * (|s| + |t|))))

theorem covI_grow {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, covI n t t ≤ (C * (1 + |t|)) ^ 2 := by
  refine ⟨2, zero_le_two, fun t => ?_⟩
  unfold covI
  rw [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero]
  have h1 := inv_le hn
  have h2 := (Real.exp_pos (-(n * (|t| + |t|)))).le
  have h4 : (0 : ℝ) ≤ 2 / n := by positivity
  have h5 : (2 : ℝ) / n ≤ 2 := by rw [show (2 : ℝ) / n = 2 * (1 / n) by ring]; linarith
  calc _ ≤ (2 : ℝ) / n * 1 := by gcongr; linarith
    _ ≤ _ := by nlinarith [abs_nonneg t]

theorem gpath_inn {n : ℕ} (hn : 0 < n) :
    GPath (((S03F3.modeLaw 1 n).map foldMode).map (ex ∘ inn n)) (covI n) := by
  refine gpath_comb (gpath_fold hn) (measurable_ex.comp (measurable_inn n)) (fun _ => √2)
    (fun t => -(√2 * Real.exp (-(n * |t|)))) (fun t => 1 + |t|) (fun _ => 1) (fun Y t => ?_)
    (fun s t => ?_) (by unfold covI; fun_prop) (covI_grow hn)
  · show inn n Y (Real.nnabs t) = _
    rw [inn_apply, Real.coe_nnabs]
  · have h2 := Real.mul_self_sqrt (zero_le_two (α := ℝ))
    have hs := abs_nonneg s
    have ht := abs_nonneg t
    unfold covF covI
    rw [show 1 + |s| - (1 + |t|) = |s| - |t| by ring, show (1 : ℝ) + |s| - 1 = |s| by ring,
      show (1 : ℝ) - (1 + |t|) = -|t| by ring, sub_self, abs_zero, abs_neg, abs_abs, abs_abs,
      abs_of_nonneg (show 0 ≤ 1 + |s| + (1 + |t|) by linarith), abs_of_nonneg (show 0 ≤ 1 + |s| + 1 by linarith),
      abs_of_nonneg (show 0 ≤ 1 + (1 + |t|) by linarith), abs_of_nonneg (show (0 : ℝ) ≤ 1 + 1 by norm_num),
      show -((n : ℝ) * (1 + |s| + (1 + |t|))) = -(n * |s|) + -(n * |t|) + -(n * 2) by ring,
      show -((n : ℝ) * (1 + |s| + 1)) = -(n * |s|) + -(n * 2) by ring,
      show -((n : ℝ) * (1 + (1 + |t|))) = -(n * |t|) + -(n * 2) by ring,
      show -((n : ℝ) * (|s| + |t|)) = -(n * |s|) + -(n * |t|) by ring,
      show (1 : ℝ) + 1 = 2 by norm_num, mul_zero, neg_zero, Real.exp_zero]
    simp only [Real.exp_add]
    linear_combination (1 / n * (Real.exp (-(n * |(|s| - |t|)|)) - Real.exp (-(n * |s|)) * Real.exp (-(n * |t|)))) * h2

theorem gpath_mix {n : ℕ} (hn : 0 < n) : GPath ((mixMode n).map ex) (covI n) := by
  have e : (mixMode n).map ex = (S03F3.modeLaw 2 n).map (ex ∘ startMode n) := by
    unfold mixMode; rw [Measure.map_map measurable_ex (measurable_startMode n)]
  rw [e]
  refine gpath_comb (gpath_mode zero_le_two hn) (measurable_ex.comp (measurable_startMode n)) (fun _ => 1)
    (fun t => -(Real.exp (-(n * |t|)))) (fun t => |t|) (fun _ => 0) (fun Y t => ?_)
    (fun s t => ?_) (by unfold covI; fun_prop) (covI_grow hn)
  · show Y (Real.nnabs t : ℝ≥0) - Real.exp (-(n * ((Real.nnabs t : ℝ≥0) : ℝ))) * Y 0 = _
    rw [Real.coe_nnabs]; ring
  · unfold covO covI
    rw [sub_zero, zero_sub, abs_neg, sub_self, abs_abs, abs_abs, abs_zero, mul_zero, neg_zero, Real.exp_zero,
      show -((n : ℝ) * (|s| + |t|)) = -(n * |s|) + -(n * |t|) by ring, Real.exp_add]
    ring

theorem map_inn {n : ℕ} (hn : 0 < n) :
    ((S03F3.modeLaw 1 n).map foldMode).map (inn n) = mixMode n := by
  have h := (gpath_inn hn).ext (gpath_mix hn)
  have h1 := congrArg (Measure.map (tl 0)) h
  rw [Measure.map_map (measurable_tl 0) (measurable_ex.comp (measurable_inn n)),
    Measure.map_map (measurable_tl 0) measurable_ex] at h1
  have e1 : tl 0 ∘ ex ∘ inn n = inn n := funext fun b => tl_ex _
  have e2 : tl 0 ∘ ex = id := funext tl_ex
  rwa [e1, e2, Measure.map_id] at h1

/-- **The past and the innovation are independent.** -/
theorem past_inn {n : ℕ} (hn : 0 < n) :
    ((S03F3.modeLaw 1 n).map foldMode).map (fun b => (pst b, inn n b)) =
      (((S03F3.modeLaw 1 n).map foldMode).map pst).prod (mixMode n) := by
  have H := gpath_fold hn
  have := H.prob
  set μ := (S03F3.modeLaw 1 n).map foldMode with hμ
  have hj : IsGaussianProcess (Sum.elim (fun (s : Icc (0 : ℝ) 1) (Y : C(ℝ, ℝ)) => 1 * Y s + 0 * Y s)
      fun (t : ℝ≥0) (Y : C(ℝ, ℝ)) => √2 * Y (1 + t) + -(√2 * Real.exp (-(n * (t : ℝ)))) * Y 1) μ := by
    have h := two_values H.gauss (T := Icc (0 : ℝ) 1 ⊕ ℝ≥0) (Sum.elim (fun s => s) fun t => 1 + t)
      (Sum.elim (fun s => s) fun _ => 1)
      (Sum.elim (fun _ => 1) fun _ => √2) (Sum.elim (fun _ => 0) fun t => -(√2 * Real.exp (-(n * (t : ℝ)))))
    refine h.congr fun i => Eventually.of_forall fun Y => ?_
    cases i <;> rfl
  have hi := hj.indepFun_of_covariance_eq_zero
    (fun _ => (((measurable_coord _).const_mul _).add ((measurable_coord _).const_mul _)).aemeasurable)
    (fun t => (((measurable_coord _).const_mul _).add ((measurable_coord _).const_mul _)).aemeasurable)
    fun s t => by
      rw [cov_comb H]
      unfold covF
      have h0 := s.2.1
      have h1 := s.2.2
      have ht := t.coe_nonneg
      rw [abs_of_nonpos (show (s : ℝ) - (1 + t) ≤ 0 by linarith), abs_of_nonneg (show 0 ≤ (s : ℝ) + (1 + t) by linarith),
        abs_of_nonpos (show (s : ℝ) - 1 ≤ 0 by linarith), abs_of_nonneg (show 0 ≤ (s : ℝ) + 1 by linarith),
        show -((n : ℝ) * -((s : ℝ) - (1 + t))) = -(n * (t : ℝ)) + -(n * -((s : ℝ) - 1)) by ring,
        show -((n : ℝ) * ((s : ℝ) + (1 + t))) = -(n * (t : ℝ)) + -(n * ((s : ℝ) + 1)) by ring, Real.exp_add, Real.exp_add]
      ring
  rw [← map_inn hn]
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  obtain ⟨A', hA', rfl⟩ := exists_pre hA
  obtain ⟨B', hB', rfl⟩ := S04B2.exists_preimage hB
  have h1 := hi.measure_inter_preimage_eq_mul A' B' hA' hB'
  have e1 : (fun (Y : C(ℝ, ℝ)) (s : Icc (0 : ℝ) 1) => 1 * Y s + 0 * Y s) ⁻¹' A' =
      pst ⁻¹' ((fun (w : Past1) t => w t) ⁻¹' A') := by
    ext Y
    show (fun s : Icc (0 : ℝ) 1 => 1 * Y s + 0 * Y s) ∈ A' ↔ (fun s : Icc (0 : ℝ) 1 => Y s) ∈ A'
    simp only [one_mul, zero_mul, add_zero]
  have e2 : (fun (Y : C(ℝ, ℝ)) (t : ℝ≥0) => √2 * Y (1 + t) + -(√2 * Real.exp (-(n * (t : ℝ)))) * Y 1) ⁻¹' B' =
      inn n ⁻¹' ((fun (w : MoT.HalfPath) (t : ℝ≥0) => w t) ⁻¹' B') := by
    ext Y
    show _ ↔ (fun t : ℝ≥0 => inn n Y t) ∈ B'
    rw [funext (inn_apply n Y)]; rfl
  rw [e1, e2] at h1
  rw [Measure.map_apply (measurable_pst.prodMk (measurable_inn n)) (hA.prod hB),
    Measure.map_apply measurable_pst hA, Measure.map_apply (measurable_inn n) hB]
  exact h1

end CriticalFK.P790
