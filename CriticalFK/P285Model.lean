import CriticalFK.P285Poisson
import CriticalFK.P285Real

/-! P285, 8: beads as functions of (Lebesgue point, sample): all parameters on one probability space, and the limit along a
subsequence. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P285

theorem continuous_mv (c l : ℝ) : Continuous fun p : Par => ((p.1, (p.2.1 + c, l * p.2.2)) : Par) := by fun_prop

/-- Scaling of the coordinates: all lengths times `l`, field plus `k log l`. -/
def act (k l : ℝ) (y : Pt) : Pt := (y.1.comp ⟨_, continuous_mv (k * Real.log l) l⟩, (l * y.2.1, l * y.2.2))

theorem act_apply (k l : ℝ) (y : Pt) (p s R : ℝ) : (act k l y).1 (p, (s, R)) = y.1 (p, (s + k * Real.log l, l * R)) := rfl

theorem pr_act (k l : ℝ) (y : Pt) (s : Side) : pr s (act k l y).2 = l * pr s y.2 := by cases s <;> rfl

/-- `act` with the shift as a free parameter. -/
def act' (q : (ℝ × ℝ) × Pt) : Pt := (q.2.1.comp ⟨_, continuous_mv q.1.1 q.1.2⟩, (q.1.2 * q.2.2.1, q.1.2 * q.2.2.2))

theorem continuous_act' : Continuous act' := by
  have h1 : Continuous fun q : (ℝ × ℝ) × Par => ((q.2.1, (q.2.2.1 + q.1.1, q.1.2 * q.2.2.2)) : Par) := by fun_prop
  have h2 : Continuous fun q : ℝ × ℝ => (⟨_, continuous_mv q.1 q.2⟩ : C(Par, Par)) :=
    (ContinuousMap.curry ⟨_, h1⟩).continuous
  have h3 : Continuous fun q : (ℝ × ℝ) × Pt => (q.2.1.comp ⟨_, continuous_mv q.1.1 q.1.2⟩ : C(Par, ℝ)) :=
    ContinuousMap.continuous_comp'.comp ((h2.comp continuous_fst).prodMk continuous_snd.fst)
  exact h3.prodMk ((continuous_fst.snd.mul continuous_snd.snd.fst).prodMk (continuous_fst.snd.mul continuous_snd.snd.snd))

variable {Ω : Type} [MeasurableSpace Ω]

/-- The bead at the point `(v, ω)`. -/
def bd (k M b : ℝ) (ξ : Ω → Pt) (z : ℝ × Ω) : Pt := act k (size M b z.1) (ξ z.2)

theorem measurable_bd (k M b : ℝ) {ξ : Ω → Pt} (h : Measurable ξ) : Measurable (bd k M b ξ) := by
  have h1 : Measurable fun z : ℝ × Ω => size M b z.1 := (measurable_size M b).comp measurable_fst
  exact continuous_act'.measurable.comp (((h1.log.const_mul k).prodMk h1).prodMk (h.comp measurable_snd))

/-- The test vanishes on beads with perimeter below `cut`, in every scale. -/
def Van (cut : ℝ) (y : Pt) : Prop := ∀ p s R : ℝ, 0 < R → (y.2.1 + y.2.2) * R < cut → y.1 (p, (s, R)) = 0

theorem Van.act {cut : ℝ} {y : Pt} (h : Van cut y) (k : ℝ) {l : ℝ} (hl : 0 < l) : Van cut (act k l y) := by
  intro p s R hR hle
  rw [act_apply]
  refine h _ _ _ (mul_pos hl hR) (lt_of_eq_of_lt ?_ hle)
  show _ = (l * y.2.1 + l * y.2.2) * R
  ring

theorem measurableSet_van (cut : ℝ) : MeasurableSet {y : Pt | Van cut y} := by
  have e : {y : Pt | Van cut y} = ⋂ (p : ℝ) (s : ℝ) (R : ℝ) (_ : 0 < R),
      ({y | cut ≤ (y.2.1 + y.2.2) * R} ∪ {y | y.1 (p, (s, R)) = 0}) := by
    ext y
    simp only [mem_iInter, mem_union, mem_ofPred_eq, Van]
    refine forall_congr' fun p => forall_congr' fun s => forall_congr' fun R => forall_congr' fun _ => ?_
    rw [← not_lt, imp_iff_not_or]
  rw [e]
  refine IsClosed.measurableSet (isClosed_iInter fun p => isClosed_iInter fun s => isClosed_iInter fun R => isClosed_iInter fun _ => ?_)
  refine (isClosed_le continuous_const (by fun_prop)).union (isClosed_eq ?_ continuous_const)
  exact (ContinuousEval.continuous_eval : Continuous fun q : C(Par, ℝ) × Par => q.1 q.2).comp
    (continuous_fst.prodMk continuous_const)

/-- What is true for almost every sample of a bead with length 1 on the bank `s`. -/
def Fine (cut : ℝ) (s : Side) (y : Pt) : Prop := pr s y.2 = 1 ∧ 0 < pr s.opp y.2 ∧ Van cut y

theorem pr_add (s : Side) (q : ℝ × ℝ) : pr s q + pr s.opp q = q.1 + q.2 := by
  cases s
  · rfl
  · exact add_comm _ _

theorem two_sides (s t : Side) : t = s ∨ t = s.opp := by cases s <;> cases t <;> simp [Side.opp]

/-- Lengths of the list `im`. -/
def cut1 (θ : ℝ × Ω → Pt) (r : ℕ → Option (ℝ × (ℝ × Ω))) : ℕ → Option (ℝ × Pt) := im (Prod.map id θ) r

theorem ln_cut1 (e : Side) (θ : ℝ × Ω → Pt) (o : Option (ℝ × (ℝ × Ω))) :
    ln e (o.map (Prod.map id θ)) = o.elim 0 fun p => if p.1 ≤ 1 then pr e (θ p.2).2 else 0 := by cases o <;> rfl

theorem te_cut1 (θ : ℝ × Ω → Pt) (o : Option (ℝ × (ℝ × Ω))) :
    te (o.map (Prod.map id θ)) = o.elim 0 fun p => if p.1 ≤ 1 then (θ p.2).1 else 0 := by cases o <;> rfl

theorem lb_cut1 (θ : ℝ × Ω → Pt) (o : Option (ℝ × (ℝ × Ω))) : lb (o.map (Prod.map id θ)) = o.elim 0 Prod.fst := by
  cases o <;> rfl

/-- The cut off length of a bead. -/
def hh (e : Side) (θ : ℝ × Ω → Pt) (z : ℝ × Ω) : ℝ := min (pr e (θ z).2) 1

theorem measurable_hh (e : Side) {θ : ℝ × Ω → Pt} (h : Measurable θ) : Measurable (hh e θ) :=
  ((continuous_pr e).measurable.comp h.snd).min measurable_const

theorem dst_cut1 (e : Side) (θ θ' : ℝ × Ω → Pt) (r : ℕ → Option (ℝ × (ℝ × Ω))) :
    dst (fun m => min (ln e (cut1 θ r m)) 1) (fun m => min (ln e (cut1 θ' r m)) 1) =
      ∑' m, (r m).elim 0 fun p => if p.1 ≤ 1 then ENNReal.ofReal |hh e θ p.2 - hh e θ' p.2| else 0 := by
  unfold dst cut1 im
  refine tsum_congr fun m => ?_
  simp only [ln_cut1]
  cases r m with
  | none => simp
  | some p => by_cases h : p.1 ≤ 1 <;> simp [h, hh]

theorem tot_cut1 (e : Side) (θ : ℝ × Ω → Pt) (r : ℕ → Option (ℝ × (ℝ × Ω))) :
    tot (fun m => min (ln e (cut1 θ r m)) 1) =
      ∑' m, (r m).elim 0 fun p => if p.1 ≤ 1 then ENNReal.ofReal (hh e θ p.2) else 0 := by
  unfold tot cut1 im
  refine tsum_congr fun m => ?_
  simp only [ln_cut1]
  cases r m with
  | none => simp
  | some p => by_cases h : p.1 ≤ 1 <;> simp [h, hh]

variable [Inhabited Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The cut off lengths converge in `ℓ¹` for almost every sample, along a subsequence. -/
theorem subseq_lengths {θ : ℕ → ℝ × Ω → Pt} {θ₀ : ℝ × Ω → Pt} (hm : ∀ n, Measurable (θ n)) (hm₀ : Measurable θ₀)
    (hp : ∀ᵐ z ∂lam P, Tendsto (fun n => θ n z) atTop (𝓝 (θ₀ z)))
    (nn : ∀ n e, ∀ᵐ z ∂lam P, 0 ≤ pr e (θ n z).2) (nn₀ : ∀ e, ∀ᵐ z ∂lam P, 0 ≤ pr e (θ₀ z).2)
    (hi : ∀ e, Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (hh e (θ n) z) ∂lam P) atTop (𝓝 (∫⁻ z, ENNReal.ofReal (hh e θ₀ z) ∂lam P)))
    (hf : ∀ e, ∫⁻ z, ENNReal.ofReal (hh e θ₀ z) ∂lam P ≠ ⊤) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ r ∂poissonSeq (drv P), ∀ e,
      Tendsto (fun i => dst (fun m => min (ln e (cut1 (θ (ns i)) r m)) 1) fun m => min (ln e (cut1 θ₀ r m)) 1) atTop (𝓝 0) ∧
      tot (fun m => min (ln e (cut1 θ₀ r m)) 1) ≠ ⊤ := by
  have mF : ∀ n e, Measurable fun z => ENNReal.ofReal |hh e (θ n) z - hh e θ₀ z| := fun n e =>
    (((measurable_hh e (hm n)).sub (measurable_hh e hm₀)).abs).ennreal_ofReal
  have mE : ∀ F : ℝ × Ω → ℝ≥0∞, Measurable F → Measurable fun r : ℕ → Option (ℝ × (ℝ × Ω)) =>
      ∑' m, (r m).elim 0 (fun p : ℝ × (ℝ × Ω) => if p.1 ≤ 1 then F p.2 else 0) := fun F hF =>
    Measurable.tsum fun m => (S04J0.measurable_elim 0 (f := fun p : ℝ × (ℝ × Ω) => if p.1 ≤ 1 then F p.2 else 0)
      (Measurable.ite (measurableSet_le measurable_fst measurable_const) (hF.comp measurable_snd) measurable_const)).comp
        (measurable_pi_apply m)
  have h1 : ∀ e, Tendsto (fun n => ∫⁻ z, ENNReal.ofReal |hh e (θ n) z - hh e θ₀ z| ∂lam P) atTop (𝓝 0) := by
    intro e
    refine scheffe (fun n => measurable_hh e (hm n)) (measurable_hh e hm₀) ?_ (fun n => ?_) ?_ (hi e) (hf e)
    · filter_upwards [hp] with z hz
      exact ((((continuous_pr e).comp continuous_snd).tendsto _).comp hz).min tendsto_const_nhds
    · filter_upwards [nn n e] with z hz using le_min hz zero_le_one
    · filter_upwards [nn₀ e] with z hz using le_min hz zero_le_one
  let D : ℕ → (ℕ → Option (ℝ × (ℝ × Ω))) → ℝ≥0∞ := fun n r =>
    dst (fun m => min (ln .left (cut1 (θ n) r m)) 1) (fun m => min (ln .left (cut1 θ₀ r m)) 1) +
      dst (fun m => min (ln .right (cut1 (θ n) r m)) 1) fun m => min (ln .right (cut1 θ₀ r m)) 1
  have mD : ∀ n, Measurable (D n) := fun n => by
    simp only [D, dst_cut1]
    exact (mE _ (mF n .left)).add (mE _ (mF n .right))
  have hD : Tendsto (fun n => ∫⁻ r, D n r ∂poissonSeq (drv P)) atTop (𝓝 0) := by
    have : ∀ n, ∫⁻ r, D n r ∂poissonSeq (drv P) = ∫⁻ z, ENNReal.ofReal |hh .left (θ n) z - hh .left θ₀ z| ∂lam P +
        ∫⁻ z, ENNReal.ofReal |hh .right (θ n) z - hh .right θ₀ z| ∂lam P := fun n => by
      simp only [D, dst_cut1]
      rw [lintegral_add_left (mE _ (mF n .left)), campbell_one P (mF n .left), campbell_one P (mF n .right)]
    simp only [this]
    simpa using (h1 .left).add (h1 .right)
  obtain ⟨ns, hns, h2⟩ := exists_subseq (fun n => (mD n).aemeasurable) hD
  refine ⟨ns, hns, ?_⟩
  have h3 : ∀ e, ∀ᵐ r ∂poissonSeq (drv P), tot (fun m => min (ln e (cut1 θ₀ r m)) 1) ≠ ⊤ := by
    intro e
    have m0 : Measurable fun z => ENNReal.ofReal (hh e θ₀ z) := (measurable_hh e hm₀).ennreal_ofReal
    have h4 := campbell_one P m0
    simp only [tot_cut1]
    exact (ae_lt_top (mE _ m0) (h4 ▸ hf e)).mono fun r hr => hr.ne
  have : Countable Side := Function.Injective.countable (f := fun a : Side => decide (a = .left)) (by
    intro a b h; cases a <;> cases b <;> simp_all)
  filter_upwards [h2, ae_all_iff.2 h3] with r hr h4 e
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => zero_le) fun i => ?_, h4 e⟩
  cases e
  · exact le_self_add
  · exact le_add_self

end CriticalFK.P285
