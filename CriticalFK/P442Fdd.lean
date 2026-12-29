import CriticalFK.P442Cauchy

/-! Finite-dimensional densities of the raw Cauchy pair. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical BigOperators
namespace CriticalFK.P442
open F04

/-- Joint density at the times `σ 0 < … < σ r`. -/
def fdens {r : ℕ} (σ : Fin (r + 1) → ℝ≥0) (y : Fin (r + 1) → ℝ × ℝ) : ℝ≥0∞ :=
  rho (σ 0) (y 0) * ∏ i : Fin r, rho ((σ i.succ : ℝ) - σ i.castSucc) (y i.succ - y i.castSucc)

lemma measurable_fdens {r : ℕ} {σ : Fin (r + 1) → ℝ≥0} (hσ : StrictMono σ) (h0 : 0 < σ 0) :
    Measurable (fdens σ) := by
  refine ((measurable_rho (NNReal.coe_pos.2 h0)).comp (measurable_pi_apply 0)).mul
    (Finset.measurable_prod _ fun i _ => ?_)
  have h : (0 : ℝ) < (σ i.succ : ℝ) - σ i.castSucc :=
    sub_pos.2 (NNReal.coe_lt_coe.2 (hσ (Fin.castSucc_lt_succ)))
  exact (measurable_rho h).comp ((measurable_pi_apply _).sub (measurable_pi_apply _))

lemma fdens_snoc {r : ℕ} (σ : Fin (r + 2) → ℝ≥0) (y : Fin (r + 1) → ℝ × ℝ) (x : ℝ × ℝ) :
    fdens σ (Fin.snoc y x : Fin (r + 2) → ℝ × ℝ) = fdens (fun i => σ i.castSucc) y *
      rho ((σ (Fin.last (r + 1)) : ℝ) - σ (Fin.last r).castSucc) (x - y (Fin.last r)) := by
  unfold fdens
  rw [Fin.prod_univ_castSucc, ← mul_assoc]
  have h0 : (Fin.snoc y x : Fin (r + 2) → ℝ × ℝ) 0 = y 0 := by
    rw [← Fin.castSucc_zero]; exact Fin.snoc_castSucc (α := fun _ => ℝ × ℝ) x y 0
  have h1 : ∀ i : Fin (r + 1), (Fin.snoc y x : Fin (r + 2) → ℝ × ℝ) i.castSucc = y i :=
    fun i => Fin.snoc_castSucc (α := fun _ => ℝ × ℝ) x y i
  have h2 : (Fin.snoc y x : Fin (r + 2) → ℝ × ℝ) (Fin.last (r + 1)) = x :=
    Fin.snoc_last (α := fun _ => ℝ × ℝ) x y
  simp only [Fin.succ_castSucc, Fin.succ_last, h0, h1, h2, Fin.castSucc_zero]

lemma measurable_snoc {r : ℕ} : Measurable (fun p : (Fin (r + 1) → ℝ × ℝ) × (ℝ × ℝ) =>
    (Fin.snoc p.1 p.2 : Fin (r + 2) → ℝ × ℝ)) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

lemma lintegral_snoc {r : ℕ} {g : (Fin (r + 2) → ℝ × ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y = ∫⁻ y : Fin (r + 1) → ℝ × ℝ, (∫⁻ x : ℝ × ℝ, g (Fin.snoc y x)) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 2) => ℝ × ℝ)
    (Fin.last (r + 1))).symm
  rw [← h.lintegral_comp hg]
  have e : ∀ p : (ℝ × ℝ) × (Fin (r + 1) → ℝ × ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) => ℝ × ℝ) (Fin.last (r + 1))).symm p =
        (Fin.snoc p.2 p.1 : Fin (r + 2) → ℝ × ℝ) := by
    intro p
    exact Fin.insertNth_last' p.1 p.2
  have hm : Measurable (fun p : (ℝ × ℝ) × (Fin (r + 1) → ℝ × ℝ) =>
      g (Fin.snoc p.2 p.1 : Fin (r + 2) → ℝ × ℝ)) := (hg.comp measurable_snoc).comp measurable_swap
  refine (lintegral_congr fun p => congrArg g (e p)).trans ?_
  exact lintegral_prod_symm _ hm.aemeasurable

lemma measurable_pick {n : ℕ} {s : ℝ≥0} {τ : Fin n → ℝ≥0} (h : ∀ i, τ i ∈ Iic s) :
    Measurable (fun (p : (Iic s → ℝ × ℝ) × (ℝ × ℝ)) (i : Fin n) => p.1 ⟨τ i, h i⟩) :=
  Measurable.of_eval fun i =>
    (measurable_pi_apply (⟨τ i, h i⟩ : Iic s)).comp measurable_fst

lemma fdens_step {r : ℕ} (σ : Fin (r + 2) → ℝ≥0) {b : ℝ} (hb : 0 < b)
    (eb : (σ (Fin.last (r + 1)) : ℝ) - σ (Fin.last r).castSucc = b)
    {F : (Fin (r + 2) → ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) (y : Fin (r + 1) → ℝ × ℝ) :
    fdens (fun i => σ i.castSucc) y * (∫⁻ x : ℝ × ℝ, rho b (x - y (Fin.last r)) * F (Fin.snoc y x)) =
      ∫⁻ x : ℝ × ℝ, fdens σ (Fin.snoc y x) * F (Fin.snoc y x) := by
  have h1 : Measurable (fun x : ℝ × ℝ => (Fin.snoc y x : Fin (r + 2) → ℝ × ℝ)) :=
    measurable_snoc.comp (measurable_prodMk_left (x := y))
  have h2 : Measurable (fun x : ℝ × ℝ => rho b (x - y (Fin.last r))) :=
    (measurable_rho hb).comp (measurable_id.sub measurable_const)
  have h3 : Measurable (fun x : ℝ × ℝ => F (Fin.snoc y x)) := hF.comp h1
  have h4 : Measurable (fun x : ℝ × ℝ => rho b (x - y (Fin.last r)) * F (Fin.snoc y x)) := h2.mul h3
  rw [← lintegral_const_mul _ h4]
  refine lintegral_congr fun x => ?_
  rw [fdens_snoc, eb]
  exact (mul_assoc _ _ _).symm

/-- Joint law of the raw pair at finitely many positive times. -/
theorem fdd (r : ℕ) (σ : Fin (r + 1) → ℝ≥0) (hσ : StrictMono σ) (h0 : 0 < σ 0)
    {F : (Fin (r + 1) → ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (fun i => w.val (σ i)) ∂PL = ∫⁻ y, fdens σ y * F y := by
  induction r with
  | zero =>
    have hc : Measurable (fun (x : ℝ × ℝ) (_ : Fin 1) => x) :=
      Measurable.of_eval fun _ => measurable_id
    have h := marginal h0 (hF.comp hc)
    have e0 : ∀ i : Fin (0 + 1), i = 0 := fun i => Fin.ext (by omega)
    have e : ∀ w : X, (fun i => w.val (σ i)) = fun _ : Fin 1 => w.val (σ 0) := by
      intro w; funext i; rw [e0 i]
    simp_rw [e]
    refine h.trans ?_
    have hm : Measurable (fun x : ℝ × ℝ => rho (σ 0) x * F (fun _ => x)) :=
      (measurable_rho (NNReal.coe_pos.2 h0)).mul (hF.comp hc)
    refine ((volume_preserving_funUnique (Fin 1) (ℝ × ℝ)).lintegral_comp hm).symm.trans ?_
    refine lintegral_congr fun y => ?_
    have e2 : (fun _ : Fin 1 => y 0) = y := by
      funext i; rw [e0 i]
    simp only [fdens, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    change rho (σ 0) (y 0) * F (fun _ => y 0) = _
    rw [e2]
  | succ r ih =>
    set s := σ (Fin.last r).castSucc with hs
    obtain ⟨b, hb, hsb⟩ : ∃ b : ℝ≥0, 0 < b ∧ σ (Fin.last (r + 1)) = s + b := by
      have hlt : s < σ (Fin.last (r + 1)) := hσ (Fin.castSucc_lt_last _)
      exact ⟨σ (Fin.last (r + 1)) - s, tsub_pos_of_lt hlt, (add_tsub_cancel_of_le hlt.le).symm⟩
    have hb' : (0 : ℝ) < b := hb
    have eb : (σ (Fin.last (r + 1)) : ℝ) - s = b := by rw [hsb]; push_cast; ring
    have hle : ∀ i : Fin (r + 1), σ i.castSucc ∈ Iic s := by
      intro i
      have h1 : i.castSucc ≤ (Fin.last r).castSucc := Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)
      exact hσ.monotone h1
    have hH : Measurable (fun p : (Iic s → ℝ × ℝ) × (ℝ × ℝ) =>
        F (Fin.snoc (fun i : Fin (r + 1) => p.1 ⟨σ i.castSucc, hle i⟩) p.2)) :=
      hF.comp (measurable_snoc.comp ((measurable_pick hle).prodMk measurable_snd))
    have hF' : Measurable (fun p : (Fin (r + 1) → ℝ × ℝ) × (ℝ × ℝ) =>
        rho b (p.2 - p.1 (Fin.last r)) * F (Fin.snoc p.1 p.2)) :=
      ((measurable_rho hb').comp (measurable_snd.sub
        ((measurable_pi_apply _).comp measurable_fst))).mul (hF.comp measurable_snoc)
    have e1 : ∀ w : X, (fun i => w.val (σ i)) =
        (Fin.snoc (fun i : Fin (r + 1) => w.val (σ i.castSucc)) (w.val (s + b)) :
          Fin (r + 2) → ℝ × ℝ) := by
      intro w
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, hsb]
      · rw [Fin.snoc_castSucc]
    calc ∫⁻ w, F (fun i => w.val (σ i)) ∂PL
        = ∫⁻ w, F (Fin.snoc (fun i : Fin (r + 1) => w.val (σ i.castSucc)) (w.val (s + b))) ∂PL :=
          lintegral_congr fun w => congrArg F (e1 w)
      _ = ∫⁻ w, (∫⁻ x, rho b (x - w.val s) *
            F (Fin.snoc (fun i : Fin (r + 1) => w.val (σ i.castSucc)) x)) ∂PL := markov s hb hH
      _ = ∫⁻ y, fdens (fun i => σ i.castSucc) y *
            ∫⁻ x, rho b (x - y (Fin.last r)) * F (Fin.snoc y x) :=
          ih (fun i => σ i.castSucc) (fun i j h => hσ (Fin.castSucc_lt_castSucc_iff.2 h)) h0
            hF'.lintegral_prod_right'
      _ = ∫⁻ y, fdens σ y * F y := by
          refine Eq.trans (lintegral_congr fun y => ?_)
            (lintegral_snoc (g := fun y => fdens σ y * F y) ((measurable_fdens hσ h0).mul hF)).symm
          exact fdens_step σ hb' (by rw [← hs]; exact eb) hF y

end CriticalFK.P442
