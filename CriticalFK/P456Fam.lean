import CriticalFK.P456IndB

/-! # P456. The nested family of the bridge has the kernels `Q` and `B` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (Masses IsChainKernel IsBeadKernel IsBridge IsCauchySide bridgeLaw Nest LChain Family)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {μ : Measure SP} {M : ℝ × ℝ → Measure SP} {Q B : ℝ × ℝ → Measure Ch}

/-! ## Monotone limits -/

lemma prod_iSup {ι : Type} (S : Finset ι) {f : ι → ℕ → ℝ≥0∞} (hf : ∀ i, Monotone (f i)) : ∏ i ∈ S, ⨆ m, f i m = ⨆ m, ∏ i ∈ S, f i m := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    rw [ih, ENNReal.iSup_mul]
    refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun m => ?_)
    · rw [ENNReal.mul_iSup]
      refine iSup_le fun j => le_iSup_of_le (max i j) ?_
      exact mul_le_mul' (hf a (le_max_left i j)) (Finset.prod_le_prod' fun k _ => hf k (le_max_right i j))
    · exact le_iSup_of_le m (mul_le_mul_right (le_iSup (fun m => ∏ i ∈ S, f i m) m) _)

/-- Bounded approximation. -/
def mk1 (k : ℕ) (a : ℝ≥0∞) : ℝ≥0∞ := min a ((k + 1 : ℕ) : ℝ≥0∞)
lemma mk1_mono (a : ℝ≥0∞) : Monotone fun k => mk1 k a := fun j k h => min_le_min_left a (by exact_mod_cast Nat.succ_le_succ h)
lemma mk1_iSup (a : ℝ≥0∞) : ⨆ k, mk1 k a = a := by
  refine le_antisymm (iSup_le fun k => min_le_left _ _) (le_of_forall_lt fun b hb => ?_)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne_top
  refine lt_of_lt_of_le (lt_min hb (hn.trans_le ?_)) (le_iSup (fun k => mk1 k a) n)
  exact_mod_cast n.le_succ
lemma meas_mk1 (k : ℕ) : Measurable (mk1 k) := measurable_id.min measurable_const
lemma mk1_mul (k : ℕ) (a : ℝ≥0∞) : ((k + 1 : ℕ) : ℝ≥0∞) * (((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * a) = a := by
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast k.succ_ne_zero) (ENNReal.natCast_ne_top _), one_mul]
lemma mk1_le (k : ℕ) (a : ℝ≥0∞) : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * mk1 k a ≤ 1 := by
  calc _ ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((k + 1 : ℕ) : ℝ≥0∞) := by gcongr; exact min_le_right _ _
    _ = 1 := ENNReal.inv_mul_cancel (by exact_mod_cast k.succ_ne_zero) (ENNReal.natCast_ne_top _)

lemma lim_side {β : Measure E} {G : E → ℝ≥0∞} (hG : Measurable G) (S : Finset (List ℕ)) {g : ℕ → List ℕ → E → ℝ≥0∞} (mg : ∀ k σ, Measurable (g k σ))
    (mono : ∀ σ e, Monotone fun k => g k σ e) : ∫⁻ e, G e * ∏ σ ∈ S, (⨆ k, g k σ e) ∂β = ⨆ k, ∫⁻ e, G e * ∏ σ ∈ S, g k σ e ∂β := by
  have e1 : ∀ e, G e * ∏ σ ∈ S, (⨆ k, g k σ e) = ⨆ k, G e * ∏ σ ∈ S, g k σ e := fun e => by
    rw [prod_iSup S (f := fun σ k => g k σ e) (fun σ => mono σ e), ENNReal.mul_iSup]
  rw [lintegral_congr e1]
  exact lintegral_iSup (fun k => hG.mul (Finset.measurable_prod _ fun σ _ => mg k σ)) fun j k h e =>
    mul_le_mul_right (Finset.prod_le_prod' fun σ _ => mono σ e h) _

lemma elim_iSup {Y : Type} (o : Option Y) (g : ℕ → Y → ℝ≥0∞) : o.elim 1 (fun y => ⨆ k, g k y) = ⨆ k, o.elim 1 (g k) := by
  cases o
  · exact (ciSup_const (ι := ℕ)).symm
  · rfl
lemma elim_mono {Y : Type} (o : Option Y) {g : ℕ → Y → ℝ≥0∞} (h : ∀ y, Monotone fun k => g k y) : Monotone fun k => o.elim 1 (g k) := by
  cases o
  · exact monotone_const
  · exact h _

section
variable (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M) (hQ : IsChainKernel n1 n3 Q)
  (hB : IsBeadKernel n3 B)
include h1 h2 hμ hm hb hQ hB

/-- The mean of a function of the order of the chain inside a bead. -/
lemma Kh_B (b : Bool) {f : Ch → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ x, f x ≤ 1) :
    Kh n1 n3 c M (fun y => f (mk' (rw' b y))) =ᵐ[rh n3] fun p => ∫⁻ x, f x ∂B p := by
  have mh : Measurable fun y : E => f (mk' (rw' b y)) := hf.comp (meas_mk'.comp (meas_rw b))
  refine Kh_ae_of hm hb mh (fun y => hf1 _) ((Measure.measurable_lintegral hf).comp hB.meas) fun G hG => ?_
  rw [← bead_law h1 h2 hμ hm hb hQ hB b hG hf]
  refine lintegral_congr_ae ((ae_GP h1 h2 hμ hm hb).mono fun y hy => ?_)
  have e1 : mk' (rw' b y) = mk' (Lb b y) := mk_dec hy.ge hy.dis b
  dsimp only
  rw [e1]

omit h1 h2 hμ hm hb hQ hB in
lemma meas_row (σ : List ℕ) : Measurable fun e : E => (Nn e).row σ := measurable_pi_iff.2 fun k => meas_Nn (k :: σ)

omit h1 h2 hμ hm hb hQ hB in
lemma meas_c1 {f : Ch → ℝ≥0∞} (hf : Measurable f) (σ : List ℕ) : Measurable fun e : E => (Nn e σ).elim 1 fun _ => f (mk' ((Nn e).row σ)) :=
  measurable_elim (meas_Nn σ) measurable_const (f := fun (e : E) _ => f (mk' ((Nn e).row σ))) ((hf.comp (meas_mk'.comp (meas_row σ))).comp measurable_fst)

omit h1 h2 hμ hm hb hQ in
lemma meas_c2 {f : Ch → ℝ≥0∞} (hf : Measurable f) (σ : List ℕ) : Measurable fun e : E => (Nn e σ).elim 1 fun p => ∫⁻ x, f x ∂B p.2 :=
  measurable_elim (meas_Nn σ) measurable_const (f := fun (_ : E) p => ∫⁻ x, f x ∂B p.2)
    (((Measure.measurable_lintegral hf).comp hB.meas).comp (by fun_prop : Measurable fun q : E × X3 => q.2.2))

/-- The step for functions which are at most 1. -/
lemma step_one (n : ℕ) {S : Finset (List ℕ)} (hS : ∀ σ ∈ S, σ.length = n + 1) {f : List ℕ → Ch → ℝ≥0∞} (hf : ∀ σ, Measurable (f σ)) (hf1 : ∀ σ x, f σ x ≤ 1)
    {G : (ℝ × ℝ) × Nest → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ e, G (Pn (n + 1) e) * ∏ σ ∈ S, (Nn e σ).elim 1 (fun _ => f σ (mk' ((Nn e).row σ))) ∂bridgeLaw n1 M =
      ∫⁻ e, G (Pn (n + 1) e) * ∏ σ ∈ S, (Nn e σ).elim 1 (fun p => ∫⁻ x, f σ x ∂B p.2) ∂bridgeLaw n1 M := by
  set b := (n + 1).bodd with hbd
  have h3 := HI_all h1 h2 hμ hm hb n S hS (fun σ y => f σ (mk' (rw' b y))) (fun σ => (hf σ).comp (meas_mk'.comp (meas_rw b))) (fun σ y => hf1 σ _) G hG
  refine Eq.trans (lintegral_congr fun e => congrArg _ (Finset.prod_congr rfl fun σ hσ => ?_)) (h3.trans ?_)
  · cases hz : Nd e σ with
    | none =>
      have e1 : Nn e σ = none := by unfold Nn; rw [hz]; rfl
      rw [e1]; rfl
    | some z =>
      have e1 : Nn e σ = some (prj z) := by unfold Nn; rw [hz]; rfl
      rw [e1, row_some hz, hS σ hσ]; rfl
  · have hK : ∀ᵐ p ∂rh n3, ∀ σ : List ℕ, Kh n1 n3 c M (fun y => f σ (mk' (rw' b y))) p = ∫⁻ x, f σ x ∂B p :=
      ae_all_iff.2 fun σ => Kh_B h1 h2 hμ hm hb hQ hB b (hf σ) (hf1 σ)
    refine lintegral_congr_ae ((ae_nsize h1 h2 hμ hm hb hK).mono fun e he => congrArg _ (Finset.prod_congr rfl fun σ hσ => ?_))
    cases hz : Nd e σ with
    | none =>
      have e1 : Nn e σ = none := by unfold Nn; rw [hz]; rfl
      rw [e1]; rfl
    | some z =>
      have e1 : Nn e σ = some (prj z) := by unfold Nn; rw [hz]; rfl
      have hne : σ ≠ [] := fun h' => by have := hS σ hσ; rw [h'] at this; cases this
      rw [e1]
      exact he σ z hne hz σ

/-- The step for bounded functions. -/
lemma step_bd (n : ℕ) {S : Finset (List ℕ)} (hS : ∀ σ ∈ S, σ.length = n + 1) {f : List ℕ → Ch → ℝ≥0∞} (hf : ∀ σ, Measurable (f σ))
    {G : (ℝ × ℝ) × Nest → ℝ≥0∞} (hG : Measurable G) (k : ℕ) :
    ∫⁻ e, G (Pn (n + 1) e) * ∏ σ ∈ S, (Nn e σ).elim 1 (fun _ => mk1 k (f σ (mk' ((Nn e).row σ)))) ∂bridgeLaw n1 M =
      ∫⁻ e, G (Pn (n + 1) e) * ∏ σ ∈ S, (Nn e σ).elim 1 (fun p => ∫⁻ x, mk1 k (f σ x) ∂B p.2) ∂bridgeLaw n1 M := by
  let G' : (ℝ × ℝ) × Nest → ℝ≥0∞ := fun q => G q * ∏ σ ∈ S, (q.2 σ).elim 1 fun _ => ((k + 1 : ℕ) : ℝ≥0∞)
  have mG' : Measurable G' := hG.mul (Finset.measurable_prod _ fun σ _ =>
    measurable_elim ((measurable_pi_apply σ).comp measurable_snd) measurable_const (f := fun _ _ => ((k + 1 : ℕ) : ℝ≥0∞)) measurable_const)
  have h3 := step_one h1 h2 hμ hm hb hQ hB n hS (f := fun σ x => ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * mk1 k (f σ x))
    (fun σ => measurable_const.mul ((meas_mk1 k).comp (hf σ))) (fun σ x => mk1_le k _) mG'
  have key : ∀ (g : List ℕ → X3 → ℝ≥0∞) (e : E), G (Pn (n + 1) e) * ∏ σ ∈ S, (Nn e σ).elim 1 (g σ) =
      G' (Pn (n + 1) e) * ∏ σ ∈ S, (Nn e σ).elim 1 fun p => ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * g σ p := fun g e => by
    change _ = G (Pn (n + 1) e) * (∏ σ ∈ S, ((Pn (n + 1) e).2 σ).elim 1 fun _ => ((k + 1 : ℕ) : ℝ≥0∞)) * _
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun σ hσ => ?_)
    rw [Pn_apply (hS σ hσ).le]
    cases Nn e σ
    · exact (mul_one _).symm
    · exact (mk1_mul k _).symm
  refine (lintegral_congr fun e => key (fun σ _ => mk1 k (f σ (mk' ((Nn e).row σ)))) e).trans (h3.trans (Eq.trans ?_
    (lintegral_congr fun e => key (fun σ p => ∫⁻ x, mk1 k (f σ x) ∂B p.2) e).symm))
  refine lintegral_congr fun e => congrArg _ (Finset.prod_congr rfl fun σ _ => ?_)
  cases Nn e σ
  · rfl
  · exact lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast k.succ_ne_zero))

/-- **The step.** -/
theorem step_all (n : ℕ) {S : Finset (List ℕ)} (hS : ∀ σ ∈ S, σ.length = n + 1) {f : List ℕ → Ch → ℝ≥0∞} (hf : ∀ σ, Measurable (f σ))
    {G : (ℝ × ℝ) × Nest → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ e, G (Pn (n + 1) e) * ∏ σ ∈ S, (Nn e σ).elim 1 (fun _ => f σ (mk' ((Nn e).row σ))) ∂bridgeLaw n1 M =
      ∫⁻ e, G (Pn (n + 1) e) * ∏ σ ∈ S, (Nn e σ).elim 1 (fun p => ∫⁻ x, f σ x ∂B p.2) ∂bridgeLaw n1 M := by
  have mG : Measurable fun e : E => G (Pn (n + 1) e) := hG.comp (meas_Pn _)
  have mf : ∀ k σ, Measurable fun x => mk1 k (f σ x) := fun k σ => (meas_mk1 k).comp (hf σ)
  have a1 := lim_side (β := bridgeLaw n1 M) mG S (g := fun k σ e => (Nn e σ).elim 1 fun _ => mk1 k (f σ (mk' ((Nn e).row σ))))
    (fun k σ => meas_c1 (mf k σ) σ) (fun σ e => elim_mono _ fun _ => mk1_mono _)
  have a2 := lim_side (β := bridgeLaw n1 M) mG S (g := fun k σ e => (Nn e σ).elim 1 fun p => ∫⁻ x, mk1 k (f σ x) ∂B p.2)
    (fun k σ => meas_c2 hB (mf k σ) σ) (fun σ e => elim_mono _ fun _ j k h => lintegral_mono fun x => mk1_mono _ h)
  refine Eq.trans (lintegral_congr fun e => congrArg _ (Finset.prod_congr rfl fun σ _ => ?_)) (a1.trans
    ((iSup_congr fun k => step_bd h1 h2 hμ hm hb hQ hB n hS hf hG k).trans (a2.symm.trans (lintegral_congr fun e => congrArg _ (Finset.prod_congr rfl fun σ _ => ?_)))))
  · rw [← elim_iSup]; simp only [mk1_iSup]
  · rw [← elim_iSup]
    congr 1
    funext p
    rw [← lintegral_iSup (mf · σ) fun j k h x => mk1_mono _ h]
    simp only [mk1_iSup]

omit h1 h2 hμ hm hb hQ hB in
/-- Integrals over one length written with functions on `Unit`. -/
lemma unit_int {F : (Unit → ℝ) × ℝ → ℝ≥0∞} (hF : Measurable fun p : ℝ × ℝ => F (fun _ => p.1, p.2)) :
    ∫⁻ p in S41.quadrant, F (fun _ => p.1, p.2) = ∫⁻ x in univ.pi fun _ : Unit => Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), F (x, t) := by
  have h3 := (volume_preserving_funUnique Unit ℝ).setLIntegral_comp_preimage (s := Ioi 0) measurableSet_Ioi
    (f := fun a => ∫⁻ t in Ioi (0 : ℝ), F (fun _ => a, t)) hF.lintegral_prod_right'
  have e1 : (MeasurableEquiv.funUnique Unit ℝ) ⁻¹' Ioi 0 = univ.pi fun _ : Unit => Ioi (0 : ℝ) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, MeasurableEquiv.funUnique_apply]
    exact ⟨fun h _ => h, fun h => h _⟩
  rw [e1] at h3
  rw [vol_quad, lintegral_prod _ hF.aemeasurable]
  exact h3.symm

/-- **The nested family of the bridge.** -/
theorem family : Family n1 Q B (bridgeLaw n1 M) (fun (_ : Unit) q => q.1.1) (fun q => q.1.2) (fun _ => Nn) where
  meas := by
    have m1 : Measurable fun e : E => ((fun _ : Unit => e.1.1), e.1.2) := (measurable_pi_iff.2 fun _ => by fun_prop).prodMk (by fun_prop)
    exact (m1.prodMk (measurable_pi_iff.2 fun _ : Unit => meas_Nn')).aemeasurable
  top := .of_forall fun e _ => rfl
  dead := .of_forall fun e _ σ k h => by
    have : Nd e σ = none := Option.map_eq_none_iff.1 h
    change (Nd e (k :: σ)).map prj = none
    rw [Nd_none this]; rfl
  root := by
    refine ⟨1, one_pos, ENNReal.one_lt_top, fun G F hG hF => ?_⟩
    have mg : Measurable fun p : ℝ × ℝ => G (fun _ => p.1, p.2) := hG.comp ((measurable_pi_iff.2 fun _ => measurable_fst).prodMk measurable_snd)
    have h3 := root_law h1 h2 hμ hm hb hQ false mg (hF ())
    have mF : Measurable fun p : ℝ × ℝ => G (fun _ => p.1, p.2) * ∏ i : Unit, (n1 p.1 p.2 * ∫⁻ y, F i y ∂Q p) := by
      refine mg.mul (Finset.measurable_prod _ fun i _ => hm.meas1.mul ((Measure.measurable_lintegral (hF i)).comp hQ.meas))
    have h4 := unit_int (F := fun q => G q * ∏ i : Unit, (n1 (q.1 i) q.2 * ∫⁻ y, F i y ∂Q (q.1 i, q.2))) mF
    rw [one_mul]
    refine Eq.trans ?_ (h3.trans (Eq.trans (lintegral_congr fun p => ?_) h4))
    · refine lintegral_congr_ae ((ae_GP h1 h2 hμ hm hb).mono fun e he => ?_)
      have e1 : mk' (rw' false e) = mk' (Lb false e) := mk_dec he.ge he.dis false
      dsimp only
      rw [Fintype.prod_unique, ← e1]; rfl
    · dsimp only
      rw [Fintype.prod_unique]
      exact mul_left_comm _ _ _
  step n S hS f G hf hG := by
    let S' : Finset (List ℕ) := S.image Prod.snd
    have hS' : ∀ σ ∈ S', σ.length = n + 1 := fun σ hσ => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hσ
      exact hS j hj
    have hp : ∀ g : Unit × List ℕ → ℝ≥0∞, ∏ j ∈ S, g j = ∏ σ ∈ S', g ((), σ) := fun g =>
      (Finset.prod_image (f := fun σ => g ((), σ)) fun a _ b _ hab => Prod.ext rfl hab).symm
    have mG : Measurable fun q : (ℝ × ℝ) × Nest => G ((fun _ => q.1.1, q.1.2), fun _ => q.2) := by
      have m1 : Measurable fun q : (ℝ × ℝ) × Nest => ((fun _ : Unit => q.1.1), q.1.2) := (measurable_pi_iff.2 fun _ => by fun_prop).prodMk (by fun_prop)
      exact hG.comp (m1.prodMk (measurable_pi_iff.2 fun _ => measurable_snd))
    have h3 := step_all h1 h2 hμ hm hb hQ hB n hS' (f := fun σ => f ((), σ)) (fun σ => hf _) mG
    simp only [hp]
    exact h3

end

end CriticalFK.P456
