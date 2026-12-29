import CriticalFK.P456Dis

/-! # P456. The nested family of a bridge -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (Masses IsBridge IsCauchySide bridgeLaw Nest LChain)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {μ : Measure SP} {M : ℝ × ℝ → Measure SP} {e : E} {σ : List ℕ} {k : ℕ}

/-- The beads of all levels with their insides. The beads of odd level are read backwards. -/
def Nd (e : E) : List ℕ → Option Z
  | [] => some (0, (e.1.1, e))
  | k :: σ => (Nd e σ).bind fun z => dec σ.length.bodd z.2.2 k

/-- The nested family of the lengths. -/
def Nn (e : E) : Nest := fun σ => (Nd e σ).map prj

/-- The list of the beads inside one bead. -/
def rw' (b : Bool) (y : E) : LChain := fun k => (dec b y k).map prj

lemma Nd_nil : Nd e [] = some (0, (e.1.1, e)) := rfl
lemma Nn_nil : Nn e [] = some (0, e.1) := rfl
lemma Nd_cons {z : Z} (h : Nd e σ = some z) : Nd e (k :: σ) = dec σ.length.bodd z.2.2 k := by
  rw [Nd, h]; rfl
lemma Nd_none (h : Nd e σ = none) : Nd e (k :: σ) = none := by rw [Nd, h]; rfl
lemma row_some {z : Z} (h : Nd e σ = some z) : (Nn e).row σ = rw' σ.length.bodd z.2.2 := by
  funext k; change (Nd e (k :: σ)).map prj = _; rw [Nd_cons h]; rfl
lemma row_none (h : Nd e σ = none) : (Nn e).row σ = fun _ => none := by
  funext k; change (Nd e (k :: σ)).map prj = _; rw [Nd_none h]; rfl

lemma meas_Nd (σ : List ℕ) : Measurable fun e : E => Nd e σ := by
  induction σ with
  | nil => exact MoT.S06P1B.measurable_some'.comp (by fun_prop : Measurable fun e : E => ((0 : ℝ), (e.1.1, e)))
  | cons k σ ih =>
    exact measurable_bind ih (f := fun (_ : E) z => dec σ.length.bodd z.2.2 k)
      ((measurable_pi_iff.1 (meas_dec _) k).comp (by fun_prop : Measurable fun q : E × Z => q.2.2.2))
lemma meas_Nn (σ : List ℕ) : Measurable fun e : E => Nn e σ :=
  meas_omap (meas_Nd σ) (f := fun _ => prj) (meas_prj.comp measurable_snd)
lemma meas_Nn' : Measurable (Nn : E → Nest) := measurable_pi_iff.2 meas_Nn
lemma meas_rw (b : Bool) : Measurable (rw' b) := measurable_pi_iff.2 fun k =>
  meas_omap (measurable_pi_iff.1 (meas_dec b) k) (f := fun _ => prj) (meas_prj.comp measurable_snd)

/-- A child is a bead of the inside of its parent. -/
lemma child_bd {y : E} (hy : GP y) {b : Bool} {w : Z} (h : dec b y k = some w) : ∃ d ∈ D y.2, dec0 y k = some (bd y.2 d) ∧ w = rb b y.1.2 (bd y.2 d) := by
  obtain ⟨w', h1, h2⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨d, hd, rfl⟩ := (dec0_ex hy.ge hy.dis).1 ⟨k, h1⟩
  exact ⟨d, hd, h1, h2.symm⟩

section
variable (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M)
include h1 h2 hμ hm hb

/-- **What holds for almost all bridges holds almost surely for the insides of all beads of all levels.** -/
theorem ae_nodes {p : E → Prop} (hp : ∀ᵐ y ∂bridgeLaw n1 M, p y) : ∀ᵐ e ∂bridgeLaw n1 M, ∀ σ z, Nd e σ = some z → p z.2.2 := by
  have key : ∀ n : ℕ, ∀ p : E → Prop, (∀ᵐ y ∂bridgeLaw n1 M, p y) → ∀ᵐ e ∂bridgeLaw n1 M, ∀ σ z, σ.length = n → Nd e σ = some z → p z.2.2 := by
    intro n
    induction n with
    | zero =>
      intro p hp
      filter_upwards [hp] with e he σ z hσ hz
      rw [List.length_eq_zero_iff] at hσ
      subst hσ
      cases hz; exact he
    | succ n ih =>
      intro p hp
      set S : Set E := (toMeasurable (bridgeLaw n1 M) {y | ¬ p y})ᶜ with hS
      have a1 : ∀ᵐ y ∂bridgeLaw n1 M, y ∈ S := by
        refine mem_ae_iff.2 ?_
        rw [hS]
        change bridgeLaw n1 M (toMeasurable (bridgeLaw n1 M) {y | ¬ p y})ᶜᶜ = 0
        rw [compl_compl, measure_toMeasurable]; exact hp
      have a2 : ∀ y ∈ S, p y := fun y hy => by
        by_contra hn
        exact hy (subset_toMeasurable _ _ hn)
      have a3 := ae_child h1 h2 hμ hm hb (measurableSet_toMeasurable _ _).compl a1
      have a4 := ih (fun y => (∀ d ∈ D y.2, (exc d y.2).2 ∈ S) ∧ GP y) (a3.and (ae_GP h1 h2 hμ hm hb))
      filter_upwards [a4] with e he τ w hτ hw
      cases τ with
      | nil => exact absurd hτ (by simp)
      | cons k σ =>
        have hσ : σ.length = n := by simpa using hτ
        cases hz : Nd e σ with
        | none => rw [Nd_none hz] at hw; cases hw
        | some z =>
          rw [Nd_cons hz] at hw
          obtain ⟨b1, b2⟩ := he σ z hσ hz
          obtain ⟨d, hd, -, rfl⟩ := child_bd b2 hw
          rw [rb_snd]
          exact a2 _ (b1 d hd)
  have h3 := ae_all_iff.2 fun n => key n p hp
  filter_upwards [h3] with e he σ z hz using he σ.length σ z rfl hz

/-- The lengths of all beads of level at least one avoid a null set of the intensity. -/
theorem ae_nsize {p : ℝ × ℝ → Prop} (hp : ∀ᵐ x ∂rh n3, p x) : ∀ᵐ e ∂bridgeLaw n1 M, ∀ σ z, σ ≠ [] → Nd e σ = some z → p (sy z.2) := by
  set S : Set (ℝ × ℝ) := (toMeasurable (rh n3) {y | ¬ p y})ᶜ with hS
  have a1 : ∀ᵐ y ∂rh n3, y ∈ S := by
    refine mem_ae_iff.2 ?_
    rw [hS]
    change rh n3 (toMeasurable (rh n3) {y | ¬ p y})ᶜᶜ = 0
    rw [compl_compl, measure_toMeasurable]; exact hp
  have a2 : ∀ y ∈ S, p y := fun y hy => by
    by_contra hn
    exact hy (subset_toMeasurable _ _ hn)
  have a3 := ae_sizes h1 h2 hμ hm hb (measurableSet_toMeasurable _ _).compl a1
  filter_upwards [ae_nodes h1 h2 hμ hm hb (a3.and (ae_GP h1 h2 hμ hm hb))] with e he τ w hτ hw
  cases τ with
  | nil => exact absurd rfl hτ
  | cons k σ =>
    cases hz : Nd e σ with
    | none => rw [Nd_none hz] at hw; cases hw
    | some z =>
      rw [Nd_cons hz] at hw
      obtain ⟨b1, b2⟩ := he σ z hz
      obtain ⟨d, hd, -, rfl⟩ := child_bd b2 hw
      rw [rb_snd]
      exact a2 _ (b1 d hd)

/-! ## One level -/

/-- Finitely many insides at one level are replaced by their means, in the presence of the list of the lengths. -/
lemma rows (b : Bool) {G : (ℝ × ℝ) × LChain → ℝ≥0∞} (hG : Measurable G) {h : ℕ → E → ℝ≥0∞} (hh : ∀ k, Measurable (h k)) (hh1 : ∀ k e, h k e ≤ 1) (A : Finset ℕ) :
    ∫⁻ y, G (y.1, rw' b y) * ∏ k ∈ A, (dec b y k).elim 1 (fun z => h k z.2.2) ∂bridgeLaw n1 M =
      ∫⁻ y, G (y.1, rw' b y) * ∏ k ∈ A, (dec b y k).elim 1 (fun z => Kh n1 n3 c M (h k) (sy z.2)) ∂bridgeLaw n1 M := by
  let Θ : (ℝ × ℝ) × (ℕ → Option Z) → ℝ≥0∞ := fun q => G (q.1, fun k => (q.2 k).map fun z => prj (rb b q.1.2 z))
  have mΘ : Measurable Θ := by
    refine hG.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun k => ?_))
    exact meas_omap ((measurable_pi_apply k).comp measurable_snd) (f := fun (q : (ℝ × ℝ) × (ℕ → Option Z)) z => prj (rb b q.1.2 z))
      (meas_prj.comp ((meas_rb b).comp ((by fun_prop : Measurable fun p : ((ℝ × ℝ) × (ℕ → Option Z)) × Z => p.1.1.2).prodMk measurable_snd)))
  have hinv : ∀ k ∈ A, ∀ p R, Θ (p, msk k R) = Θ (p, R) := fun k _ p R => by
    refine congrArg G (Prod.ext rfl (funext fun j => ?_))
    change (msk k R j).map _ = (R j).map _
    unfold msk
    split_ifs
    · rw [Option.map_map]; congr 1; funext z; cases b <;> rfl
    · rfl
  have h3 := res_many h1 h2 hμ hm hb (ae_GP h1 h2 hμ hm hb) hh hh1 A mΘ hinv
  have e1 : ∀ y : E, Θ (y.1, dec0 y) = G (y.1, rw' b y) := fun y => by
    refine congrArg G (Prod.ext rfl (funext fun j => ?_))
    change _ = ((dec0 y j).map (rb b y.1.2)).map prj
    rw [Option.map_map]; rfl
  have e2 : ∀ (f : ℝ × E → ℝ≥0∞) (y : E) k, (dec b y k).elim 1 (fun z => f z.2) = (dec0 y k).elim 1 fun z => f z.2 := fun f y k => by
    unfold dec
    cases dec0 y k with
    | none => rfl
    | some z => simp only [Option.map_some, Option.elim_some, rb_snd]
  simp only [e1] at h3
  refine Eq.trans (lintegral_congr fun y => ?_) (h3.trans (lintegral_congr fun y => ?_))
  · exact congrArg _ (Finset.prod_congr rfl fun k _ => e2 (fun q => h k q.2) y k)
  · exact congrArg _ (Finset.prod_congr rfl fun k _ => (e2 (fun q => Kh n1 n3 c M (h k) (sy q)) y k).symm)

end

end CriticalFK.P456
