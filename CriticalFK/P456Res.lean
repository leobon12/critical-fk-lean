import CriticalFK.P456Dec
import CriticalFK.P456Kh

/-! # P456. The inside of one bead is replaced by its mean -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (Masses IsBridge IsCauchySide bridgeLaw)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {μ : Measure SP} {M : ℝ × ℝ → Measure SP} {e : E} {d : ℝ≥0} {k : ℕ}

/-- The path 0. -/
def zp : SP := ⟨fun _ => 0, ⟨fun _ => continuousWithinAt_const, fun _ => ⟨0, tendsto_const_nhds⟩⟩⟩
/-- A bead with the lengths `p` and nothing inside. -/
def ey (p : ℝ × ℝ) : ℝ × E := (p.1, ((0, p.2), zp))
/-- The two lengths of a bead. -/
def sy (y : ℝ × E) : ℝ × ℝ := (y.1, y.2.1.2)
lemma meas_ey : Measurable ey := by unfold ey; fun_prop
lemma meas_sy : Measurable sy := by unfold sy; fun_prop
def du (z : Z) : Z := (z.1, ey (sy z.2))
lemma meas_du : Measurable du := measurable_fst.prodMk (meas_ey.comp (meas_sy.comp measurable_snd))
lemma sz_du (z : Z) : sz (du z) = sz z := rfl
lemma prj_du (z : Z) : prj (du z) = prj z := rfl
lemma sy_du (z : Z) : sy (du z).2 = sy z.2 := rfl

/-- The inside of the entry `k` is forgotten. -/
def msk (k : ℕ) (R : ℕ → Option Z) : ℕ → Option Z := fun j => if j = k then (R j).map du else R j
lemma meas_msk (k : ℕ) : Measurable (msk k) := measurable_pi_iff.2 fun j => by
  unfold msk
  split_ifs
  · exact meas_omap (measurable_pi_apply j) (f := fun _ => du) (meas_du.comp measurable_snd)
  · exact measurable_pi_apply j

lemma sel_ey (e1 : E) (y : ℝ × E) (e2 : E) : sel sz (jn e1 (ey (sy y)) e2) = sel sz (jn e1 y e2) :=
  sel_congr sz fun n => by
    unfold jn
    split_ifs
    · rfl
    · rfl
    · rfl

lemma can_ey {e1 : E} {y : ℝ × E} {e2 : E} (ho : Ok sz (jn e1 y e2)) (hs : sel sz (jn e1 y e2) k = some 0) :
    can sz (jn e1 (ey (sy y)) e2) = msk k (can sz (jn e1 y e2)) := by
  funext j
  have h0 : ∀ y, jn e1 y e2 0 = some (e1.1.2, y) := fun _ => rfl
  have h1 : ∀ n, n ≠ 0 → jn e1 (ey (sy y)) e2 n = jn e1 y e2 n := fun n hn => by
    unfold jn; rw [ite_eq_right hn, ite_eq_right hn]; rfl
  change (sel sz (jn e1 (ey (sy y)) e2) j).bind (jn e1 (ey (sy y)) e2) =
    if j = k then ((sel sz (jn e1 y e2) j).bind (jn e1 y e2)).map du else (sel sz (jn e1 y e2) j).bind (jn e1 y e2)
  rw [sel_ey]
  by_cases hj : j = k
  · subst hj
    rw [ite_eq_left rfl, hs, Option.bind_some, Option.bind_some, h0, h0]; rfl
  · rw [ite_eq_right hj]
    cases hn : sel sz (jn e1 y e2) j with
    | none => rfl
    | some n =>
      refine h1 n fun hn0 => hj ?_
      subst hn0
      obtain ⟨y1, a1, a2⟩ := rk_iff.1 (sel_some hn)
      obtain ⟨y2, b1, b2⟩ := rk_iff.1 (sel_some hs)
      rw [a1] at b1; cases b1
      rw [a2] at b2; exact_mod_cast b2

/-- The good pieces for the resampling. -/
structure GP (e : E) : Prop where
  ge : GE e
  dis : Dis e
  parts : ∀ d ∈ D e.2, GE (bef d e) ∧ GE (exc d e.2).2 ∧ GE (aft d e)

lemma GE.sum_eq (h : GE e) (hd : d ∈ D e.2) :
    ((bef d e).1.1 + (exc d e.2).1 + (aft d e).1.1, (bef d e).1.2 + (exc d e.2).2.1.2 + (aft d e).1.2) = e.1 := by
  have e2 : (aft d e).1.2 = e.1.2 - d := rfl
  have e3 : (aft d e).1.1 = e.2.val d := rfl
  have e4 : (bef d e).1.1 = e.2.val 0 - mn d e.2 := rfl
  have e5 : (exc d e.2).1 = mn d e.2 - e.2.val d := rfl
  refine Prod.ext ?_ ?_
  · change (bef d e).1.1 + (exc d e.2).1 + (aft d e).1.1 = e.1.1
    rw [e3, e4, e5, h.a0]; ring
  · change (bef d e).1.2 + (exc d e.2).2.1.2 + (aft d e).1.2 = e.1.2
    rw [h.end_eq hd, e2]; ring

/-- The functional of the parts: the bead has the number `k`. -/
def Xk (Θ : (ℝ × ℝ) × (ℕ → Option Z) → ℝ≥0∞) (k : ℕ) (e1 : E) (p : ℝ × ℝ) (e2 : E) : ℝ≥0∞ :=
  if sel sz (jn e1 (ey p) e2) k = some 0 then Θ ((e1.1.1 + p.1 + e2.1.1, e1.1.2 + p.2 + e2.1.2), can sz (jn e1 (ey p) e2)) else 0

lemma meas_Xk' {Θ : (ℝ × ℝ) × (ℕ → Option Z) → ℝ≥0∞} (hΘ : Measurable Θ) (k : ℕ) : Measurable fun q : E × (ℝ × ℝ) × E => Xk Θ k q.1 q.2.1 q.2.2 := by
  have mp : Measurable fun q : E × (ℝ × ℝ) × E => (q.1, ey q.2.1, q.2.2) :=
    measurable_fst.prodMk ((meas_ey.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have m1 := meas_jn.comp mp
  simp only [Function.comp_def] at m1
  have m2 : MeasurableSet {q : E × (ℝ × ℝ) × E | sel sz (jn q.1 (ey q.2.1) q.2.2) k = some 0} := m1 (measurableSet_sel meas_sz k 0)
  exact .ite m2 (hΘ.comp ((by fun_prop : Measurable fun q : E × (ℝ × ℝ) × E => (q.1.1.1 + q.2.1.1 + q.2.2.1.1, q.1.1.2 + q.2.1.2 + q.2.2.1.2)).prodMk
    ((measurable_can meas_sz).comp m1))) measurable_const

lemma meas_Xs {Θ : (ℝ × ℝ) × (ℕ → Option Z) → ℝ≥0∞} (hΘ : Measurable Θ) (k : ℕ) : Measurable fun q : E × (ℝ × E) × E => Xk Θ k q.1 (sy q.2.1) q.2.2 := by
  have mp : Measurable fun q : E × (ℝ × E) × E => (q.1, sy q.2.1, q.2.2) :=
    measurable_fst.prodMk ((meas_sy.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have m1 := (meas_Xk' hΘ k).comp mp
  simp only [Function.comp_def] at m1
  exact m1
lemma meas_Xp {Θ : (ℝ × ℝ) × (ℕ → Option Z) → ℝ≥0∞} (hΘ : Measurable Θ) (k : ℕ) (e1 : E) : Measurable fun q : (ℝ × ℝ) × E => Xk Θ k e1 q.1 q.2 := by
  have mp : Measurable fun q : (ℝ × ℝ) × E => (e1, q.1, q.2) := by fun_prop
  have m1 := (meas_Xk' hΘ k).comp mp
  simp only [Function.comp_def] at m1
  exact m1
lemma meas_Xe {Θ : (ℝ × ℝ) × (ℕ → Option Z) → ℝ≥0∞} (hΘ : Measurable Θ) (k : ℕ) (e1 : E) (p : ℝ × ℝ) : Measurable fun e2 : E => Xk Θ k e1 p e2 := by
  have mp : Measurable fun q : E => (p, q) := by fun_prop
  have m1 := (meas_Xp hΘ k e1).comp mp
  simp only [Function.comp_def] at m1
  exact m1

/-- The number `k` as a sum over the beads. -/
lemma sum_k (h : GP e) (Θ : (ℝ × ℝ) × (ℕ → Option Z) → ℝ≥0∞) (k : ℕ) (ψ : ℝ × E → ℝ≥0∞) :
    sD (fun e1 y e2 => Xk Θ k e1 (sy y) e2 * ψ y) e = Θ (e.1, msk k (dec0 e)) * (dec0 e k).elim 0 fun z => ψ z.2 := by
  have h0 : sD (fun e1 y e2 => Xk Θ k e1 (sy y) e2 * ψ y) e = ∑' d : D e.2, Xk Θ k (bef d e) (sy (exc d e.2)) (aft d e) * ψ (exc d e.2) :=
    sum_en h.ge.ad fun d => Xk Θ k (bef d e) (sy (exc d e.2)) (aft d e) * ψ (exc d e.2)
  have hsel : ∀ d : D e.2, sel sz (jn (bef d e) (ey (sy (exc d e.2))) (aft d e)) k = some 0 ↔ dec0 e k = some (bd e.2 d) := fun d => by
    obtain ⟨g1, -, g2⟩ := h.parts d d.2
    rw [sel_ey, sel_jn h.ge h.dis g1 g2 d.2]
  rw [h0]
  cases hz : dec0 e k with
  | none =>
    rw [Option.elim_none, mul_zero, ENNReal.tsum_eq_zero]
    intro d
    unfold Xk
    rw [ite_eq_right (by rw [hsel, hz]; exact (Option.some_ne_none _).symm), zero_mul]
  | some z =>
    obtain ⟨d0, hd0, rfl⟩ := (dec0_ex h.ge h.dis).1 ⟨k, hz⟩
    obtain ⟨g1, -, g2⟩ := h.parts d0 hd0
    rw [Option.elim_some, tsum_eq_single ⟨d0, hd0⟩]
    · have hs := (hsel ⟨d0, hd0⟩).2 hz
      unfold Xk
      rw [ite_eq_left hs]
      have ho := ok_jn h.ge h.dis g1 g2 hd0
      rw [sel_ey] at hs
      rw [can_ey ho hs, ← dec0_jn h.ge h.dis g1 g2 hd0]
      have hq : (((bef d0 e).1.1 + (sy (exc d0 e.2)).1 + (aft d0 e).1.1, (bef d0 e).1.2 + (sy (exc d0 e.2)).2 + (aft d0 e).1.2) : ℝ × ℝ) = e.1 := h.ge.sum_eq hd0
      rw [hq]; rfl
    · intro d hd
      unfold Xk
      rw [ite_eq_right fun h' => hd ?_, zero_mul]
      have h2 := (hsel d).1 h'
      rw [hz] at h2
      exact Subtype.ext (h.ge.bd_inj d.2 hd0 (Option.some.inj h2).symm)

section
variable (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M)
include h1 h2 hμ hm hb

/-- The formula for the bead number `k`. -/
lemma palm_k (hg : ∀ᵐ e ∂bridgeLaw n1 M, GP e) {Θ : (ℝ × ℝ) × (ℕ → Option Z) → ℝ≥0∞} (hΘ : Measurable Θ) (k : ℕ) {ψ : ℝ × E → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ e, Θ (e.1, msk k (dec0 e)) * (dec0 e k).elim 0 (fun z => ψ z.2) ∂bridgeLaw n1 M =
      ∫⁻ e1, ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * ((∫⁻ e2, Xk Θ k e1 (l, y.1.2) e2 ∂bridgeLaw n1 M) * ψ (l, y))) ∂bridgeLaw n1 M ∂bridgeLaw n1 M := by
  have mF : Measurable fun q : E × (ℝ × E) × E => Xk Θ k q.1 (sy q.2.1) q.2.2 * ψ q.2.1 := (meas_Xs hΘ k).mul (hψ.comp (by fun_prop))
  have s1 := lintegral_congr_ae (hg.mono fun e he => sum_k he Θ k ψ)
  have s2 := palmB h1 h2 hμ hm hb (F := fun e1 y e2 => Xk Θ k e1 (sy y) e2 * ψ y) mF
  refine s1.symm.trans (s2.trans ?_)
  refine lintegral_congr fun e1 => lintegral_congr fun y => lintegral_congr fun l => congrArg _ ?_
  exact lintegral_mul_const _ (meas_Xe hΘ k e1 (sy (l, y)))

/-- **One bead**: its inside is replaced by the mean. -/
theorem res_one (hg : ∀ᵐ e ∂bridgeLaw n1 M, GP e) {Θ : (ℝ × ℝ) × (ℕ → Option Z) → ℝ≥0∞} (hΘ : Measurable Θ) (k : ℕ) {h : E → ℝ≥0∞} (hh : Measurable h)
    (hh1 : ∀ e, h e ≤ 1) :
    ∫⁻ e, Θ (e.1, msk k (dec0 e)) * (dec0 e k).elim 1 (fun z => h z.2.2) ∂bridgeLaw n1 M =
      ∫⁻ e, Θ (e.1, msk k (dec0 e)) * (dec0 e k).elim 1 (fun z => Kh n1 n3 c M h (sy z.2)) ∂bridgeLaw n1 M := by
  have sB := sf_bridge h1 h2 hμ hm hb
  have mK := meas_Kh hm hb hh
  have mT : Measurable fun e : E => Θ (e.1, msk k (dec0 e)) := hΘ.comp (measurable_fst.prodMk ((meas_msk k).comp meas_dec0))
  have mD := measurable_pi_iff.1 meas_dec0 k
  have split : ∀ {ψ : ℝ × E → ℝ≥0∞}, Measurable ψ → ∫⁻ e, Θ (e.1, msk k (dec0 e)) * (dec0 e k).elim 1 (fun z => ψ z.2) ∂bridgeLaw n1 M =
      ∫⁻ e, Θ (e.1, msk k (dec0 e)) * (dec0 e k).elim 1 (fun _ => 0) ∂bridgeLaw n1 M + ∫⁻ e, Θ (e.1, msk k (dec0 e)) * (dec0 e k).elim 0 (fun z => ψ z.2) ∂bridgeLaw n1 M := by
    intro ψ hψ
    have mE : Measurable fun e : E => Θ (e.1, msk k (dec0 e)) * (dec0 e k).elim 1 (fun _ => 0) :=
      mT.mul (measurable_elim mD measurable_const (f := fun _ _ => 0) measurable_const)
    rw [← lintegral_add_left mE]
    refine lintegral_congr fun e => ?_
    rw [← mul_add]
    cases dec0 e k <;> simp
  have a1 : Measurable fun y : ℝ × E => h y.2 := hh.comp measurable_snd
  have a2 : Measurable fun y : ℝ × E => Kh n1 n3 c M h (sy y) := mK.comp meas_sy
  rw [split a1, split a2, palm_k h1 h2 hμ hm hb hg hΘ k a1, palm_k h1 h2 hμ hm hb hg hΘ k a2]
  refine congrArg _ (lintegral_congr fun e1 => ?_)
  have mG : Measurable fun p : ℝ × ℝ => ∫⁻ e2, Xk Θ k e1 p e2 ∂bridgeLaw n1 M := (meas_Xp hΘ k e1).lintegral_prod_right'
  rw [Kh_int hm hb hh hh1 mG]
  exact (lint_rh hm hb (mG.mul mK)).symm

/-- **Finitely many beads.** `Θ` does not see the insides of the beads with numbers in `A`. -/
theorem res_many (hg : ∀ᵐ e ∂bridgeLaw n1 M, GP e) {h : ℕ → E → ℝ≥0∞} (hh : ∀ k, Measurable (h k)) (hh1 : ∀ k e, h k e ≤ 1) (A : Finset ℕ) :
    ∀ {Θ : (ℝ × ℝ) × (ℕ → Option Z) → ℝ≥0∞}, Measurable Θ → (∀ k ∈ A, ∀ p R, Θ (p, msk k R) = Θ (p, R)) →
    ∫⁻ e, Θ (e.1, dec0 e) * ∏ k ∈ A, (dec0 e k).elim 1 (fun z => h k z.2.2) ∂bridgeLaw n1 M =
      ∫⁻ e, Θ (e.1, dec0 e) * ∏ k ∈ A, (dec0 e k).elim 1 (fun z => Kh n1 n3 c M (h k) (sy z.2)) ∂bridgeLaw n1 M := by
  have mK := fun k => meas_Kh (n1 := n1) (n3 := n3) (c := c) hm hb (hh k)
  have me : ∀ {f : Z → ℝ≥0∞}, Measurable f → ∀ j, Measurable fun q : (ℝ × ℝ) × (ℕ → Option Z) => (q.2 j).elim 1 f := fun {f} hf j =>
    measurable_elim ((measurable_pi_apply j).comp measurable_snd) measurable_const (f := fun _ => f) (hf.comp measurable_snd)
  have m1 : ∀ j, Measurable fun z : Z => h j z.2.2 := fun j => (hh j).comp (by fun_prop)
  have m2 : ∀ j, Measurable fun z : Z => Kh n1 n3 c M (h j) (sy z.2) := fun j => (mK j).comp (meas_sy.comp measurable_snd)
  induction A using Finset.induction_on with
  | empty => intro Θ _ _; simp
  | insert k A hk ih =>
    intro Θ hΘ hinv
    have ik := hinv k (Finset.mem_insert_self _ _)
    let Θ1 : (ℝ × ℝ) × (ℕ → Option Z) → ℝ≥0∞ := fun q => Θ q * ∏ j ∈ A, (q.2 j).elim 1 fun z => h j z.2.2
    let Θ2 : (ℝ × ℝ) × (ℕ → Option Z) → ℝ≥0∞ := fun q => Θ q * (q.2 k).elim 1 fun z => Kh n1 n3 c M (h k) (sy z.2)
    have mΘ1 : Measurable Θ1 := hΘ.mul (Finset.measurable_prod _ fun j _ => me (m1 j) j)
    have mΘ2 : Measurable Θ2 := hΘ.mul (me (m2 k) k)
    have i1 : ∀ p R, Θ1 (p, msk k R) = Θ1 (p, R) := fun p R => by
      change Θ (p, msk k R) * ∏ j ∈ A, (msk k R j).elim 1 _ = _
      rw [ik]
      refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
      have : msk k R j = R j := ite_eq_right fun (h' : j = k) => hk (h' ▸ hj)
      rw [this]
    have i2 : ∀ j ∈ A, ∀ p R, Θ2 (p, msk j R) = Θ2 (p, R) := fun j hj p R => by
      change Θ (p, msk j R) * (msk j R k).elim 1 _ = _
      rw [hinv j (Finset.mem_insert_of_mem hj)]
      have : msk j R k = R k := ite_eq_right fun (h' : k = j) => hk (h' ▸ hj)
      rw [this]
    have s1 := res_one h1 h2 hμ hm hb hg mΘ1 k (hh k) (hh1 k)
    simp only [i1] at s1
    have s2 := ih mΘ2 i2
    refine Eq.trans ?_ ((s1.trans (Eq.trans ?_ s2)).trans ?_)
    · refine lintegral_congr fun e => ?_
      rw [Finset.prod_insert hk]; dsimp only [Θ1]; ring
    · refine lintegral_congr fun e => ?_
      dsimp only [Θ1, Θ2]; ring
    · refine lintegral_congr fun e => ?_
      rw [Finset.prod_insert hk]; dsimp only [Θ2]; ring

end

end CriticalFK.P456
