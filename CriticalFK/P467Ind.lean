import CriticalFK.P467Tree
import CriticalFK.P467NodeB

/-! P467, part 18: the induction over the levels: given the data `DD n` the pieces of the level `n` are independent with the laws `ks`, and their lengths avoid
null sets. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

theorem act_vis {n : ℕ} {j : Ix} (h : Act n j) : Vis n j := by
  unfold Act at h; unfold Vis; split_ifs at h ⊢
  · exact h.le
  · exact h
theorem DD_act {n : ℕ} {j : Ix} (h : Act n j) (x : Duo) : DD n x j = lo j x := ite_eq_left (act_vis h)

theorem lo_RR (j : Ix) (x : Duo) : (RR j x = none ∧ lo j x = none) ∨ ∃ u y, RR j x = some y ∧ lo j x = some (u, sideLens 2 y.1) := by
  unfold RR lo
  cases mv0 j x with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some v => exact Or.inr ⟨v.1, v.2, rfl, rfl⟩

/-- The law of a bead (disk) with free lengths and its field. -/
def LB (j : Ix) : Measure Duo := ((beadLaw 2 (Wt j)).map nrm).prod (St j).law

/-- The statement of the induction. -/
structure Lev (μ : Measure Duo) (n : ℕ) : Prop where
  ci : CI μ (DD n) (fun j : {j // Act n j} => RR j.1) fun j => ks j.1
  av : ∀ j, Act n j → ∀ N, MeasurableSet N → rho (Wt j) N = 0 → ∀ᵐ x ∂μ, ∀ y, RR j x = some y → sideLens 2 y.1 ∉ N

variable {μ : Measure Duo} {n : ℕ}

theorem Lev.av' (h : Lev μ n) {j : Ix} (hj : Act n j) {p : ℝ × ℝ → Prop} (hp : ∀ᵐ q ∂rho (Wt j), p q) : ∀ᵐ x ∂μ, ∀ y, RR j x = some y → p (sideLens 2 y.1) := by
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  filter_upwards [h.av j hj N hNm h0] with x hx y hy
  by_contra hc
  exact hx y hy (hN hc)

/-- **What holds for almost every bead holds for the beads of the tree.** -/
theorem Lev.transfer (h : Lev μ n) {j : Ix} (hj : Act n j) {p : Duo → Prop} (hp : ∀ᵐ y ∂LB j, p y) : ∀ᵐ x ∂μ, ∀ y, RR j x = some y → p y := by
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have h1 : ∀ᵐ y ∂LB j, y ∉ N := ae_iff.2 (by simpa using h0)
  have h2 := h.av' hj (ae_kd (b := St j) (wt23 j) h1)
  have mN : MeasurableSet ((some : Duo → Option Duo) '' N) := by
    have h4 := meas_elim (o := fun o : Option Duo => o) (c := fun _ => False) (f := fun q => q.1 ∈ N) measurable_id measurable_const
      (measurableSet_setOfPred.1 (measurable_fst hNm))
    refine (congrArg MeasurableSet (Set.ext fun o => ?_)).mp (measurableSet_setOfPred.2 h4)
    cases o <;> simp
  have h3 := h.ci.null (fun j => measurable_RR j.1) (i := ⟨j, hj⟩) mN (h2.mono fun x hx => by
    show ko (Wt j) (St j) (DD n x j) _ = 0
    rw [DD_act hj]
    rcases lo_RR j x with ⟨-, e⟩ | ⟨u, y, e1, e2⟩
    · rw [e]
      show Measure.dirac none _ = 0
      rw [Measure.dirac_apply' _ mN]; simp
    · rw [e2]
      show (kd (Wt j) (St j) (sideLens 2 y.1)).map some _ = 0
      rw [Measure.map_apply measurable_some mN, preimage_image_eq _ (Option.some_injective _)]
      have := ae_iff.1 (hx y e1)
      simpa using this)
  filter_upwards [h3] with x hx y hy
  by_contra hc
  exact hx (hy ▸ mem_image_of_mem _ (hN hc))

/-! ## The step -/

theorem rr_none (i : Ix) (s' : Side) : rr i none s' = fun _ => none := by
  funext k; unfold rr; split_ifs <;> rfl

theorem rr_bead (s : Side) (σ : List ℕ) (x : Duo) (s' : Side) : rr (s, true, σ) (some x) s' = row s' s.opp (x, nodeLine s σ.length x.2) := by
  funext k; simp [rr]

/-- One cut in a bead, at almost all lengths. -/
theorem test_bead (c2 : CriticalFK.S41.C2) (s : Side) {σ : List ℕ} (hσ : σ.length ≠ 0) (S : Finset (Side × ℕ)) (F : Side × ℕ → Option Duo → ℝ≥0∞) (g : (Side → Lns) → ℝ≥0∞)
    (hg : Measurable g) (hF : ∀ j, Measurable (F j)) :
    ∀ᵐ p ∂rho 3, Test (kd 3 (beadData s σ.length) p) (fun x => lam' (s, true, σ) (some x)) (fun q x => re (s, true, σ) q (some x)) (kq (s, true, σ)) S F g := by
  have H := bead_cut c2 s hσ
  have hc := H.ci
  have e1 : (fun x => lam' (s, true, σ) (some x)) = l1 (nodeLine s σ.length) fun _ => s.opp := by
    funext x s'; unfold lam'; rw [rr_bead]; rfl
  have e2 : (fun (q : Side × ℕ) (x : Duo) => re (s, true, σ) q (some x)) = r1 (nodeLine s σ.length) fun _ => s.opp := by
    funext q x; unfold re; rw [rr_bead]; rfl
  have e3 : kq (s, true, σ) = fun (i : Side × ℕ) l => ko (if i.1 = s then 2 else 3) (childData s σ.length i.1) (l i.1 i.2) := by
    funext q l; simp [kq, Wq, Sq]
  rw [e1, e2, e3]
  let T : (Side → Lns) → ℝ × ℝ := fun l => ((totL .left (l .left)).toReal, (totL .right (l .right)).toReal)
  have mT : Measurable T := (((measurable_totL .left).comp (measurable_pi_apply _)).ennreal_toReal).prodMk ((measurable_totL .right).comp (measurable_pi_apply _)).ennreal_toReal
  refine ci_local (Or.inr rfl) (measurable_l1 (measurable_node s _)) (measurable_r1 (measurable_node s _))
    (fun j => (measurable_ko _ _).comp ((measurable_pi_apply j.2).comp (measurable_pi_apply j.1))) hc mT ?_ S F g hg hF
  filter_upwards [node_ok c2 s hσ] with x hx
  have h1 := hx.tot.1
  exact Prod.ext (congrArg ENNReal.toReal (h1 .left)) (congrArg ENNReal.toReal (h1 .right))

/-- A disk is kept. -/
theorem test_cell (s : Side) (σ : List ℕ) (S : Finset (Side × ℕ)) (F : Side × ℕ → Option Duo → ℝ≥0∞) (g : (Side → Lns) → ℝ≥0∞)
    (hF : ∀ j, Measurable (F j)) :
    ∀ᵐ p ∂rho 2, Test (kd 2 (St (s, false, σ)) p) (fun x => lam' (s, false, σ) (some x)) (fun q x => re (s, false, σ) q (some x)) (kq (s, false, σ)) S F g := by
  filter_upwards [kd_sl (b := St (s, false, σ)) (Or.inl rfl)] with p hp
  let ℓ : Side → Lns := fun s' k => if s' = s ∧ k = 0 then some (0, p) else none
  have e1 : ∀ x : Duo, sideLens 2 x.1 = p → lam' (s, false, σ) (some x) = ℓ := fun x hx => by
    funext s' k
    show (rr (s, false, σ) (some x) s' k).map _ = _
    by_cases h : s' = s ∧ k = 0
    · simp [rr, ℓ, h, hx]
    · simp only [rr, ℓ, h, ite_false, Bool.false_eq_true]; rfl
  have e2 : ∀ (q : Side × ℕ) (x : Duo), re (s, false, σ) q (some x) = if q = (s, 0) then some x else none := fun q x => by
    by_cases h : q = (s, 0)
    · subst h; simp [re, rr]
    · have h' : ¬ (q.1 = s ∧ q.2 = 0) := fun hh => h (Prod.ext hh.1 hh.2)
      simp only [re, rr, h, h', ite_false, Bool.false_eq_true]; rfl
  have e3 : ∀ q : Side × ℕ, ∫⁻ y, F q y ∂kq (s, false, σ) q ℓ = if q = (s, 0) then ∫⁻ x, F q (some x) ∂kd 2 (St (s, false, σ)) p else F q none := fun q => by
    by_cases h : q = (s, 0)
    · subst h
      have : kq (s, false, σ) (s, 0) ℓ = ko 2 (St (s, false, σ)) (some (0, p)) := by simp [kq, Wq, Sq, ℓ]
      rw [this, ko_some _ _ (hF _), ite_eq_left rfl]
    · have h' : ¬ (q.1 = s ∧ q.2 = 0) := fun hh => h (Prod.ext hh.1 hh.2)
      have : kq (s, false, σ) q ℓ = ko 2 (St (s, false, σ)) none := by simp [kq, Wq, Sq, ℓ, h']
      rw [this, ko_none _ _ (hF _), ite_eq_right h]
  have pr : ∀ a b : Side × ℕ → ℝ≥0∞, ∏ q ∈ S, (if q = (s, 0) then a q else b q) = (∏ q ∈ S.erase (s, 0), b q) * if (s, 0) ∈ S then a (s, 0) else 1 := fun a b => by
    by_cases h : (s, 0) ∈ S
    · rw [← Finset.prod_erase_mul S _ h, ite_eq_left h, ite_eq_left rfl]
      congr 1
      exact Finset.prod_congr rfl fun q hq => ite_eq_right (Finset.ne_of_mem_erase hq)
    · rw [ite_eq_right h, mul_one, Finset.erase_eq_of_notMem h]
      exact Finset.prod_congr rfl fun q hq => ite_eq_right fun e : q = (s, 0) => h (by rw [← e]; exact hq)
  have m0 : Measurable fun x : Duo => F (s, 0) (some x) := (hF _).comp measurable_some
  unfold Test
  have l2 : ∫⁻ x, g (lam' (s, false, σ) (some x)) * ∏ q ∈ S, F q (re (s, false, σ) q (some x)) ∂kd 2 (St (s, false, σ)) p =
      ∫⁻ x, (g ℓ * ∏ q ∈ S.erase (s, 0), F q none) * (if (s, 0) ∈ S then F (s, 0) (some x) else 1) ∂kd 2 (St (s, false, σ)) p :=
    lintegral_congr_ae (hp.mono fun x hx => by
      show g (lam' (s, false, σ) (some x)) * _ = (_ * _) * _
      rw [e1 x hx, mul_assoc, ← pr (fun q => F q (some x)) fun q => F q none]
      congr 1
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [e2]; split_ifs <;> rfl)
  have r2 : ∫⁻ x, g (lam' (s, false, σ) (some x)) * ∏ q ∈ S, ∫⁻ y, F q y ∂kq (s, false, σ) q (lam' (s, false, σ) (some x)) ∂kd 2 (St (s, false, σ)) p =
      ∫⁻ x, (g ℓ * ∏ q ∈ S.erase (s, 0), F q none) * (if (s, 0) ∈ S then ∫⁻ x, F (s, 0) (some x) ∂kd 2 (St (s, false, σ)) p else 1) ∂kd 2 (St (s, false, σ)) p :=
    lintegral_congr_ae (hp.mono fun x hx => by
      show g (lam' (s, false, σ) (some x)) * _ = (_ * _) * _
      rw [e1 x hx, mul_assoc, ← pr (fun q => ∫⁻ x, F q (some x) ∂kd 2 (St (s, false, σ)) p) fun q => F q none]
      congr 1
      exact Finset.prod_congr rfl fun q _ => e3 q)
  rw [l2, r2, lintegral_const, measure_univ, mul_one]
  split_ifs
  · exact lintegral_const_mul _ m0
  · simp

end CriticalFK.P467
