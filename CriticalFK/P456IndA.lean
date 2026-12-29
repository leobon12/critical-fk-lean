import CriticalFK.P456Nest

/-! # P456. Induction over the levels: the first level, one product test -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (Masses IsBridge IsCauchySide bridgeLaw Nest LChain)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {μ : Measure SP} {M : ℝ × ℝ → Measure SP} {e : E} {σ : List ℕ} {k n : ℕ}

/-- The lengths up to level `n`. -/
def Pn (n : ℕ) (e : E) : (ℝ × ℝ) × Nest := (e.1, (Nn e).upToLevel n)
lemma meas_Pn (n : ℕ) : Measurable (Pn n) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun σ => ?_)
  unfold Nest.upToLevel
  split_ifs
  · exact meas_Nn σ
  · exact measurable_const
lemma Pn_apply (h : σ.length ≤ n) : (Pn n e).2 σ = Nn e σ := ite_eq_left h

/-- The insides at level `n` are, given the lengths up to level `n`, independent with the means `Kh`. -/
def HI (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ) (M : ℝ × ℝ → Measure SP) (n : ℕ) : Prop := ∀ (S : Finset (List ℕ)), (∀ σ ∈ S, σ.length = n) →
  ∀ h : List ℕ → E → ℝ≥0∞, (∀ σ, Measurable (h σ)) → (∀ σ e, h σ e ≤ 1) → ∀ G : (ℝ × ℝ) × Nest → ℝ≥0∞, Measurable G →
    ∫⁻ e, G (Pn n e) * ∏ σ ∈ S, (Nd e σ).elim 1 (fun z => h σ z.2.2) ∂bridgeLaw n1 M =
      ∫⁻ e, G (Pn n e) * ∏ σ ∈ S, (Nd e σ).elim 1 (fun z => Kh n1 n3 c M (h σ) (sy z.2)) ∂bridgeLaw n1 M

/-- The family with one level. -/
def J1 (q : (ℝ × ℝ) × LChain) : (ℝ × ℝ) × Nest := (q.1, fun σ => match σ with
  | [] => some (0, q.1)
  | [k] => q.2 k
  | _ => none)
lemma meas_J1 : Measurable J1 := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun σ => ?_)
  match σ with
  | [] => exact MoT.S06P1B.measurable_some'.comp (by fun_prop)
  | [k] => exact (measurable_pi_apply k).comp measurable_snd
  | _ :: _ :: _ => exact measurable_const

lemma Pn_one (e : E) : Pn 1 e = J1 (e.1, rw' false e) := by
  refine Prod.ext rfl (funext fun σ => ?_)
  match σ with
  | [] => rfl
  | [k] => rfl
  | a :: b :: σ =>
    have h : ¬ (a :: b :: σ).length ≤ 1 := not_le.2 (Nat.succ_lt_succ (Nat.succ_pos _))
    change (if (a :: b :: σ).length ≤ 1 then Nn e (a :: b :: σ) else none) = none
    rw [ite_eq_right h]

section
variable (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M)
include h1 h2 hμ hm hb

theorem HI_one : HI n1 n3 c M 1 := by
  intro S hS h hh hh1 G hG
  set A := S.image List.headI with hA
  have hSA : S = A.image fun k => [k] := by
    ext τ
    simp only [hA, Finset.mem_image, exists_exists_and_eq_and]
    constructor
    · intro hτ
      obtain ⟨k, rfl⟩ := List.length_eq_one_iff.1 (hS τ hτ)
      exact ⟨[k], hτ, rfl⟩
    · rintro ⟨ρ, hρ, rfl⟩
      obtain ⟨k, rfl⟩ := List.length_eq_one_iff.1 (hS ρ hρ)
      exact hρ
  have hp : ∀ F : List ℕ → ℝ≥0∞, ∏ τ ∈ S, F τ = ∏ k ∈ A, F [k] := fun F => by
    conv_lhs => rw [hSA]
    exact Finset.prod_image fun a _ b _ hab => by simpa using hab
  simp only [hp, Pn_one]
  exact rows h1 h2 hμ hm hb false (hG.comp meas_J1) (h := fun k => h [k]) (fun k => hh _) (fun k e => hh1 _ e) A

/-- The test function of one bead: an event for the list of the lengths inside and functions of the insides. -/
def Pj (b : Bool) (C : Set LChain) (A : Finset ℕ) (q : ℕ → ℝ × E → ℝ≥0∞) (y : E) : ℝ≥0∞ :=
  C.indicator 1 (rw' b y) * ∏ k ∈ A, (dec b y k).elim 1 fun z => q k z.2

omit h1 h2 hμ hm hb in
lemma meas_Pj (b : Bool) {C : Set LChain} (hC : MeasurableSet C) (A : Finset ℕ) {q : ℕ → ℝ × E → ℝ≥0∞} (hq : ∀ k, Measurable (q k)) : Measurable (Pj b C A q) := by
  refine ((measurable_one.indicator hC).comp (meas_rw b)).mul (Finset.measurable_prod _ fun k _ => ?_)
  exact measurable_elim (measurable_pi_iff.1 (meas_dec b) k) measurable_const (f := fun _ z => q k z.2) ((hq k).comp (by fun_prop))

omit h1 h2 hμ hm hb in
lemma ind_le {X : Type*} (C : Set X) (x : X) : C.indicator (1 : X → ℝ≥0∞) x ≤ 1 := indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one

omit h1 h2 hμ hm hb in
lemma elim_le {Y : Type*} {o : Option Y} {f : Y → ℝ≥0∞} (hf : ∀ y, f y ≤ 1) : o.elim 1 f ≤ 1 := by
  cases o
  · exact le_rfl
  · exact hf _

omit h1 h2 hμ hm hb in
lemma Pj_le (b : Bool) (C : Set LChain) (A : Finset ℕ) {q : ℕ → ℝ × E → ℝ≥0∞} (hq : ∀ k y, q k y ≤ 1) (y : E) : Pj b C A q y ≤ 1 :=
  mul_le_one' (ind_le _ _) (Finset.prod_le_one' fun k _ => elim_le fun z => hq k z.2)

lemma Kh_Pj (b : Bool) {C : Set LChain} (hC : MeasurableSet C) (A : Finset ℕ) {h : ℕ → E → ℝ≥0∞} (hh : ∀ k, Measurable (h k)) (hh1 : ∀ k e, h k e ≤ 1) :
    Kh n1 n3 c M (Pj b C A fun k y => h k y.2) =ᵐ[rh n3] Kh n1 n3 c M (Pj b C A fun k y => Kh n1 n3 c M (h k) (sy y)) := by
  have a1 : ∀ k, Measurable fun y : ℝ × E => h k y.2 := fun k => (hh k).comp measurable_snd
  have a2 : ∀ k, Measurable fun y : ℝ × E => Kh n1 n3 c M (h k) (sy y) := fun k => (meas_Kh hm hb (hh k)).comp meas_sy
  refine Kh_ae hm hb (meas_Pj b hC A a1) (Pj_le b C A fun k y => hh1 k _) (meas_Pj b hC A a2) (Pj_le b C A fun k y => Kh_le _) fun g hg => ?_
  have mG : Measurable fun q : (ℝ × ℝ) × LChain => g q.1 * C.indicator 1 q.2 := (hg.comp measurable_fst).mul ((measurable_one.indicator hC).comp measurable_snd)
  have h3 := rows h1 h2 hμ hm hb b mG hh hh1 A
  simp only [mul_assoc] at h3
  exact h3

/-- One bracket of the product. -/
lemma bracket (q : List ℕ → ℝ × E → ℝ≥0∞) (hσ : σ.length = n) (C : Set LChain) (A : Finset ℕ) (e : E) :
    C.indicator (1 : LChain → ℝ≥0∞) ((Nn e).row σ) * ∏ k ∈ A, (Nd e (k :: σ)).elim 1 (fun z => q (k :: σ) z.2) =
      (Nn e σ).elim (C.indicator 1 fun _ => none) (fun _ => 1) * (Nd e σ).elim 1 fun z => Pj n.bodd C A (fun k => q (k :: σ)) z.2.2 := by
  cases hz : Nd e σ with
  | none =>
    have e1 : Nn e σ = none := by unfold Nn; rw [hz]; rfl
    rw [row_none hz, e1, Finset.prod_eq_one fun k _ => by rw [Nd_none hz]; rfl]; rfl
  | some z =>
    have e1 : Nn e σ = some (prj z) := by unfold Nn; rw [hz]; rfl
    rw [row_some hz, e1, Option.elim_some, Option.elim_some, one_mul, hσ]
    unfold Pj
    exact congrArg _ (Finset.prod_congr rfl fun k _ => by rw [Nd_cons hz, hσ])

/-- The rows of level `n`. -/
def Rn (n : ℕ) (e : E) : List ℕ → LChain := fun σ => if σ.length = n then (Nn e).row σ else fun _ => none

omit h1 h2 hμ hm hb in
lemma meas_Rn (n : ℕ) : Measurable (Rn n) := by
  refine measurable_pi_iff.2 fun σ => ?_
  unfold Rn
  split_ifs
  · exact measurable_pi_iff.2 fun k => meas_Nn (k :: σ)
  · exact measurable_const

/-- **The step for a product test.** -/
theorem HI_rect (hn : n ≠ 0) (H : HI n1 n3 c M n) {S : Finset (List ℕ)} (hS : ∀ σ ∈ S, σ.length = n + 1) {h : List ℕ → E → ℝ≥0∞} (hh : ∀ σ, Measurable (h σ))
    (hh1 : ∀ σ e, h σ e ≤ 1) {g : (ℝ × ℝ) × Nest → ℝ≥0∞} (hg : Measurable g) (P : Finset (List ℕ)) {t : List ℕ → Set LChain} (ht : ∀ σ, MeasurableSet (t σ)) :
    ∫⁻ e, g (Pn n e) * (∏ σ ∈ P, (t σ).indicator (1 : LChain → ℝ≥0∞) (Rn n e σ)) * ∏ τ ∈ S, (Nd e τ).elim 1 (fun z => h τ z.2.2) ∂bridgeLaw n1 M =
      ∫⁻ e, g (Pn n e) * (∏ σ ∈ P, (t σ).indicator (1 : LChain → ℝ≥0∞) (Rn n e σ)) * ∏ τ ∈ S, (Nd e τ).elim 1 (fun z => Kh n1 n3 c M (h τ) (sy z.2)) ∂bridgeLaw n1 M := by
  let P1 : Finset (List ℕ) := P.filter (fun σ => σ.length = n) ∪ S.image List.tail
  let t' : List ℕ → Set LChain := fun σ => if σ ∈ P then t σ else univ
  have ht' : ∀ σ, MeasurableSet (t' σ) := fun σ => by
    unfold t'; split_ifs
    · exact ht σ
    · exact .univ
  let κ : ℝ≥0∞ := ∏ σ ∈ P.filter (fun σ => ¬ σ.length = n), (t σ).indicator (1 : LChain → ℝ≥0∞) fun _ => none
  let A : List ℕ → Finset ℕ := fun σ => (S.filter fun τ => τ.tail = σ).image List.headI
  have hP1 : ∀ σ ∈ P1, σ.length = n := by
    intro σ hσ
    rcases Finset.mem_union.1 hσ with h' | h'
    · exact (Finset.mem_filter.1 h').2
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h'
      rw [List.length_tail, hS τ hτ]; rfl
  -- the box
  have b1 : ∀ e, ∏ σ ∈ P, (t σ).indicator (1 : LChain → ℝ≥0∞) (Rn n e σ) = κ * ∏ σ ∈ P1, (t' σ).indicator (1 : LChain → ℝ≥0∞) ((Nn e).row σ) := by
    intro e
    rw [← Finset.prod_filter_mul_prod_filter_not P (fun σ => σ.length = n), mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun σ hσ => by
        have : Rn n e σ = fun _ => none := ite_eq_right (Finset.mem_filter.1 hσ).2
        rw [this]
    · have hsub : P.filter (fun σ => σ.length = n) ⊆ P1 := Finset.subset_union_left
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun σ hσ => ?_
        obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hσ
        have e1 : Rn n e σ = (Nn e).row σ := ite_eq_left a2
        have e2 : t' σ = t σ := ite_eq_left a1
        rw [e1, e2]
      · intro σ hσ hσ'
        have : t' σ = univ := ite_eq_right fun h' => hσ' (Finset.mem_filter.2 ⟨h', hP1 σ hσ⟩)
        rw [this, indicator_univ]; rfl
  -- the insides, sorted by their parents
  have b2 : ∀ F : List ℕ → ℝ≥0∞, ∏ τ ∈ S, F τ = ∏ σ ∈ P1, ∏ k ∈ A σ, F (k :: σ) := by
    intro F
    have hmap : ∀ τ ∈ S, τ.tail ∈ P1 := fun τ hτ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hτ)
    rw [← Finset.prod_fiberwise_of_maps_to hmap F]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have hform : ∀ τ ∈ S.filter (fun τ => τ.tail = σ), τ = τ.headI :: σ := fun τ hτ => by
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hτ
      cases τ with
      | nil => exact absurd (hS _ a1) (by simp)
      | cons k ρ => rw [← a2]; rfl
    refine Eq.trans (Finset.prod_congr rfl fun τ hτ => by rw [← hform τ hτ]) (Finset.prod_image fun τ hτ ρ hρ h' => ?_).symm
    rw [hform τ hτ, hform ρ hρ, h']
  let G0 : (ℝ × ℝ) × Nest → ℝ≥0∞ := fun q => g q * κ * ∏ σ ∈ P1, (q.2 σ).elim ((t' σ).indicator 1 fun _ => none) fun _ => 1
  have mG0 : Measurable G0 := (hg.mul measurable_const).mul (Finset.measurable_prod _ fun σ _ =>
    measurable_elim ((measurable_pi_apply σ).comp measurable_snd) measurable_const (f := fun _ _ => 1) measurable_const)
  have b3 : ∀ (q : List ℕ → ℝ × E → ℝ≥0∞) (e : E), g (Pn n e) * (∏ σ ∈ P, (t σ).indicator (1 : LChain → ℝ≥0∞) (Rn n e σ)) * ∏ τ ∈ S, (Nd e τ).elim 1 (fun z => q τ z.2) =
      G0 (Pn n e) * ∏ σ ∈ P1, (Nd e σ).elim 1 fun z => Pj n.bodd (t' σ) (A σ) (fun k => q (k :: σ)) z.2.2 := by
    intro q e
    rw [b1, b2, ← mul_assoc, mul_assoc _ (∏ σ ∈ P1, _) (∏ σ ∈ P1, _), ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun σ hσ => bracket h1 h2 hμ hm hb q (hP1 σ hσ) (t' σ) (A σ) e, Finset.prod_mul_distrib, ← mul_assoc]
    congr 1
    refine congrArg _ (Finset.prod_congr rfl fun σ hσ => ?_)
    rw [Pn_apply (hP1 σ hσ).le]
  have a1 : ∀ τ, Measurable fun y : ℝ × E => h τ y.2 := fun τ => (hh τ).comp measurable_snd
  have a2 : ∀ τ, Measurable fun y : ℝ × E => Kh n1 n3 c M (h τ) (sy y) := fun τ => (meas_Kh hm hb (hh τ)).comp meas_sy
  have s1 := H P1 hP1 (fun σ => Pj n.bodd (t' σ) (A σ) fun k y => h (k :: σ) y.2) (fun σ => meas_Pj _ (ht' σ) _ fun k => a1 _)
    (fun σ => Pj_le _ _ _ fun k y => hh1 _ _) G0 mG0
  have s2 := H P1 hP1 (fun σ => Pj n.bodd (t' σ) (A σ) fun k y => Kh n1 n3 c M (h (k :: σ)) (sy y)) (fun σ => meas_Pj _ (ht' σ) _ fun k => a2 _)
    (fun σ => Pj_le _ _ _ fun k y => Kh_le _) G0 mG0
  rw [lintegral_congr fun e => b3 (fun τ y => h τ y.2) e, lintegral_congr fun e => b3 (fun τ y => Kh n1 n3 c M (h τ) (sy y)) e]
  refine s1.trans (Eq.trans ?_ s2.symm)
  have hK : ∀ᵐ x ∂rh n3, ∀ σ : List ℕ, Kh n1 n3 c M (Pj n.bodd (t' σ) (A σ) fun k y => h (k :: σ) y.2) x =
      Kh n1 n3 c M (Pj n.bodd (t' σ) (A σ) fun k y => Kh n1 n3 c M (h (k :: σ)) (sy y)) x :=
    ae_all_iff.2 fun σ => Kh_Pj h1 h2 hμ hm hb n.bodd (ht' σ) (A σ) (fun k => hh _) fun k e => hh1 _ e
  refine lintegral_congr_ae ((ae_nsize h1 h2 hμ hm hb hK).mono fun e he => ?_)
  refine congrArg _ (Finset.prod_congr rfl fun σ hσ => ?_)
  cases hz : Nd e σ with
  | none => rfl
  | some z =>
    have hne : σ ≠ [] := fun h' => hn (by rw [← hP1 σ hσ, h']; rfl)
    exact he σ z hne hz σ

end

end CriticalFK.P456
