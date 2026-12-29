import CriticalFK.P1815Lists

/-! P1815, part 2: **the list of the points in B is independent of the sequence with these points removed** (`split_law`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815

theorem box_meas {Q : Type} [MeasurableSpace Q] {E : ℕ → Set Q} (hE : ∀ i, MeasurableSet (E i)) (m : ℕ) : MeasurableSet {l : ℕ → Q | ∀ i < m, l i ∈ E i} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (measurable_pi_apply k) (hE k)

/-- Finite measures on sequences are determined by boxes of the first entries. -/
theorem box_ext {Q : Type} [MeasurableSpace Q] {μ ν : Measure (ℕ → Q)} [IsFiniteMeasure μ]
    (h : ∀ (m : ℕ) (E : ℕ → Set Q), (∀ i, MeasurableSet (E i)) → μ {l | ∀ i < m, l i ∈ E i} = ν {l | ∀ i < m, l i ∈ E i}) : μ = ν := by
  refine ext_of_generate_finite (squareCylinders (fun _ : ℕ => {s : Set Q | MeasurableSet s})) (generateFrom_squareCylinders).symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) fun _ => MeasurableSet.univ) ?_ ?_
  · rintro _ ⟨s,B,hB,rfl⟩
    have hB' : ∀ i, MeasurableSet (B i) := fun i => hB i (mem_univ i)
    have e : (s : Set ℕ).pi B = {l | ∀ i < s.sup id + 1, l i ∈ (if i ∈ s then B i else univ)} := by
      ext l
      constructor
      · intro hl i _
        split_ifs with hi
        · exact hl i hi
        · trivial
      · intro hl i hi
        have := hl i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
        rwa [ite_eq_left (show i ∈ s from hi)] at this
    rw [e]
    refine h _ (fun i => if i ∈ s then B i else univ) fun i => ?_
    split_ifs
    · exact hB' i
    · exact MeasurableSet.univ
  · have := h 0 (fun _ => univ) fun _ => MeasurableSet.univ
    simpa using this

variable {S : Type} [MeasurableSpace S] (e₀ : S) {B : Set S} (p : Measure S) [IsProbabilityMeasure p]

/-- First m entries of the masked sequence and first n entries of the list in B. -/
def Ev (B : Set S) (m n : ℕ) (E D : ℕ → Set (Bool × S)) : Set (ℕ → S) :=
  {x | (∀ i < m, mask e₀ B (code x) i ∈ E i) ∧ ∀ k < n, sub e₀ B (code x) k ∈ D k}

variable {E D : ℕ → Set (Bool × S)}

theorem ev_meas (hB : MeasurableSet B) (hE : ∀ i, MeasurableSet (E i)) (hD : ∀ i, MeasurableSet (D i)) (m n : ℕ) : MeasurableSet (Ev e₀ B m n E D) :=
  (((mask_meas e₀ hB).comp code_meas) (box_meas hE m)).inter (((sub_meas e₀ hB).comp code_meas) (box_meas hD n))

omit [MeasurableSpace S] in
theorem mask_tail (x : ℕ → S) (i : ℕ) : mask e₀ B (code x) (i + 1) = mask e₀ B (code (tail x)) i := rfl

omit [MeasurableSpace S] in
theorem forall_succ {P : ℕ → Prop} {m : ℕ} : (∀ i < m + 1, P i) ↔ P 0 ∧ ∀ i < m, P (i + 1) := by
  constructor
  · exact fun h => ⟨h 0 (by omega),fun i hi => h _ (by omega)⟩
  · rintro ⟨h0,h⟩ (_ | i) hi
    · exact h0
    · exact h i (by omega)

theorem two_rects {T : Set (ℕ → S)} {X Y : Set S} {F G : Set (ℕ → S)} (hB : MeasurableSet B) (hX : MeasurableSet X) (hY : MeasurableSet Y) (hF : MeasurableSet F) (hG : MeasurableSet G)
    (h : ∀ x, x ∈ T ↔ (x 0 ∈ B ∩ X ∧ tail x ∈ F) ∨ (x 0 ∈ Bᶜ ∩ Y ∧ tail x ∈ G)) :
    (Measure.infinitePi fun _ : ℕ => p) T = p (B ∩ X) * (Measure.infinitePi fun _ : ℕ => p) F + p (Bᶜ ∩ Y) * (Measure.infinitePi fun _ : ℕ => p) G := by
  have mt : Measurable fun x : ℕ → S => (x 0,tail x) := (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun i => measurable_pi_apply (i + 1))
  have mG : MeasurableSet ((Bᶜ ∩ Y) ×ˢ G) := (hB.compl.inter hY).prod hG
  rw [← Measure.prod_prod, ← Measure.prod_prod, ← measure_union ?_ mG, ← cons_law, Measure.map_apply mt (((hB.inter hX).prod hF).union mG)]
  · congr 1
    ext x; exact h x
  · exact disjoint_left.2 fun z h1 h2 => h2.1.1 h1.1.1

theorem step_zero (hB : MeasurableSet B) (hE : ∀ i, MeasurableSet (E i)) (hD : ∀ i, MeasurableSet (D i)) (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ => p) (Ev e₀ B (m + 1) 0 E D) =
      ((if (false,e₀) ∈ E 0 then p B else 0) + p (Bᶜ ∩ (fun s => (true,s)) ⁻¹' E 0)) * (Measure.infinitePi fun _ : ℕ => p) (Ev e₀ B m 0 (fun i => E (i + 1)) D) := by
  have h := two_rects p (T := Ev e₀ B (m + 1) 0 E D) (X := {_s | (false,e₀) ∈ E 0}) (Y := (fun s => (true,s)) ⁻¹' E 0) hB (MeasurableSet.const _)
    (measurable_prodMk_left (hE 0)) (ev_meas e₀ hB (fun i => hE (i + 1)) hD m 0) (ev_meas e₀ hB (fun i => hE (i + 1)) hD m 0) fun x => by
      simp only [Ev, mem_ofPred_eq, forall_succ, mask_tail, mem_inter_iff, mem_preimage, mem_compl_iff]
      by_cases hx : x 0 ∈ B
      · have : mask e₀ B (code x) 0 = (false,e₀) := ite_eq_left ⟨rfl,hx⟩
        rw [this]; simp [hx]
      · have : mask e₀ B (code x) 0 = (true,x 0) := ite_eq_right fun h => hx h.2
        rw [this]; simp [hx]
  rw [h, add_mul]
  congr 2
  split_ifs with h0 <;> simp [h0]

theorem step_succ (hB : MeasurableSet B) (hE : ∀ i, MeasurableSet (E i)) (hD : ∀ i, MeasurableSet (D i)) (m n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => p) (Ev e₀ B (m + 1) (n + 1) E D) =
      (if (false,e₀) ∈ E 0 then p (B ∩ (fun s => (true,s)) ⁻¹' D 0) else 0) * (Measure.infinitePi fun _ : ℕ => p) (Ev e₀ B m n (fun i => E (i + 1)) fun k => D (k + 1)) +
      p (Bᶜ ∩ (fun s => (true,s)) ⁻¹' E 0) * (Measure.infinitePi fun _ : ℕ => p) (Ev e₀ B m (n + 1) (fun i => E (i + 1)) D) := by
  have h := two_rects p (T := Ev e₀ B (m + 1) (n + 1) E D) (X := {_s | (false,e₀) ∈ E 0} ∩ (fun s => (true,s)) ⁻¹' D 0) (Y := (fun s => (true,s)) ⁻¹' E 0) hB
    ((MeasurableSet.const _).inter (measurable_prodMk_left (hD 0)))
    (measurable_prodMk_left (hE 0)) (ev_meas e₀ hB (fun i => hE (i + 1)) (fun i => hD (i + 1)) m n) (ev_meas e₀ hB (fun i => hE (i + 1)) hD m (n + 1)) fun x => by
      simp only [Ev, mem_ofPred_eq, forall_succ (m := m), mask_tail, mem_inter_iff, mem_preimage, mem_compl_iff]
      by_cases hx : x 0 ∈ B
      · have : mask e₀ B (code x) 0 = (false,e₀) := ite_eq_left ⟨rfl,hx⟩
        obtain ⟨h1,h2⟩ := sub_in e₀ hx
        rw [this, forall_succ (m := n), h1]
        simp only [h2, hx, true_and, not_true_eq_false, false_and, or_false]
        tauto
      · have : mask e₀ B (code x) 0 = (true,x 0) := ite_eq_right fun h => hx h.2
        rw [this, sub_out e₀ hx]; simp only [hx, false_and, not_false_eq_true, true_and, false_or]; tauto
  rw [h]
  congr 2
  split_ifs with h0 <;> simp [h0]

theorem cond_eq (hB : MeasurableSet B) (h0 : p B ≠ 0) (X : Set S) : p (B ∩ X) = p B * p[|B] X := by
  rw [cond_apply hB, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

theorem solve {f a b c : ℝ≥0∞} (hf : f ≤ 1) (hb : b ≠ 0) (hbc : b + c = 1) (h : f = b * a + c * f) : f = a := by
  have hf' : f ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hf
  have hc : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hbc ▸ le_add_self)
  have hb' : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hbc ▸ le_self_add)
  have h1 : b * f + c * f = b * a + c * f := by rw [← add_mul, hbc, one_mul]; exact h
  have h2 := (ENNReal.add_left_inj (ENNReal.mul_ne_top hc hf')).1 h1
  exact (ENNReal.mul_right_inj hb hb').1 h2

theorem list_only (hB : MeasurableSet B) (h0 : p B ≠ 0) (n : ℕ) : ∀ D : ℕ → Set (Bool × S), (∀ i, MeasurableSet (D i)) →
    (Measure.infinitePi fun _ : ℕ => p) (Ev e₀ B 0 n (fun _ => univ) D) = ∏ k ∈ Finset.range n, p[|B] ((fun s => (true,s)) ⁻¹' D k) := by
  induction n with
  | zero => intro D _; simp [Ev]
  | succ n ih =>
    intro D hD
    have h := step_succ e₀ p (E := fun _ => univ) hB (fun _ => MeasurableSet.univ) hD 0 n
    have e : Ev e₀ B (0 + 1) (n + 1) (fun _ => univ) D = Ev e₀ B 0 (n + 1) (fun _ => univ) D := by ext x; simp [Ev]
    rw [e, ih _ fun i => hD (i + 1)] at h
    simp only [mem_univ, ite_true, preimage_univ, inter_univ] at h
    rw [cond_eq p hB h0, mul_assoc] at h
    rw [Finset.prod_range_succ', mul_comm]
    exact solve prob_le_one h0 (prob_add_prob_compl hB) h

theorem box_law (hB : MeasurableSet B) (h0 : p B ≠ 0) (m : ℕ) : ∀ (n : ℕ) (E D : ℕ → Set (Bool × S)), (∀ i, MeasurableSet (E i)) → (∀ i, MeasurableSet (D i)) →
    (Measure.infinitePi fun _ : ℕ => p) (Ev e₀ B m n E D) =
      (Measure.infinitePi fun _ : ℕ => p) (Ev e₀ B m 0 E D) * ∏ k ∈ Finset.range n, p[|B] ((fun s => (true,s)) ⁻¹' D k) := by
  induction m with
  | zero =>
    intro n E D _ hD
    have e : ∀ n, Ev e₀ B 0 n E D = Ev e₀ B 0 n (fun _ => univ) D := fun n => by ext x; simp [Ev]
    rw [e, e, list_only e₀ p hB h0 n D hD, list_only e₀ p hB h0 0 D hD]; simp
  | succ m ih =>
    intro n E D hE hD
    cases n with
    | zero => simp
    | succ n =>
      have h0' : ∀ D' : ℕ → Set (Bool × S), Ev e₀ B m 0 (fun i => E (i + 1)) D' = Ev e₀ B m 0 (fun i => E (i + 1)) D := fun D' => by ext x; simp [Ev]
      rw [step_succ e₀ p hB hE hD, step_zero e₀ p hB hE hD, ih n _ _ (fun i => hE (i + 1)) fun i => hD (i + 1), ih (n + 1) _ _ (fun i => hE (i + 1)) hD, h0',
        cond_eq p hB h0, Finset.prod_range_succ']
      split_ifs <;> ring

/-- **The list in B and the rest.** -/
theorem split_law (hB : MeasurableSet B) (h0 : p B ≠ 0) :
    (Measure.infinitePi fun _ : ℕ => p).map (fun x => (mask e₀ B (code x),sub e₀ B (code x))) =
      ((Measure.infinitePi fun _ : ℕ => p).map fun x => mask e₀ B (code x)).prod (listLaw p B) := by
  have ip := cond_isProbabilityMeasure h0
  have m1 : Measurable fun x : ℕ → S => mask e₀ B (code x) := (mask_meas e₀ hB).comp code_meas
  have m2 : Measurable fun x : ℕ → S => sub e₀ B (code x) := (sub_meas e₀ hB).comp code_meas
  have i1 : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ => p).map fun x => mask e₀ B (code x)) := (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure (listLaw p B) := (Measure.isProbabilityMeasure_map_iff code_meas.aemeasurable).2 inferInstance
  let P := Measure.infinitePi fun _ : ℕ => p
  -- boxes for the list, any event for the rest
  have k1 : ∀ (n : ℕ) (D : ℕ → Set (Bool × S)), (∀ i, MeasurableSet (D i)) → ∀ X : Set (Lst S), MeasurableSet X →
      P ((fun x => mask e₀ B (code x)) ⁻¹' X ∩ (fun x => sub e₀ B (code x)) ⁻¹' {l | ∀ k < n, l k ∈ D k}) = P.map (fun x => mask e₀ B (code x)) X * listLaw p B {l | ∀ k < n, l k ∈ D k} := by
    intro n D hD X hX
    have mD := m2 (box_meas hD n)
    have e : (P.restrict ((fun x => sub e₀ B (code x)) ⁻¹' {l | ∀ k < n, l k ∈ D k})).map (fun x => mask e₀ B (code x)) =
        listLaw p B {l | ∀ k < n, l k ∈ D k} • P.map (fun x => mask e₀ B (code x)) := by
      refine box_ext fun m E hE => ?_
      rw [Measure.map_apply m1 (box_meas hE m), Measure.restrict_apply (m1 (box_meas hE m)), Measure.smul_apply, Measure.map_apply m1 (box_meas hE m), list_box h0 hD, smul_eq_mul, mul_comm]
      have h := box_law e₀ p hB h0 m n E D hE hD
      have e0 : Ev e₀ B m 0 E D = (fun x => mask e₀ B (code x)) ⁻¹' {l | ∀ i < m, l i ∈ E i} := by ext x; simp [Ev]
      rw [e0] at h
      exact h
    have := congrArg (fun μ : Measure (Lst S) => μ X) e
    rw [Measure.map_apply m1 hX, Measure.restrict_apply (m1 hX), Measure.smul_apply, smul_eq_mul, mul_comm] at this
    exact this
  symm
  refine Measure.prod_eq fun X Y hX hY => ?_
  rw [Measure.map_apply (m1.prodMk m2) (hX.prod hY)]
  have e : (P.restrict ((fun x => mask e₀ B (code x)) ⁻¹' X)).map (fun x => sub e₀ B (code x)) = P.map (fun x => mask e₀ B (code x)) X • listLaw p B := by
    refine box_ext fun n D hD => ?_
    rw [Measure.map_apply m2 (box_meas hD n), Measure.restrict_apply (m2 (box_meas hD n)), Measure.smul_apply, inter_comm, k1 n D hD X hX, smul_eq_mul]
  have := congrArg (fun μ : Measure (Lst S) => μ Y) e
  rw [Measure.map_apply m2 hY, Measure.restrict_apply (m2 hY), Measure.smul_apply, smul_eq_mul, inter_comm] at this
  exact this

end CriticalFK.P1815
#print axioms CriticalFK.P1815.split_law
