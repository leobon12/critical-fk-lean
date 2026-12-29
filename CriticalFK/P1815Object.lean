import CriticalFK.P1815Blocks

/-! P1815, part 4: **the seeds of one random object at finitely many (window, level) are independent and uniform**, for a list of independent points (`list_free`) and for one
point (`point_free`). The windows i are disjoint, the levels A i k of a window grow with k. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815

variable {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {I : Type}

/-- Disjoint windows with growing levels. -/
structure Grid (A : I → ℕ → Set S) : Prop where
  meas : ∀ i k, MeasurableSet (A i k)
  mono : ∀ i {k l}, k ≤ l → A i k ⊆ A i l
  disj : ∀ i j k l, i ≠ j → Disjoint (A i k) (A j l)

/-- The level before. -/
def prev (B : ℕ → Set S) : ℕ → Set S
  | 0 => ∅
  | k + 1 => B k

variable {A : I → ℕ → Set S} (G : Grid A) (e₀ : S)

omit [StandardBorelSpace S] in
include G in
theorem Grid.prev_meas (i : I) (k : ℕ) : MeasurableSet (prev (A i) k) := by
  cases k with
  | zero => exact MeasurableSet.empty
  | succ k => exact G.meas i k
omit [StandardBorelSpace S] in
include G in
theorem Grid.prev_sub (i : I) (k : ℕ) : prev (A i) k ⊆ A i k := by
  cases k with
  | zero => exact empty_subset _
  | succ k => exact G.mono i (Nat.le_succ k)
omit [StandardBorelSpace S] in
include G in
theorem Grid.sub_prev (i : I) {k l : ℕ} (h : k < l) : A i k ⊆ prev (A i) l := by
  cases l with
  | zero => omega
  | succ l => exact G.mono i (Nat.le_of_lt_succ h)

variable (T : ∀ i k, TBlock e₀ (prev (A i) k)) (P : ∀ i k, SBlock e₀ (prev (A i) k))

/-- Law of the seed number (i,k) of a list l, for an object with length ν. -/
def tlaw (ν : Measure S) (i : I) (k : ℕ) (l : Lst S) : Measure ℝ := (T i k).H ((ν.restrict (A i k),sub e₀ (prev (A i) k) l),sub e₀ (A i k) l)
/-- Law of the seed number (i,k) of a point x. -/
def plaw (ν : Measure S) (i : I) (k : ℕ) (x : S) : Measure ℝ := if x ∈ A i k then (P i k).H (ν.restrict (A i k),x) else lam

include G in
theorem tlaw_meas (ν : Measure S) (i : I) (k : ℕ) {C : Set ℝ} (hC : MeasurableSet C) : Measurable fun l : Lst S => tlaw e₀ T ν i k l C :=
  ((T i k).H.measurable_coe hC).comp ((measurable_const.prodMk (sub_meas e₀ (G.prev_meas i k))).prodMk (sub_meas e₀ (G.meas i k)))

omit [StandardBorelSpace S] in
include G in
theorem plaw_meas (ν : Measure S) (i : I) (k : ℕ) {C : Set ℝ} (hC : MeasurableSet C) : Measurable fun x : S => plaw e₀ P ν i k x C := by
  have e : (fun x : S => plaw e₀ P ν i k x C) = fun x => if x ∈ A i k then (P i k).H (ν.restrict (A i k),x) C else lam C := by
    funext x; unfold plaw; split_ifs <;> rfl
  rw [e]
  exact Measurable.ite (G.meas i k) (((P i k).H.measurable_coe hC).comp (by fun_prop)) measurable_const

section List
variable {ν : Measure S} [IsFiniteMeasure ν] {J : Type} (g : J → I × ℕ) {C : J → Set ℝ} (hC : ∀ j, MeasurableSet (C j))
include G hC

theorem tlaw_sub {i : I} {k : ℕ} {B : Set S} (h : A i k ⊆ B) (l : Lst S) : tlaw e₀ T ν i k (sub e₀ B l) = tlaw e₀ T ν i k l := by
  unfold tlaw; rw [sub_sub e₀ h, sub_sub e₀ ((G.prev_sub i k).trans h)]

theorem tlaw_mask {i : I} {k : ℕ} {B : Set S} (h : Disjoint (A i k) B) (l : Lst S) : tlaw e₀ T ν i k (mask e₀ B l) = tlaw e₀ T ν i k l := by
  unfold tlaw; rw [sub_mask e₀ h, sub_mask e₀ (h.mono_left (G.prev_sub i k))]

/-- **Lists**: seeds at different places are independent and uniform. -/
theorem list_free (F : Finset J) (hg : InjOn g F) (h0 : ∀ j ∈ F, ν (A (g j).1 (g j).2) ≠ 0) :
    ∫⁻ l, ∏ j ∈ F, tlaw e₀ T ν (g j).1 (g j).2 l (C j) ∂lists e₀ ν = ∏ j ∈ F, lam (C j) := by
  induction F using Finset.induction_on_max_value (fun j => (g j).2) with
  | empty => simp
  | insert a F ha hmax ih =>
    rcases hga : g a with ⟨i,k⟩
    have hka : (g a).2 = k := by rw [hga]
    have hi : (g a).1 = i := by rw [hga]
    have hF : ∀ j ∈ F, (g j).1 ≠ i ∨ ((g j).1 = i ∧ (g j).2 < k) := fun j hj => by
      by_cases h1 : (g j).1 = i
      · refine Or.inr ⟨h1,lt_of_le_of_ne (hka ▸ hmax j hj) fun h2 => ha ?_⟩
        have : j = a := hg (Finset.mem_coe.2 (Finset.mem_insert_of_mem hj)) (Finset.mem_coe.2 (Finset.mem_insert_self a F)) (by rw [hga]; exact Prod.ext h1 h2)
        exact this ▸ hj
      · exact Or.inl h1
    let B := A i k
    have hB : MeasurableSet B := G.meas i k
    have hν : ν B ≠ 0 := by have := h0 a (Finset.mem_insert_self a F); rwa [hga] at this
    obtain ⟨n1,n2⟩ := nrm_cond e₀ hν
    let Φ : Lst S × Lst S → ℝ≥0∞ := fun r => ∏ j ∈ F, tlaw e₀ T ν (g j).1 (g j).2 (if (g j).1 = i then r.2 else r.1) (C j)
    have mΦ : Measurable Φ := Finset.measurable_prod _ fun j _ => by
      split_ifs
      · exact (tlaw_meas G e₀ T ν _ _ (hC j)).comp measurable_snd
      · exact (tlaw_meas G e₀ T ν _ _ (hC j)).comp measurable_fst
    have eΦ : ∀ l : Lst S, ∏ j ∈ F, tlaw e₀ T ν (g j).1 (g j).2 l (C j) = Φ (mask e₀ B l,sub e₀ (prev (A i) k) (sub e₀ B l)) := fun l => by
      refine Finset.prod_congr rfl fun j hj => ?_
      rcases hF j hj with h | ⟨h1,h2⟩
      · rw [ite_eq_right h, tlaw_mask G e₀ T hC (G.disj _ _ _ _ h)]
      · rw [ite_eq_left h1]
        have h3 : A (g j).1 (g j).2 ⊆ prev (A i) k := by rw [h1]; exact G.sub_prev i h2
        rw [tlaw_sub G e₀ T hC h3, tlaw_sub G e₀ T hC (h3.trans (G.prev_sub i k))]
    let Ψ : Lst S × Lst S → ℝ≥0∞ := fun r => Φ (r.1,sub e₀ (prev (A i) k) r.2) * (T i k).H ((ν.restrict B,sub e₀ (prev (A i) k) r.2),r.2) (C a)
    have mp := sub_meas e₀ (G.prev_meas i k)
    have mΦ' : Measurable fun r : Lst S × Lst S => Φ (r.1,sub e₀ (prev (A i) k) r.2) := mΦ.comp (measurable_fst.prodMk (mp.comp measurable_snd))
    have mΨ : Measurable Ψ := mΦ'.mul (((T i k).H.measurable_coe (hC a)).comp ((measurable_const.prodMk (mp.comp measurable_snd)).prodMk measurable_snd))
    have key : ∀ φ : Lst S × Lst S → ℝ≥0∞, Measurable φ → ∫⁻ l, φ (mask e₀ B l,sub e₀ B l) ∂lists e₀ ν =
        ∫⁻ m, ∫⁻ l, φ (m,l) ∂lists e₀ (ν.restrict B) ∂((Measure.infinitePi fun _ : ℕ => nrm e₀ ν).map fun x => mask e₀ B (code x)) := fun φ hφ => by
      have h1 := split_law e₀ (nrm e₀ ν) hB n2
      have m1 : Measurable fun x : ℕ → S => (mask e₀ B (code x),sub e₀ B (code x)) := ((mask_meas e₀ hB).comp code_meas).prodMk ((sub_meas e₀ hB).comp code_meas)
      have h2 := congrArg (fun μ => ∫⁻ r, φ r ∂μ) h1
      have e2 : listLaw (nrm e₀ ν) B = lists e₀ (ν.restrict B) := by unfold listLaw lists; rw [n1]
      rw [e2] at h2
      rw [lintegral_map hφ m1, lintegral_prod _ hφ.aemeasurable] at h2
      rw [← h2]
      have m2 : Measurable fun l : Lst S => φ (mask e₀ B l,sub e₀ B l) := hφ.comp ((mask_meas e₀ hB).prodMk (sub_meas e₀ hB))
      unfold lists
      rw [lintegral_map m2 code_meas]
    have e1 : ∀ l : Lst S, ∏ j ∈ insert a F, tlaw e₀ T ν (g j).1 (g j).2 l (C j) = Ψ (mask e₀ B l,sub e₀ B l) := fun l => by
      rw [Finset.prod_insert ha, eΦ l, mul_comm]
      change _ * tlaw e₀ T ν (g a).1 (g a).2 l (C a) = _ * _
      congr 1
      rw [hga]
      unfold tlaw
      rw [sub_sub e₀ (G.prev_sub i k)]
    have e2 : ∀ m : Lst S, ∫⁻ l, Ψ (m,l) ∂lists e₀ (ν.restrict B) = lam (C a) * ∫⁻ l, Φ (m,sub e₀ (prev (A i) k) l) ∂lists e₀ (ν.restrict B) := fun m =>
      (T i k).free (ν.restrict B) (fun l => Φ (m,l)) (mΦ.comp measurable_prodMk_left) (C a) (hC a)
    have mI : Measurable fun m : Lst S => ∫⁻ l, Φ (m,sub e₀ (prev (A i) k) l) ∂lists e₀ (ν.restrict B) := mΦ'.lintegral_prod_right'
    rw [lintegral_congr e1, key Ψ mΨ, lintegral_congr e2, lintegral_const_mul _ mI, ← key _ mΦ', Finset.prod_insert ha,
      ← ih (hg.mono (Finset.coe_subset.2 (Finset.subset_insert a F))) fun j hj => h0 j (Finset.mem_insert_of_mem hj)]
    congr 1
    exact lintegral_congr fun l => (eΦ l).symm

/-- **Points**: seeds at different places are independent and uniform. -/
theorem point_free (F : Finset J) (hg : InjOn g F) (h0 : ∀ j ∈ F, ν (A (g j).1 (g j).2) ≠ 0) :
    ∫⁻ x, ∏ j ∈ F, plaw e₀ P ν (g j).1 (g j).2 x (C j) ∂nrm e₀ ν = ∏ j ∈ F, lam (C j) := by
  induction F using Finset.induction_on_min_value (fun j => (g j).2) with
  | empty => simp
  | insert a F ha hmin ih =>
    rcases hga : g a with ⟨i,k⟩
    have hka : (g a).2 = k := by rw [hga]
    have hF : ∀ j ∈ F, (g j).1 ≠ i ∨ ((g j).1 = i ∧ k < (g j).2) := fun j hj => by
      by_cases h1 : (g j).1 = i
      · refine Or.inr ⟨h1,lt_of_le_of_ne (hka ▸ hmin j hj) fun h2 => ha ?_⟩
        have : j = a := hg (Finset.mem_coe.2 (Finset.mem_insert_of_mem hj)) (Finset.mem_coe.2 (Finset.mem_insert_self a F)) (by rw [hga]; exact Prod.ext h1 h2.symm)
        exact this ▸ hj
      · exact Or.inl h1
    let B := A i k
    have hB : MeasurableSet B := G.meas i k
    have hν : ν B ≠ 0 := by have := h0 a (Finset.mem_insert_self a F); rwa [hga] at this
    obtain ⟨n1,n2⟩ := nrm_cond e₀ hν
    let Φ : S → ℝ≥0∞ := fun x => ∏ j ∈ F, plaw e₀ P ν (g j).1 (g j).2 x (C j)
    have mΦ : Measurable Φ := Finset.measurable_prod _ fun j _ => plaw_meas G e₀ P ν _ _ (hC j)
    -- the other seeds do not distinguish the points of B
    have flat : ∀ x ∈ B, ∀ y ∈ B, Φ x = Φ y := fun x hx y hy => Finset.prod_congr rfl fun j hj => by
      rcases hF j hj with h | ⟨h1,h2⟩
      · have hd := G.disj _ _ (g j).2 k h
        unfold plaw
        rw [ite_eq_right fun h' => disjoint_left.1 hd h' hx, ite_eq_right fun h' => disjoint_left.1 hd h' hy]
      · have hs : B ⊆ prev (A (g j).1) (g j).2 := by rw [h1]; exact G.sub_prev i h2
        unfold plaw
        rw [ite_eq_left (G.prev_sub _ _ (hs hx)), ite_eq_left (G.prev_sub _ _ (hs hy)), (P _ _).flat _ x (hs hx) y (hs hy)]
    have mpl := plaw_meas G e₀ P ν i k (hC a)
    have hin : ∫⁻ x in B, plaw e₀ P ν i k x (C a) ∂nrm e₀ ν = nrm e₀ ν B * lam (C a) := by
      have h1 : ∫⁻ x in B, plaw e₀ P ν i k x (C a) ∂nrm e₀ ν = ∫⁻ x in B, (P i k).H (ν.restrict B,x) (C a) ∂nrm e₀ ν := setLIntegral_congr_fun hB fun x hx => by
        simp only [plaw]; rw [ite_eq_left hx]
      have h2 : (nrm e₀ ν).restrict B = nrm e₀ ν B • nrm e₀ (ν.restrict B) := by
        rw [← n1]; unfold ProbabilityTheory.cond
        rw [smul_smul, ENNReal.mul_inv_cancel n2 (measure_ne_top _ _), one_smul]
      rw [h1, h2, lintegral_smul_measure, (P i k).free _ _ (hC a), smul_eq_mul]
    have main : ∫⁻ x, plaw e₀ P ν i k x (C a) * Φ x ∂nrm e₀ ν = lam (C a) * ∫⁻ x, Φ x ∂nrm e₀ ν := by
      rw [← lintegral_add_compl _ hB, ← lintegral_add_compl Φ hB, mul_add]
      congr 1
      · have hne : B.Nonempty := nonempty_of_measure_ne_zero hν
        obtain ⟨y,hy⟩ := hne
        rw [setLIntegral_congr_fun hB (g := fun x => plaw e₀ P ν i k x (C a) * Φ y) (fun x hx => by simp only; rw [flat x hx y hy]),
          setLIntegral_congr_fun hB (g := fun _ => Φ y) (fun x hx => flat x hx y hy), lintegral_mul_const _ mpl, hin, setLIntegral_const]
        ring
      · rw [setLIntegral_congr_fun hB.compl (g := fun x => lam (C a) * Φ x) (fun x hx => by simp only [plaw]; rw [ite_eq_right hx]), lintegral_const_mul _ mΦ]
    rw [Finset.prod_insert ha, ← ih (hg.mono (Finset.coe_subset.2 (Finset.subset_insert a F))) fun j hj => h0 j (Finset.mem_insert_of_mem hj), ← main]
    refine lintegral_congr fun x => ?_
    rw [Finset.prod_insert ha, hga]

end List

end CriticalFK.P1815
#print axioms CriticalFK.P1815.list_free
#print axioms CriticalFK.P1815.point_free
