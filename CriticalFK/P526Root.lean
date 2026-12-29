import CriticalFK.P388Degree
import CriticalFK.P192Placed
import CriticalFK.P84Ring
import CriticalFK.S03StatementsLeading
import CriticalFK.P191MassLimit
import CriticalFK.P526Endpoint
import CriticalFK.I01DefsPrototype

/-! P526: the loop through the root of the finite map is not macroscopic. With probability tending
to 1 the pair of its perimeters lies in no window `[a B, b B]²`. Hence `S19.MarginalVolumeTransfer`
says nothing about the two disks which `I01.rootBalancedCodes` cuts along this loop. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace CriticalFK.P526
open ST1

section Moves
variable {n : ℕ+}

/-- Relabelling of darts, orientation bits of flags fixed; the root may move. -/
def moveFlag (p : Equiv.Perm (Dart n)) : ST1.Flag n ≃ ST1.Flag n := Equiv.prodCongr p (Equiv.refl Bool)

/-- `p` carries the map `x` to the map `y`; no condition at the root. -/
structure Carries (p : Equiv.Perm (Dart n)) (x y : Decorated n) : Prop where
  flip : ∀ d, p (edgeFlip n d) = edgeFlip n (p d)
  rotation : ∀ d, p (x.1.val d) = y.1.val (p d)
  occupied : ∀ d, d.1 ∈ x.2 ↔ (p d).1 ∈ y.2

theorem Carries.symm {p : Equiv.Perm (Dart n)} {x y : Decorated n} (h : Carries p x y) :
    Carries p.symm y x where
  flip d := p.injective (by rw [h.flip, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  rotation d := p.injective (by rw [h.rotation, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  occupied d := by rw [h.occupied, Equiv.apply_symm_apply]

theorem Carries.across {p : Equiv.Perm (Dart n)} {x y : Decorated n} (h : Carries p x y) (i : Fin 3)
    (t : ST1.Flag n) : moveFlag p (ST1.across x.1.val i t) = ST1.across y.1.val i (moveFlag p t) := by
  obtain ⟨d, b⟩ := t
  have h1 : p (x.1.val.symm d) = y.1.val.symm (p d) := by
    apply y.1.val.injective
    rw [← h.rotation, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  fin_cases i
  · simp [ST1.across, moveFlag, h.flip]
  · cases b <;> simp [ST1.across, moveFlag, h.rotation, h1]
  · simp [ST1.across, moveFlag]

theorem Carries.reach {p : Equiv.Perm (Dart n)} {x y : Decorated n} (h : Carries p x y)
    {t u : ST1.Flag n} (hr : (interfaceGraph x.1.val x.2).Reachable t u) :
    (interfaceGraph y.1.val y.2).Reachable (moveFlag p t) (moveFlag p u) := by
  refine P70.reachable_map _ _ (moveFlag p) (fun a b hab => ?_) hr
  apply SimpleGraph.Adj.reachable
  have key : ∀ a b : ST1.Flag n, (ST1.across x.1.val 1 a = b ∨
      ST1.across x.1.val (if a.1.1 ∈ x.2 then 0 else 2) a = b) →
      (ST1.across y.1.val 1 (moveFlag p a) = moveFlag p b ∨
      ST1.across y.1.val (if (moveFlag p a).1.1 ∈ y.2 then 0 else 2) (moveFlag p a) = moveFlag p b) := by
    rintro a b (h1 | h1)
    · left; rw [← h.across, h1]
    · right
      have h2 : (if (moveFlag p a).1.1 ∈ y.2 then (0 : Fin 3) else 2) = if a.1.1 ∈ x.2 then 0 else 2 := by
        have h3 : (moveFlag p a).1.1 ∈ y.2 ↔ a.1.1 ∈ x.2 := (h.occupied a.1).symm
        simp only [h3]
      rw [h2, ← h.across, h1]
  exact ⟨fun hc => hab.1 ((moveFlag p).injective hc), hab.2.imp (key a b) (key b a)⟩

/-- The loop of a flag, and its two perimeters. -/
def loopAt (x : Decorated n) (t : ST1.Flag n) : Interface x.1.val x.2 :=
  (interfaceGraph x.1.val x.2).connectedComponentMk t
def perims (x : Decorated n) (L : Interface x.1.val x.2) : ℕ × ℕ :=
  (S03.bluePerimeter x L, S03.redPerimeter x L)

theorem Carries.perims {p : Equiv.Perm (Dart n)} {x y : Decorated n} (h : Carries p x y)
    (t : ST1.Flag n) : perims y (loopAt y (moveFlag p t)) = perims x (loopAt x t) := by
  have h1 : ∀ s, loopAt y (moveFlag p s) = loopAt y (moveFlag p t) ↔ loopAt x s = loopAt x t := by
    intro s
    simp only [loopAt, SimpleGraph.ConnectedComponent.eq]
    refine ⟨fun hr => ?_, h.reach⟩
    have h2 := h.symm.reach hr
    have e : ∀ s, moveFlag p.symm (moveFlag p s) = s := fun s =>
      Prod.ext (p.symm_apply_apply s.1) rfl
    rwa [e, e] at h2
  refine Prod.ext ?_ ?_
  · refine congrArg (· / 2) (Finset.card_equiv (moveFlag p) fun s => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr (h1 s).symm (h.occupied s.1)
  · refine congrArg (· / 2) (Finset.card_equiv (moveFlag p) fun s => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr (h1 s).symm (not_congr (h.occupied s.1))

variable (Q : ℕ × ℕ → Prop)

/-- Indicator that the loop of a flag has perimeters in `Q`. -/
def ind (x : Decorated n) (t : ST1.Flag n) : ℝ := if Q (perims x (loopAt x t)) then 1 else 0

theorem ind_nonneg (x : Decorated n) (t : ST1.Flag n) : 0 ≤ ind Q x t := by
  unfold ind; split_ifs <;> norm_num

theorem Carries.ind {p : Equiv.Perm (Dart n)} {x y : Decorated n} (h : Carries p x y)
    (t : ST1.Flag n) : ind Q y (moveFlag p t) = ind Q x t := by
  unfold P526.ind; rw [h.perims]

theorem carries_lab (π : Equiv.Perm (Edge n)) (ε : Edge n → Bool) (x : Decorated n) :
    Carries (P72.lab π ε) x (P388.labMap π ε x) where
  flip := P388.lab_flip π ε
  rotation := P388.labRot_apply π ε x.1.val
  occupied d := by
    change _ ↔ _ ∈ x.2.map π.toEmbedding
    rw [P72.lab_apply, Finset.mem_map_equiv]; simp

theorem carries_act (p : P72.G n) (x : Decorated n) : Carries p.1 x (P72.act p x) where
  flip := p.2.2
  rotation a := (P72.act_rot p x a).symm
  occupied a := (P72.act_mem p x a).symm

/-- Weighted sums do not depend on the dart which is the root. -/
theorem sum_root (a : Dart n) : ∑ x : Decorated n, P388.dwt x * ind Q x (a, false) =
    ∑ x : Decorated n, P388.dwt x * ind Q x (root n, false) := by
  obtain ⟨π, ε, h⟩ := P388.exists_reroot a
  rw [← Function.Bijective.sum_comp
    (Finite.injective_iff_bijective.1 (P388.labMap_injective π ε))
    (fun x : Decorated n => P388.dwt x * ind Q x (root n, false))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 := (carries_lab π ε x).ind Q (a, false)
  have h2 : moveFlag (P72.lab π ε) (a, false) = (root n, false) := Prod.ext h rfl
  rw [h2] at h1
  rw [h1]
  unfold P388.dwt weight
  rw [P388.labMap_ell]

/-- A loop has at most `2k+2l+2` flags. -/
theorem flags_le (x : Decorated n) (L : Interface x.1.val x.2) :
    (Finset.univ.filter fun t => loopAt x t = L).card ≤ 2 * (perims x L).1 + 2 * (perims x L).2 + 2 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun t => loopAt x t = L) (fun t : ST1.Flag n => t.1.1 ∈ x.2)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  change _ ≤ 2 * ((Finset.univ.filter (fun t : ST1.Flag n => loopAt x t = L ∧ t.1.1 ∈ x.2)).card / 2) +
    2 * ((Finset.univ.filter (fun t : ST1.Flag n => loopAt x t = L ∧ t.1.1 ∉ x.2)).card / 2) + 2
  omega

theorem flag_sum_le (x : Decorated n) {S : ℕ} (hS : ∀ q, Q q → q.1 + q.2 ≤ S) :
    ∑ t, ind Q x t ≤ (2 * S + 2) *
      ∑ L : Interface x.1.val x.2, if Q (perims x L) then (1:ℝ) else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := loopAt x)
    (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_le_sum fun L _ => ?_
  have h1 : ∑ t ∈ Finset.univ.filter (fun t => loopAt x t = L), ind Q x t =
      (Finset.univ.filter fun t => loopAt x t = L).card * (if Q (perims x L) then (1:ℝ) else 0) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    unfold ind; rw [(Finset.mem_filter.mp ht).2]
  rw [h1]
  split_ifs with h
  · have h2 := flags_le x L
    have h3 := hS _ h
    rw [mul_one, mul_one]
    exact_mod_cast (by omega : (Finset.univ.filter fun t => loopAt x t = L).card ≤ 2 * S + 2)
  · simp

/-- Uniform rerooting: the root loop is in `Q` at most as often as a uniform flag allows. -/
theorem root_loop_sum {S : ℕ} (hS : ∀ q, Q q → q.1 + q.2 ≤ S) :
    2 * (n:ℕ) * ∑ M : ST1.F n, P388.cw M * ind Q (representative M) (root n, false) ≤
      (2 * S + 2) * ∑ M : ST1.F n, P388.cw M *
        ∑ L : Interface (representative M).1.val (representative M).2,
          if Q (perims (representative M) L) then (1:ℝ) else 0 := by
  have hG : (0 : ℝ) < Fintype.card (P72.G n) := by exact_mod_cast P72.card_G_pos n
  have e1 := P72.sum_labelled (n := n) (R := ℝ) (fun x => P388.dwt x * ∑ t, ind Q x t)
    (fun p x => by
      rw [P388.dwt_act]
      congr 1
      rw [← Equiv.sum_comp (moveFlag p.1)]
      exact Finset.sum_congr rfl fun t _ => (carries_act p x).ind Q t)
  have e2 := P72.sum_labelled (n := n) (R := ℝ) (fun x => P388.dwt x * ind Q x (root n, false))
    (fun p x => by
      have h := (carries_act p x).ind Q (root n, false)
      have h2 : moveFlag p.1 (root n, false) = (root n, false) := Prod.ext p.2.1 rfl
      rw [h2] at h
      rw [P388.dwt_act, h])
  have e3 : 2 * (n:ℕ) * ∑ x : Decorated n, P388.dwt x * ind Q x (root n, false) ≤
      ∑ x : Decorated n, P388.dwt x * ∑ t, ind Q x t := by
    have hc : (Fintype.card (Dart n) : ℝ) = 2 * (n : ℕ) := by simp [Dart, mul_comm]
    rw [← hc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    calc ∑ _a : Dart n, ∑ x : Decorated n, P388.dwt x * ind Q x (root n, false)
        = ∑ a : Dart n, ∑ x : Decorated n, P388.dwt x * ind Q x (a, false) :=
          Finset.sum_congr rfl fun a _ => (sum_root Q a).symm
      _ = ∑ x : Decorated n, P388.dwt x * ∑ a : Dart n, ind Q x (a, false) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ x : Decorated n, P388.dwt x * ∑ t, ind Q x t := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h0 : ∑ t, ind Q x t = ∑ a : Dart n, (ind Q x (a, true) + ind Q x (a, false)) := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun a _ => Fintype.sum_bool _
          rw [h0]
          exact Finset.sum_le_sum fun a _ => le_add_of_nonneg_left (ind_nonneg Q x (a, true))
  rw [e1, e2] at e3
  have e4 : 2 * (n:ℕ) * ∑ M : ST1.F n, P388.dwt (representative M) *
      ind Q (representative M) (root n, false) ≤
      ∑ M : ST1.F n, P388.dwt (representative M) * ∑ t, ind Q (representative M) t := by
    refine le_of_mul_le_mul_left ?_ hG
    refine le_trans (le_of_eq ?_) e3
    ring
  refine le_trans e4 ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun M _ => ?_
  refine (mul_le_mul_of_nonneg_left (flag_sum_le Q (representative M) hS) (Nat.cast_nonneg _)).trans
    (le_of_eq ?_)
  change P388.cw M * _ = _
  ring

end Moves

theorem finiteLaw_class (n : ℕ) (A : Set (ST1.F (ST4.size n))) :
    I01.finiteLaw n {x | x.1.1 ∈ A} = FiniteModel.finiteModelMeasure (ST4.size n) A := by
  refine (finiteLaw_fst n {s | s.1 ∈ A}).trans ?_
  rw [← P266.sampleMeasure_fst, Measure.map_apply P266.measurable_class MeasurableSpace.measurableSet_top]
  rfl

/-- Both perimeters in the window. -/
def InBoth (a b : ℝ) (n : ℕ) (q : ℕ × ℕ) : Prop :=
  S19.PerimeterWindow a b n q.1 ∧ S19.PerimeterWindow a b n q.2

/-- Weighted number of loops with both perimeters in the window. -/
def windowCount (a b : ℝ) (N : ℕ+) : ℝ := ∑ M : ST1.F N, P388.cw M *
  ∑ L : Interface (representative M).1.val (representative M).2,
    (if InBoth a b N (perims (representative M) L) then (1:ℝ) else 0)

theorem B_nonneg (n : ℕ) : 0 ≤ S03.B n := by unfold S03.B; positivity

/-- The counting intensity of Section 3 controls the number of loops in the window. -/
theorem windowCount_le (a b : ℝ) (N : ℕ+) : windowCount a b N ≤ (FiniteModel.partitionFunction N : ℝ) *
    S03.loopIntensity N (fun p => P191.windowTest a b p.1) := by
  have hZ : (0:ℝ) < (FiniteModel.partitionFunction N : ℝ) := by
    exact_mod_cast P191.partitionFunction_pos N
  have e1 : S03.loopIntensity N (fun p => P191.windowTest a b p.1) =
      (FiniteModel.partitionFunction N : ℝ)⁻¹ * ∑ M : ST1.F N, P388.cw M *
        S03.loopTest (fun p => P191.windowTest a b p.1) M := by
    refine Eq.trans (dite_eq_left (show 0 < (N : ℕ) from N.2)) ?_
    exact P84.model_integral N _
  rw [e1, mul_inv_cancel_left₀ hZ.ne']
  refine Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun L _ => ?_
  split_ifs with hq
  · obtain ⟨⟨k0, k1, k2⟩, -⟩ := hq
    have hBp : 0 < S03.B N := by
      rcases (B_nonneg N).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at k2
        have : (0:ℝ) < ((perims (representative M) L).1 : ℝ) := by exact_mod_cast k0
        linarith
    refine le_of_eq (Eq.symm ?_)
    exact ite_eq_left ⟨(le_div_iff₀ hBp).mpr k1, (div_le_iff₀ hBp).mpr k2⟩
  · exact P191.windowTest_nonneg _ _ _

theorem windowCount_nonneg (a b : ℝ) (N : ℕ+) : 0 ≤ windowCount a b N :=
  Finset.sum_nonneg fun M _ => mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun L _ => by split_ifs <;> norm_num)

/-- The probability that the root loop is in the window. -/
theorem root_le {a b : ℝ} (hb : 0 < b) (N : ℕ+) :
    FiniteModel.finiteModelMeasure N
      {M | InBoth a b N (perims (representative M) (loopAt (representative M) (root N, false)))} ≤
    ENNReal.ofReal ((4 * b * (S03.B N / (N:ℕ)) + 2 / (N:ℕ)) / 2 *
      S03.loopIntensity N (fun p => P191.windowTest a b p.1)) := by
  have hNp : (0:ℝ) < ((N : ℕ):ℝ) := by exact_mod_cast N.2
  have hB := B_nonneg N
  let S : ℕ := ⌊2 * b * S03.B N⌋₊
  have hS : ∀ q, InBoth a b N q → q.1 + q.2 ≤ S := by
    rintro ⟨k, l⟩ ⟨hk, hl⟩
    refine Nat.le_floor ?_
    have e1 := hk.2.2; have e2 := hl.2.2
    push_cast; linarith
  have hSr : (S:ℝ) ≤ 2 * b * S03.B N := Nat.floor_le (by positivity)
  have key := root_loop_sum (n := N) (InBoth a b N) hS
  have hZe : ∑ M : ST1.F N, P388.cw M = (FiniteModel.partitionFunction N : ℝ) := by
    unfold P388.cw FiniteModel.partitionFunction; push_cast; rfl
  refine P388.measure_le _ _ ?_
  have e2 : ∑ M : ST1.F N, (if InBoth a b N (perims (representative M)
      (loopAt (representative M) (root N, false))) then P388.cw M else 0) =
      ∑ M : ST1.F N, P388.cw M * ind (InBoth a b N) (representative M) (root N, false) :=
    Finset.sum_congr rfl fun M _ => (P388.mul_ite_one M _).symm
  rw [e2, hZe]
  have h1 := windowCount_nonneg a b N
  have h2 := windowCount_le a b N
  set J := S03.loopIntensity N (fun p => P191.windowTest a b p.1)
  set Z : ℝ := (FiniteModel.partitionFunction N : ℝ)
  have h5 : (2 * (S:ℝ) + 2) * windowCount a b N ≤ (4 * b * S03.B N + 2) * (Z * J) :=
    mul_le_mul (by linarith) h2 h1 (by positivity)
  refine le_of_mul_le_mul_left ((key.trans h5).trans (le_of_eq ?_)) (show (0:ℝ) < 2 * ((N : ℕ):ℝ) by positivity)
  field_simp

/-- The loop through the root flag leaves every macroscopic window. This is the loop
`(markedLoop ⟨n, x, (root, false)⟩).loop` along which `I01.rootBalancedCodes` cuts the sphere. -/
theorem root_escapes (h : S03.E3_1b) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun n => I01.finiteLaw n {x |
      S19.PerimeterWindow a b (n+1) (I01.palmBlue ⟨n, x, (root _, false)⟩) ∧
      S19.PerimeterWindow a b (n+1) (I01.palmRed ⟨n, x, (root _, false)⟩)}) atTop (𝓝 0) := by
  have h1 := (P191.intensity_window h ha hab).comp (tendsto_add_atTop_nat 1)
  have t1 := (P70.B_div_tendsto.comp (tendsto_add_atTop_nat 1)).const_mul (4 * b)
  have t2 : Tendsto (fun n : ℕ => (2:ℝ) / ((n+1 : ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 2).comp (tendsto_add_atTop_nat 1)
  have h2 := ((t1.add t2).div_const 2).mul h1
  rw [mul_zero, zero_add, zero_div, zero_mul] at h2
  have h3 := ENNReal.tendsto_ofReal h2
  rw [ENNReal.ofReal_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) ?_
  intro n
  exact (finiteLaw_class n {M | InBoth a b (n+1) (perims (representative M)
    (loopAt (representative M) (root _, false)))}).trans_le (root_le (ha.trans hab) (ST4.size n))

end CriticalFK.P526
