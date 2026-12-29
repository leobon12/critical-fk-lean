import CriticalFK.P1734End
import CriticalFK.P487Mass
import CriticalFK.P490Bridge
import CriticalFK.P2133Mesh

/-! P2133: tree parts of the rim of ONE critical disk are short. If the slots number 0, ..., m-1 are all glued to other slots, the disk splits at its root bridge into two disks
with the same property, so the weights satisfy a recursion; a root bridge has probability at most 1 - 2X² = 15/16 < (31/32)² at every perimeter (`S03.E3_3`, ring with two outer
bases). So such a run has probability at most (31/32)^m. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P2133
open S03 I01 S08 S48 P487 P490

/-- The slot number i is glued to another slot. -/
def Paired (F : Filling) (i : ℕ) : Prop := ∃ a, boundaryDart F.2 i = some a ∧ Slot F.2 (diskFlip F.2 a)

/-- The first m slots are glued to slots. -/
def Run (m : ℕ) : Set Filling := {F | m ≤ F.1 ∧ ∀ r < m, Paired F r}

theorem split_exists {F : Filling} (h : Paired F 0) : ∃ C E : Filling, C.1 + E.1 + 2 = F.1 ∧ P480.BrJ F C E := by
  obtain ⟨p, u | T⟩ := F
  · obtain ⟨a, -⟩ := h; exact a.elim0
  have hb : P73.IsBridgeDisk T := by
    obtain ⟨a, h1, m, h2⟩ := h
    obtain rfl : ST1.root T.1 = a := Option.some.inj h1
    have h3 : (ST1.faceRotation (ST1.representative T.2.val).1.val)^[m] (ST1.root T.1) = ST1.edgeFlip T.1 (ST1.root T.1) := Option.some.inj h2
    refine ((P73.face_eq_iff_sameCycle _ _ _).2 ?_).symm
    rw [← h3]
    exact ⟨m, by rw [zpow_natCast]; exact congrFun (Equiv.Perm.coe_pow _ _) _⟩
  obtain ⟨⟨i, C, E⟩, hr⟩ := P73.bridgeRel_exists ⟨T, hb⟩
  exact ⟨⟨i, C⟩, ⟨p - 2 - i, E⟩, by have := i.isLt; dsimp only; omega, (P480.brJ_iff T C E).2 hr⟩

section parts
variable {F C E : Filling} {e : BridgeDart C.2 E.2 ≃ DiskDart F.2}

theorem paired_left (h : BJoin C.2 E.2 F e) (hT : C.1 + E.1 + 2 = F.1) {r : ℕ} (hr : r < C.1) (H : Paired F (r + 1)) : Paired C r := by
  obtain ⟨a, ha⟩ := P490.bd_exists C.2 (by omega) r
  refine ⟨a, ha, ?_⟩
  obtain ⟨b, h1, h2⟩ := H
  rw [h.2.2.2 _ (by omega), P490.iter_left hr ha] at h1
  obtain rfl := Option.some.inj h1
  rw [← h.1] at h2
  rcases bridge_slots h hT h2 with ⟨_, h3⟩ | ⟨c, h3, h4⟩ | ⟨_, h3, -⟩
  · cases h3
  · cases h3; exact h4
  · cases h3

theorem paired_right (h : BJoin C.2 E.2 F e) (hT : C.1 + E.1 + 2 = F.1) {r : ℕ} (hr : r < E.1) (H : Paired F (C.1 + 2 + r)) : Paired E r := by
  obtain ⟨a, ha⟩ := P490.bd_exists E.2 (by omega) r
  refine ⟨a, ha, ?_⟩
  obtain ⟨b, h1, h2⟩ := H
  rw [h.2.2.2 _ (by omega), P490.iter_right hr ha] at h1
  obtain rfl := Option.some.inj h1
  rw [← h.1] at h2
  rcases bridge_slots h hT h2 with ⟨_, h3⟩ | ⟨_, h3, -⟩ | ⟨c, h3, h4⟩
  · cases h3
  · cases h3
  · cases h3; exact h4
end parts

/-- A run of m+1 paired slots goes to the two parts of the root bridge. -/
theorem run_split {m : ℕ} {F : Filling} (h : F ∈ Run (m + 1)) : ∃ C E : Filling, C.1 + E.1 + 2 = F.1 ∧ P480.BrJ F C E ∧
    C ∈ Run (min m C.1) ∧ E ∈ Run (m - 1 - C.1) := by
  obtain ⟨C, E, h1, e, h2⟩ := split_exists (h.2 0 (Nat.succ_pos m))
  have hm := h.1
  exact ⟨C, E, h1, ⟨e, h2⟩, ⟨min_le_right _ _, fun r hr => paired_left h2 h1 (by omega) (h.2 _ (by omega))⟩,
    ⟨by omega, fun r hr => paired_right h2 h1 (by omega) (h.2 _ (by omega))⟩⟩

/-- Total weight of the disks of perimeter p in S. -/
def mass (p : ℕ) (S : Set Filling) : ℝ≥0∞ := ∑' T : at_ p S, wt T.1

abbrev part (p : ℕ) : ℝ≥0∞ := diskPartition p X

theorem brj_wt {F C E : Filling} (hT : C.1 + E.1 + 2 = F.1) (h : P480.BrJ F C E) : wt F ≤ wt C * wt E := by
  obtain ⟨e, h⟩ := h
  obtain ⟨h1, h2⟩ := bridge_weight C.2 E.2 F hT e h
  unfold wt S03.diskWeight
  rw [h1]
  calc (2 : ℝ≥0∞) ^ diskLoops F.2 * ENNReal.ofReal X ^ (diskVolume C.2 + diskVolume E.2)
      ≤ 2 ^ (diskLoops C.2 + diskLoops E.2) * ENNReal.ofReal X ^ (diskVolume C.2 + diskVolume E.2) := by gcongr; exact one_le_two
    _ = _ := by rw [pow_add, pow_add]; ring

/-- **The recursion.** -/
theorem mass_split (p m : ℕ) : mass p (Run (m + 1)) ≤ ∑ i ∈ Finset.range (p - 1), mass i (Run (min m i)) * mass (p - 2 - i) (Run (m - 1 - i)) := by
  have hG : ∀ T : at_ p (Run (m + 1)), ∃ y : Σ i : Finset.range (p - 1), at_ i.1 (Run (min m i.1)) × at_ (p - 2 - i.1) (Run (m - 1 - i.1)),
      y.2.1.1.1 + y.2.2.1.1 + 2 = T.1.1 ∧ P480.BrJ T.1 y.2.1.1 y.2.2.1 := by
    rintro ⟨T, hT, h⟩
    obtain ⟨C, E, h1, h2, h3, h4⟩ := run_split h
    exact ⟨⟨⟨C.1, Finset.mem_range.2 (by omega)⟩, ⟨C, rfl, h3⟩, ⟨E, by dsimp only; omega, h4⟩⟩, h1, h2⟩
  choose φ hφ using hG
  have hinj : Function.Injective φ := by
    intro T T' h
    obtain ⟨a1, e, a2⟩ := hφ T
    have hb := hφ T'
    rw [← h] at hb
    obtain ⟨b1, e', b2⟩ := hb
    exact Subtype.ext (join_unique a2 b2 (T.2.1.trans T'.2.1.symm) (by omega))
  calc mass p (Run (m + 1)) ≤ ∑' T : at_ p (Run (m + 1)), wt (φ T).2.1.1 * wt (φ T).2.2.1 :=
        ENNReal.tsum_le_tsum fun T => brj_wt (hφ T).1 (hφ T).2
    _ ≤ ∑' y : Σ i : Finset.range (p - 1), at_ i.1 (Run (min m i.1)) × at_ (p - 2 - i.1) (Run (m - 1 - i.1)), wt y.2.1.1 * wt y.2.2.1 :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj fun y => wt y.2.1.1 * wt y.2.2.1
    _ = ∑ i ∈ Finset.range (p - 1), mass i (Run (min m i)) * mass (p - 2 - i) (Run (m - 1 - i)) := by
        rw [ENNReal.tsum_sigma', tsum_fintype, ← Finset.sum_coe_sort (Finset.range (p - 1)) fun i => mass i (Run (min m i)) * mass (p - 2 - i) (Run (m - 1 - i))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.tsum_prod (f := fun (x : at_ i.1 (Run (min m i.1))) (y : at_ (p - 2 - i.1) (Run (m - 1 - i.1))) => wt x.1 * wt y.1)]
        simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        rfl

/-- The rate. -/
def rate : ℝ≥0∞ := ENNReal.ofReal (31 / 32)

theorem rate_le : rate ≤ 1 := by unfold rate; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **A root bridge has probability at most 15/16.** -/
theorem bridge_le {p : ℕ} (hp : 1 ≤ p) : ∑ i ∈ Finset.range (p - 1), part i * part (p - 2 - i) ≤ rate ^ 2 * part p := by
  obtain ⟨h0, h1, -⟩ := P75.critical_finite_positive_of_recursion P73.E3_3_of p
  have hX : 0 < X := P75.X_pos
  have h2 := P73.E3_3_of.1 p hp X hX.le
  have h3 : ENNReal.ofReal (1 / 16) ≤ gasketWeight 2 X := by
    unfold gasketWeight
    rw [ite_eq_right (by norm_num : ¬ (2 : ℕ) = 0)]
    refine le_trans ?_ (mul_le_mul_right (ENNReal.le_tsum 0) 2)
    rw [diskPartition_zero]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, add_zero]
    rw [← ENNReal.ofReal_pow hX.le, X_sq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h4 : gasketWeight 2 X * part p ≤ ∑' j : ℕ, gasketWeight (j + 1) X * diskPartition (p + j - 1) X :=
    ENNReal.le_tsum (f := fun j : ℕ => gasketWeight (j + 1) X * diskPartition (p + j - 1) X) 1
  have h5 : ∑ i ∈ Finset.range (p - 1), part i * part (p - 2 - i) + ENNReal.ofReal (1 / 16) * part p ≤ part p :=
    (add_le_add le_rfl ((mul_le_mul_left h3 _).trans h4)).trans h2.symm.le
  have h6 : part p ≤ rate ^ 2 * part p + ENNReal.ofReal (1 / 16) * part p := by
    rw [← add_mul, rate, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    refine le_mul_of_one_le_left zero_le ?_
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1)).1 (h5.trans h6)

theorem mass_univ (p : ℕ) (S : Set Filling) : mass p S ≤ part p := by
  rw [mass, ← crit_mul]
  exact mul_le_of_le_one_left zero_le prob_le_one

theorem mass_run : ∀ p m, mass p (Run m) ≤ rate ^ m * part p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro m
    rcases m with _ | m
    · simpa using mass_univ p _
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have : IsEmpty (at_ 0 (Run (m + 1))) := ⟨fun T => by have h1 := T.2.1; have h2 := T.2.2.1; omega⟩
      unfold mass; rw [tsum_empty]; exact zero_le
    refine (mass_split p m).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (p - 1), rate ^ (m - 1) * (part i * part (p - 2 - i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi := Finset.mem_range.1 hi
          refine (mul_le_mul' (ih i (by omega) _) (ih (p - 2 - i) (by omega) _)).trans ?_
          rw [mul_mul_mul_comm, ← pow_add]
          exact mul_le_mul_left (pow_le_pow_of_le_one zero_le rate_le (by omega)) _
      _ = rate ^ (m - 1) * ∑ i ∈ Finset.range (p - 1), part i * part (p - 2 - i) := by rw [Finset.mul_sum]
      _ ≤ rate ^ (m - 1) * (rate ^ 2 * part p) := mul_le_mul_right (bridge_le hp) _
      _ = rate ^ (m - 1 + 2) * part p := by rw [pow_add, mul_assoc]
      _ ≤ _ := mul_le_mul_left (pow_le_pow_of_le_one zero_le rate_le (by omega)) _

/-- **Tree runs at the root are exponentially rare, uniformly in the perimeter.** -/
theorem crit_run (p m : ℕ) : crit p (Run m) ≤ rate ^ m := by
  obtain ⟨h0, h1, -⟩ := P75.critical_finite_positive_of_recursion P73.E3_3_of p
  refine (ENNReal.mul_le_mul_iff_left h0.ne' h1).1 ?_
  rw [crit_mul]
  exact mass_run p m

/-! A run anywhere on the rim. -/

/-- Somewhere on the rim there are m successive slots which are all glued to slots. -/
def TreeRun (m : ℕ) : Set Filling := {F | m ≤ F.1 ∧ ∃ i < F.1, ∀ r < m, Paired F ((r + i) % F.1)}

theorem paired_rer {i r : ℕ} {E F : Filling} (h : P480.Rer i E F) (hr : r < E.1) (H : Paired F ((r + i) % F.1)) : Paired E r := by
  obtain ⟨q, h1, h2, -, -, h5⟩ := h
  obtain ⟨a, ha⟩ := P490.bd_exists E.2 (by omega) r
  obtain ⟨b, h6, h7⟩ := H
  have h8 := h5 r hr
  rw [ha, h6] at h8
  obtain rfl : q a = b := Option.some.inj h8
  refine ⟨a, ha, ?_⟩
  rw [← h2] at h7
  obtain ⟨m, hm, h9⟩ := h7.lt
  have h10 := h5 ((m + (F.1 - i % F.1)) % F.1) (by rw [h1]; exact Nat.mod_lt _ (by omega))
  have h11 : ((m + (F.1 - i % F.1)) % F.1 + i) % F.1 = m := by
    have h0 : 0 < F.1 := by omega
    have h3 := Nat.mod_lt i h0
    have h4 := Nat.div_add_mod i F.1
    rw [Nat.mod_add_mod, show m + (F.1 - i % F.1) + i = m + F.1 * (i / F.1 + 1) by rw [Nat.mul_add]; omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hm]
  rw [h11, h9] at h10
  obtain ⟨c, h12, h13⟩ := Option.map_eq_some_iff.1 h10
  exact ⟨_, h12.trans (congrArg some (q.injective h13))⟩

theorem run_reroot {m i : ℕ} {F : Filling} (hm : m ≤ F.1) (h : ∀ r < m, Paired F ((r + i) % F.1)) : P1734.rr i F ∈ Run m :=
  ⟨hm, fun r hr => paired_rer (P651.reroot_spec F.2 i) (hr.trans_le hm) (h r hr)⟩

theorem crit_reroot (p i : ℕ) (S : Set Filling) : crit p {F | P1734.rr i F ∈ S} = crit p S := by
  have h : (criticalDisk p).map (fun D => (I01.reroot D i).getD D) = criticalDisk p := P651.boltzmann_reroot p i X
  rw [crit, Measure.map_apply (measurable_of_countable _) .of_discrete, Measure.map_apply (measurable_of_countable _) .of_discrete]
  conv_rhs => rw [← h, Measure.map_apply (measurable_of_countable _) .of_discrete]
  rfl

/-- **Tree runs in one critical disk.** -/
theorem crit_treeRun (p m : ℕ) : crit p (TreeRun m) ≤ p * rate ^ m := by
  have h1 : ∀ᵐ F ∂crit p, F.1 = p := by
    rw [ae_iff, crit, Measure.map_apply (measurable_of_countable _) .of_discrete]
    convert measure_empty (μ := criticalDisk p)
    ext D; simp
  calc crit p (TreeRun m) ≤ crit p (⋃ i ∈ Finset.range p, {F | P1734.rr i F ∈ Run m}) := measure_mono_ae (by
        filter_upwards [h1] with F hF hT
        obtain ⟨hm, i, hi, h⟩ := hT
        exact mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (hF ▸ hi), run_reroot hm h⟩)
    _ ≤ ∑ i ∈ Finset.range p, crit p {F | P1734.rr i F ∈ Run m} := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range p, rate ^ m := Finset.sum_le_sum fun i _ => (crit_reroot p i _).trans_le (crit_run p m)
    _ = _ := by simp

end CriticalFK.P2133
