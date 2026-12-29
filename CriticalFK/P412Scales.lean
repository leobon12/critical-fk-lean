import CriticalFK.S21StatementsScales

/-! P412, first part: E11.2 (sparse assignment intervals), D11.2-Code (nested
grids and two-root codes) and E11.3 (the volume is `g` times an integer).
No hypotheses are used. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter CriticalFK.S21
namespace CriticalFK.P412

/-! ### E11.2 -/

/-- Two integers of the same residue class at distance less than `K` agree. -/
theorem eq_of_mod_eq {K : ℕ} {φ i i' : ℤ} (h : i % (K : ℤ) = φ)
    (h' : i' % (K : ℤ) = φ) (h1 : i - i' < K) (h2 : i' - i < K) : i = i' := by
  have hd : (K : ℤ) ∣ i - i' := Int.ModEq.dvd (show i' ≡ i [ZMOD K] from h'.trans h.symm)
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by linarith, h1⟩)
  linarith

theorem assigned_disjoint {K h φ : ℕ} {lo hi i i' : ℤ}
    (hi₁ : IsProbe K φ lo hi i) (hi₂ : IsProbe K φ lo hi i') (hne : i ≠ i') :
    Disjoint (assignedLevels K h i) (assignedLevels K h i') := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  simp only [assignedLevels, Finset.mem_Ioc] at hj hj'
  exact hne (eq_of_mod_eq hi₁.2.2 hi₂.2.2 (by omega) (by omega))

theorem probe_card {K φ : ℕ} (hK : 0 < K) {lo hi : ℤ} (_hle : lo ≤ hi) :
    ((Finset.Icc lo hi).filter (fun i => IsProbe K φ lo hi i)).card ≤
      (hi - lo).toNat / K + 1 := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  calc _ ≤ (Finset.range ((hi - lo).toNat / K + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun i => (i - lo).toNat / K) ?_ ?_
        · intro i hi'
          simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hi'
          simp only [Finset.coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
        · intro i hi₁ i' hi₂ he
          simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hi₁ hi₂
          have he : (i - lo).toNat / K = (i' - lo).toNat / K := he
          have a1 := Nat.div_add_mod (i - lo).toNat K
          have a2 := Nat.div_add_mod (i' - lo).toNat K
          have a3 := Nat.mod_lt (i - lo).toNat hK
          have a4 := Nat.mod_lt (i' - lo).toNat hK
          rw [he] at a1
          refine eq_of_mod_eq hi₁.2.2.2 hi₂.2.2.2 ?_ ?_ <;> omega
    _ = _ := Finset.card_range _

theorem uncovered_card {K h φ : ℕ} (hK : 0 < K) (hφ : φ < K) {lo hi : ℤ} (hle : lo ≤ hi) :
    ((Finset.Icc lo hi \ ((Finset.Icc lo hi).filter
      (fun i => IsProbe K φ lo hi i)).biUnion (assignedLevels K h)).card ≤
        2 * K + (3 + h) * ((hi - lo).toNat / K + 2)) := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  set Q := (Finset.Icc lo hi).filter (fun i => IsProbe K φ lo hi i) with hQ
  have hsub : Finset.Icc lo hi \ Q.biUnion (assignedLevels K h) ⊆
      Finset.Ioc (hi - K) hi ∪ Q.biUnion (fun i => Finset.Ioc (i - 3 - h) i) := by
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hj
    obtain ⟨⟨h1, h2⟩, h3⟩ := hj
    have m1 := Int.emod_nonneg ((φ : ℤ) - j) hK'.ne'
    have m2 := Int.emod_lt_of_pos ((φ : ℤ) - j) hK'
    set i := j + ((φ : ℤ) - j) % K with hidef
    have hmod : i % (K : ℤ) = φ := by
      rw [hidef, Int.add_emod_emod, add_sub_cancel]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [Finset.mem_union]
    by_cases hih : i ≤ hi
    · right
      have hiQ : i ∈ Q := by
        rw [hQ, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, hih⟩, by omega, hih, hmod⟩
      refine Finset.mem_biUnion.2 ⟨i, hiQ, Finset.mem_Ioc.2 ⟨?_, by omega⟩⟩
      by_contra hc
      refine h3 (Finset.mem_biUnion.2 ⟨i, hiQ, ?_⟩)
      simp only [assignedLevels, Finset.mem_Ioc]
      omega
    · left
      rw [Finset.mem_Ioc]; omega
  have hb : (Q.biUnion (fun i => Finset.Ioc (i - 3 - h) i)).card ≤ Q.card * (3 + h) := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun i _ => ?_
    rw [Int.card_Ioc]; omega
  have hc : (Finset.Ioc (hi - K) hi).card = K := by rw [Int.card_Ioc]; omega
  have hq : Q.card ≤ (hi - lo).toNat / K + 1 := probe_card hK hle
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ K + ((hi - lo).toNat / K + 1) * (3 + h) := by
        rw [hc]; exact Nat.add_le_add_left (hb.trans (Nat.mul_le_mul_right _ hq)) _
    _ ≤ _ := by nlinarith

theorem phase_sum {K : ℕ} (hK : 0 < K) (lo hi : ℤ) (f : ℤ → ℝ) :
    (∑ ψ ∈ Finset.range K, ∑ i ∈ (Finset.Icc lo hi).filter
      (fun i => IsProbe K ψ lo hi i), f i) = ∑ i ∈ Finset.Icc lo hi, f i := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Icc lo hi) (t := Finset.range K)
    (g := fun i => (i % (K : ℤ)).toNat)]
  · refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    have := Int.emod_nonneg i hK'.ne'
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, IsProbe]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> omega
  · intro i _
    have := Int.emod_nonneg i hK'.ne'
    have := Int.emod_lt_of_pos i hK'
    rw [Finset.mem_range]; omega

/-- E11.2, without hypotheses. -/
theorem E11_2_of : CriticalFK.S21.E11_2 := fun _K _h _φ hK hφ lo hi hle =>
  ⟨fun _ _ h1 h2 hne => assigned_disjoint h1 h2 hne, uncovered_card hK hφ hle,
    phase_sum hK lo hi⟩

/-! ### D11.2-Code -/

theorem gridBox_nest (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) (U t : ℝ) (j : ℕ) :
    gridBox (s.r j) U t = gridBox (s.r (j + 1)) U t / (s.R : ℤ) := by
  have hR0 : (0 : ℝ) < s.R := by exact_mod_cast (by omega : 0 < s.R)
  rw [gridBox, gridBox, ← Int.floor_div_natCast]
  congr 1
  simp only [Scales.r, pow_succ]
  field_simp

/-- Position in units of the box size: `(t-U)/r(j) = (t-U)/T * R^j`. -/
theorem div_r (s : Scales) (x : ℝ) (j : ℕ) : x / s.r j = x / s.T * (s.R : ℝ) ^ j := by
  rw [Scales.r, div_div_eq_mul_div, div_mul_eq_mul_div]

theorem root_bounds (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) {U t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ s.T) (d : ℕ) :
    0 ≤ gridBox (s.r d) U t - gridBox s.T U 0 * (s.R : ℤ) ^ d ∧
      gridBox (s.r d) U t - gridBox s.T U 0 * (s.R : ℤ) ^ d < 2 * (s.R : ℤ) ^ d := by
  have hR0 : (0 : ℝ) < s.R := by exact_mod_cast (by omega : 0 < s.R)
  have hp : (0 : ℝ) < (s.R : ℝ) ^ d := pow_pos hR0 d
  rw [gridBox, gridBox, div_r]
  set f := ⌊(0 - U) / s.T⌋ with hf
  have f1 : (f : ℝ) ≤ (0 - U) / s.T := Int.floor_le _
  have f2 : (0 - U) / s.T < f + 1 := Int.lt_floor_add_one _
  have g1 : (0 - U) / s.T ≤ (t - U) / s.T := by gcongr
  have g2 : (t - U) / s.T ≤ (0 - U) / s.T + 1 := by
    rw [div_add_one hT.ne']; gcongr; linarith
  constructor
  · rw [sub_nonneg, Int.le_floor]; push_cast
    exact mul_le_mul_of_nonneg_right (f1.trans g1) hp.le
  · rw [sub_lt_iff_lt_add, ← add_mul, Int.floor_lt]; push_cast
    exact mul_lt_mul_of_pos_right (by linarith) hp

theorem exists_code (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) {n : ℕ} (F : Leaves n) (U : ℝ)
    (hF : ∀ e, 0 ≤ F.time e ∧ (F.time e : ℝ) ≤ s.T ∧ F.depth e ≤ s.J) :
    ∃ c : AddressCode s.R s.J n 1 1, Encodes c F s U := by
  have key := fun e => root_bounds s hT hR (U := U) (t := F.time e)
    (by exact_mod_cast (hF e).1) (hF e).2.1 (F.depth e)
  have hlt : ∀ e, (gridBox (s.r (F.depth e)) U (F.time e) -
      gridBox s.T U 0 * (s.R : ℤ) ^ F.depth e).toNat < 2 * s.R ^ F.depth e := fun e => by
    have := key e
    zify; rw [Int.toNat_of_nonneg this.1]; exact this.2
  refine ⟨⟨fun e => ⟨_, (hlt e).trans_le (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by omega) (hF e).2.2))⟩, fun _ => 0, fun _ => 0⟩, rfl, rfl,
    fun e => ⟨(hF e).2.2, hlt e⟩, fun e => ?_⟩
  exact Int.toNat_of_nonneg (key e).1

/-- D11.2-Code, without hypotheses. -/
theorem D11_2_Code_of : CriticalFK.S21.D11_2_Code := by
  refine fun s hT hR => ⟨gridBox_nest s hT hR, fun n F U _ _ hF =>
    exists_code s hT hR F U hF, fun t j => ?_, ?_⟩
  · exact Int.measurable_floor.comp ((measurable_const.sub measurable_id).div_const _)
  · rw [gridTranslation, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico,
      sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simpa using hT) ENNReal.ofReal_ne_top

/-! ### E11.3 -/

theorem m_le {n : ℕ} (F : Leaves n) (s : Scales) (U : ℝ) (j : ℕ) : F.m s U j ≤ n :=
  Finset.card_image_le.trans ((Finset.card_le_univ _).trans (Fintype.card_fin n).le)

theorem m_pos {n : ℕ} (F : Leaves n) (s : Scales) (U : ℝ) {j : ℕ} {e : Fin n}
    (h : j ≤ F.depth e) : 1 ≤ F.m s U j :=
  Finset.card_pos.2 (Finset.Nonempty.image ⟨e, by simp [Leaves.active, h]⟩ _)

/-- E11.3, without hypotheses. -/
theorem E11_3_of : CriticalFK.S21.E11_3 := by
  refine fun n F s U => ⟨by simp [Leaves.V, Leaves.total], ?_, ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ n fun j _ => m_le F s U j).trans ?_
    simp [mul_comm]
  · rintro ⟨e, he⟩
    have := Finset.card_nsmul_le_sum (Finset.range (s.J + 1)) (fun j => F.m s U j) 1
      fun j hj => m_pos F s U (e := e) (by rw [Finset.mem_range] at hj; omega)
    simpa [Leaves.total] using this

end CriticalFK.P412
