import CriticalFK.P576Points
import CriticalFK.P1268

/-! P512: a record which is a limit of actual two-sided readings: monotone oscillation,
propagation of finiteness, finite positions, coherence. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P512
open S08 P574 P576

section
variable {X : ℕ → S20.IntegerPath} {t : ℕ → ℤ} {r : ℕ → ℝ} {ρ : S20.TangentRecord}

/-- `ρ` is the limit of the readings of `X n` about `t n` in the units `r n`. -/
def LimitOf (X : ℕ → S20.IntegerPath) (t : ℕ → ℤ) (r : ℕ → ℝ) (ρ : S20.TangentRecord) : Prop :=
  Tendsto (fun n => S20.observeTangent (X n) (t n) (r n) (perAt (r n))) atTop (𝓝 ρ)

lemma two_anti (hr : Tendsto r atTop atTop) (h : LimitOf X t r ρ) : Antitone ρ.oscillation := by
  intro i j hij
  refine le_of_tendsto_of_tendsto (((P576.continuous_oscillation j).tendsto ρ).comp h)
    (((P576.continuous_oscillation i).tendsto ρ).comp h) ?_
  filter_upwards [hr.eventually_ge_atTop 100] with q hq
  exact osc_anti _ _ (by linarith) (perAt_pos hq).le hij

/-- The oscillation bounds each position in the central window. -/
lemma osc_two (X : S20.IntegerPath) (t : ℤ) {r P : ℝ} (hP : 0 < P) (j : ℕ) {k : ℤ}
    (hk : |k| ≤ ⌈S20.windowInner j * r⌉) (a : Fin 2) :
    ENNReal.ofReal (|((X (t+k) a - X t a : ℤ) : ℝ)| / P) ≤
      (S20.observeTangent X t r P).oscillation j := by
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hP.le)
  have h1 : (X (t+k) a - X t a).natAbs ≤ ((Finset.Icc (-⌈S20.windowInner j * r⌉)
      ⌈S20.windowInner j * r⌉).sup fun k => (Finset.univ : Finset (Fin 2)).sup fun a =>
        (X (t + k) a - X t a).natAbs) :=
    (Finset.le_sup (f := fun a => (X (t+k) a - X t a).natAbs) (Finset.mem_univ a)).trans
      (Finset.le_sup (f := fun k : ℤ => (Finset.univ : Finset (Fin 2)).sup
        fun a => (X (t + k) a - X t a).natAbs) (Finset.mem_Icc.mpr (abs_le.mp hk)))
  calc |((X (t+k) a - X t a : ℤ) : ℝ)| = ((X (t+k) a - X t a).natAbs : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
    _ ≤ _ := by exact_mod_cast h1

lemma sign_abs (b : Bool) (v : ℕ) : |S20.directionSign b * (v:ℤ)| = v := by
  cases b <;> simp [S20.directionSign]

/-- A finite oscillation at one scale bounds both directions at all larger times. -/
lemma two_bounded (hr : Tendsto r atTop atTop) (h : LimitOf X t r ρ) {j : ℕ}
    (hj : ρ.oscillation j < ∞) (K : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (b : Bool) (v : ℕ),
      (v:ℝ) ≤ K * r n → ∀ a, |((X n (t n + S20.directionSign b * v) a - X n (t n) a : ℤ) : ℝ)| ≤
        B * perAt (r n) := by
  obtain ⟨M,hM1,-⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hj
  have hosc := ((P576.continuous_oscillation j).tendsto ρ).comp h
  have hw : ∀ b, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ τ ≤ Real.toNNReal (K+1),
      ‖(S20.observeTangent (X n) (t n) (r n) (perAt (r n))).windows j b τ‖ ≤ B := fun b =>
    path_bounded (((continuous_window j b).tendsto ρ).comp h) _
  choose B hB0 hB using hw
  refine ⟨M + (B true + B false),
    add_nonneg M.coe_nonneg (add_nonneg (hB0 _) (hB0 _)),?_⟩
  filter_upwards [hosc.eventually (gt_mem_nhds hM1), hB true, hB false,
    hr.eventually_ge_atTop 100] with n h1 hBt hBf h3 b v hv a
  have hBb : ∀ τ ≤ Real.toNNReal (K+1),
      ‖(S20.observeTangent (X n) (t n) (r n) (perAt (r n))).windows j b τ‖ ≤ B true + B false := by
    intro τ hτ
    cases b
    · exact (hBf τ hτ).trans (le_add_of_nonneg_left (hB0 _))
    · exact (hBt τ hτ).trans (le_add_of_nonneg_right (hB0 _))
  have hr0 : 0 < r n := by linarith
  have hP := perAt_pos h3
  have hwi : 0 ≤ S20.windowInner j * r n := by unfold S20.windowInner; positivity
  have hsmall : ∀ v : ℕ, (v:ℤ) ≤ ⌈S20.windowInner j * r n⌉ →
      |((X n (t n + S20.directionSign b * v) a - X n (t n) a : ℤ) : ℝ)| ≤ M * perAt (r n) := by
    intro v hv
    have h5 := (osc_two (X n) (t n) hP j (r := r n) (by rw [sign_abs b]; exact hv) a).trans h1.le
    rw [← ENNReal.ofReal_coe_nnreal] at h5
    exact (div_le_iff₀ hP).mp ((ENNReal.ofReal_le_ofReal_iff M.coe_nonneg).mp h5)
  by_cases hc : (v:ℤ) ≤ ⌈S20.windowInner j * r n⌉
  · refine (hsmall v hc).trans (mul_le_mul_of_nonneg_right ?_ hP.le)
    linarith [hB0 true, hB0 false]
  · have hfl : ⌊S20.windowInner j * r n⌋ = (lowAt j (r n) : ℤ) :=
      (Int.natCast_floor_eq_floor hwi).symm
    have hfc : ((lowAt j (r n) : ℕ) : ℤ) ≤ ⌈S20.windowInner j * r n⌉ := by
      rw [← hfl]; exact Int.floor_le_ceil _
    have hlow : lowAt j (r n) ≤ v := by omega
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hlow
    have h4 := hsmall _ hfc
    have h5 := P1268.window_at (X n) (t n) hr0 (perAt (r n)) j b a u
    have h6 := hBb ((u : ℝ≥0) * Real.toNNReal (1 / r n)) (by
      rw [← Real.toNNReal_natCast u, ← Real.toNNReal_mul (Nat.cast_nonneg _)]
      refine Real.toNNReal_le_toNNReal ?_
      rw [mul_one_div, div_le_iff₀ hr0]
      push_cast at hv
      have : (0:ℝ) ≤ lowAt j (r n) := Nat.cast_nonneg _
      nlinarith)
    have h7 := (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le _ a).trans h6)
    rw [h5, hfl, abs_div, abs_of_pos hP, div_le_iff₀ hP] at h7
    push_cast at h4 h7 ⊢
    have h8 := abs_sub_abs_le_abs_sub
      ((X n (t n + S20.directionSign b * ((lowAt j (r n) : ℤ) + u)) a : ℝ) - X n (t n) a)
      ((X n (t n + S20.directionSign b * (lowAt j (r n) : ℤ)) a : ℝ) - X n (t n) a)
    rw [sub_sub_sub_cancel_right] at h8
    rw [add_mul]; linarith

lemma two_finite (hr : Tendsto r atTop atTop) (h : LimitOf X t r ρ)
    (hj : ∃ j, ρ.oscillation j < ∞) : ∀ i, ρ.oscillation i < ∞ := by
  obtain ⟨j,hj⟩ := hj
  obtain ⟨B,hB0,hB⟩ := two_bounded hr h hj 2
  intro i
  refine lt_of_le_of_lt (two_anti hr h (Nat.zero_le i)) (lt_of_le_of_lt ?_
    (ENNReal.ofReal_lt_top (r := B)))
  refine le_of_tendsto (((P576.continuous_oscillation 0).tendsto ρ).comp h) ?_
  filter_upwards [hB, hr.eventually_ge_atTop 100] with n h1 h2
  have hP := perAt_pos h2
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hP).mpr ?_)
  have hsup : ((Finset.Icc (-⌈S20.windowInner 0 * r n⌉) ⌈S20.windowInner 0 * r n⌉).sup fun k =>
      (Finset.univ : Finset (Fin 2)).sup fun a =>
        (X n (t n + k) a - X n (t n) a).natAbs) ≤ ⌊B * perAt (r n)⌋₊ := by
    refine Finset.sup_le fun k hk => Finset.sup_le fun a _ => Nat.le_floor ?_
    have hk2 : |k| ≤ ⌈S20.windowInner 0 * r n⌉ := abs_le.mpr (Finset.mem_Icc.mp hk)
    have h3 : ((k.natAbs : ℕ) : ℝ) ≤ 2 * r n := by
      have h5 : ((k.natAbs : ℕ) : ℝ) ≤ (⌈S20.windowInner 0 * r n⌉ : ℤ) := by
        rw [Nat.cast_natAbs]; exact_mod_cast hk2
      have h6 := Int.ceil_lt_add_one (S20.windowInner 0 * r n)
      have h7 : S20.windowInner 0 * r n = r n := by simp [S20.windowInner]
      linarith
    have h4 : ∃ b, k = S20.directionSign b * (k.natAbs : ℤ) := by
      rcases le_total 0 k with h0 | h0
      · exact ⟨true,by simp [S20.directionSign, abs_of_nonneg h0]⟩
      · exact ⟨false,by simp [S20.directionSign, abs_of_nonpos h0]⟩
    obtain ⟨b,hb⟩ := h4
    have h5 := h1 b _ h3 a
    rw [← hb] at h5
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h5
  exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le (by positivity))

lemma two_offsets (hr : Tendsto r atTop atTop) (h : LimitOf X t r ρ)
    (hj : ∃ j, ρ.oscillation j < ∞) (j : ℕ) (b : Bool) (a : Fin 2) :
    ρ.offsets j b a ≠ ⊤ ∧ ρ.offsets j b a ≠ ⊥ := by
  obtain ⟨j₀,hj⟩ := hj
  obtain ⟨B,hB0,hB⟩ := two_bounded hr h hj 1
  have ht := ((continuous_offset j b a).tendsto ρ).comp h
  have hev : ∀ᶠ n in atTop, |(((X n (t n + S20.directionSign b *
      ⌊S20.windowInner j * r n⌋) a - X n (t n) a : ℤ) : ℝ) / perAt (r n))| ≤ B := by
    filter_upwards [hB, hr.eventually_ge_atTop 100] with n h1 h2
    have hP := perAt_pos h2
    have hw0 : 0 ≤ S20.windowInner j * r n := by unfold S20.windowInner; positivity
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP, ← Int.natCast_floor_eq_floor hw0]
    refine h1 b _ ((Nat.floor_le hw0).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))) a
    unfold S20.windowInner
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  constructor
  · refine ne_top_of_le_ne_top (EReal.coe_ne_top B) (le_of_tendsto ht (hev.mono fun n hn => ?_))
    exact EReal.coe_le_coe_iff.mpr (abs_le.mp hn).2
  · refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-B)) (ge_of_tendsto ht (hev.mono fun n hn => ?_))
    exact EReal.coe_le_coe_iff.mpr (abs_le.mp hn).1

lemma two_coherent (hr : Tendsto r atTop atTop) (h : LimitOf X t r ρ)
    (ho : ∀ j b a, ρ.offsets j b a ≠ ⊤ ∧ ρ.offsets j b a ≠ ⊥) : ρ.Coherent := by
  refine ⟨fun j b => ?_,fun j k b left σ h1 _ h3 _ => ?_⟩
  · refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    have hw := ((continuous_window j b).tendsto ρ).comp h
    obtain ⟨n,⟨l,-,hl⟩,hn⟩ := ((GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp hw ε hε 0).and
      (hr.eventually_gt_atTop 0)).exists
    have h5 := hl 0 le_rfl
    have h6 : l 0 = 0 := by simpa using l.map_bot
    have h7 : (S20.observeTangent (X n) (t n) (r n) (perAt (r n))).windows j b 0 = 0 := by
      ext a
      have := P1268.window_at (X n) (t n) hn (perAt (r n)) j b a 0
      simpa using this
    rw [h6] at h5
    simp only [Function.comp_apply, h7, dist_zero_left] at h5
    linarith
  · have hP : Tendsto (fun n => perAt (r n) / perAt (r n)) atTop (𝓝 (1:ℝ)⁻¹) := by
      rw [inv_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hr.eventually_ge_atTop 100] with n hn
      exact (div_self (perAt_pos hn).ne').symm
    have h4 := P1268.value_dilate_all (w := ρ) (w' := ρ) one_pos k j b
      (fun σ g1 g2 g3 g4 => P1268.value_dilate one_pos hr (fun n => (div_one _).symm) hP h h
        k j b g1 g2 g3 g4) h1 (by rwa [div_one])
    rw [EReal.coe_one, one_mul, one_mul, div_one] at h4
    have hc : ∀ i, ρ.offsets i b.forward b.coordinate =
        (((ρ.offsets i b.forward b.coordinate).toReal : ℝ) : EReal) := fun i =>
      (EReal.coe_toReal (ho i _ _).1 (ho i _ _).2).symm
    obtain ⟨h5,h6⟩ := h4
    unfold P1268.value at h5
    unfold P1268.valueLeft at h6
    rw [hc j, hc k, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h5 h6
    unfold S20.tangentValue
    cases left
    · exact h5
    · exact h6

end
end CriticalFK.P512
