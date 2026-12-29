import CriticalFK.P2124Edge
import CriticalFK.P1230Null

/-! P2124: the nodes of a fan are `Clean`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2124
open I01 S48 S07 P660
open P1880 (lb)

theorem scaled_side (u : CornerPath) (L : ℝ) (s : F14.Side) (t : ℝ≥0) :
    sideV (P661.limPath u L) s t = L * sidePath u (sideOf s) (Real.toNNReal L⁻¹ * t) := by
  cases s
  · change P661.limPath u L t 0 = _
    rw [P661.limPath_apply]; rfl
  · change P661.limPath u L t 1 = _
    rw [P661.limPath_apply]; rfl

theorem scaled_left (u : CornerPath) {L : ℝ} (hL : 0 < L) (s : F14.Side) {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim (sideV (P661.limPath u L) s) t = L * sideLeft u (sideOf s) (Real.toNNReal L⁻¹ * t) := by
  have hc : 0 < Real.toNNReal L⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  refine tendsto_nhds_unique (sideV_left _ s t) ?_
  have h1 : Tendsto (sidePath u (sideOf s)) (𝓝[<] (Real.toNNReal L⁻¹ * t)) (𝓝 (sideLeft u (sideOf s) (Real.toNNReal L⁻¹ * t))) := by
    obtain ⟨l, hl⟩ := (P142.cadlag_side u (sideOf s)).tendsto_nhdsLT (Real.toNNReal L⁻¹ * t)
    exact tendsto_leftLim_of_tendsto ⟨l, hl⟩
  have h2 : Tendsto (fun x : ℝ≥0 => Real.toNNReal L⁻¹ * x) (𝓝[<] t) (𝓝[<] (Real.toNNReal L⁻¹ * t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_lt_mul_of_pos_left hx hc
  exact ((h1.comp h2).const_mul L).congr fun x => (scaled_side u L s x).symm

theorem scaled_valley (u : CornerPath) {L : ℝ} (hL : 0 < L) (s : F14.Side) (t : ℝ≥0) :
    valley (P661.limPath u L) s t = L * lowest u (sideOf s) (Real.toNNReal L⁻¹ * t) := by
  have hc : 0 < Real.toNNReal L⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  unfold valley lowest
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg hL.le]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨_, mul_lt_mul_of_pos_left hx hc, rfl⟩, (scaled_side u L s x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨(Real.toNNReal L⁻¹)⁻¹ * x, ?_, ?_⟩
    · change _ * x < t
      rw [inv_mul_lt_iff₀ hc]; exact hx
    · rw [scaled_side, mul_inv_cancel_left₀ hc.ne']; rfl

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- **Nodes of a fan are clean.** -/
theorem fan_clean (h0 : Φ.start = none) (hG : P661.GoodSide Φ z) (hg : ∀ a, P660.GoodStep T (Φ.node z a)) (hn : P661.Nice Φ z)
    (hF : ∀ a, P908.Free (Φ.rim z a) (Φ.path z a)) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (d : Bool) (a : List ℕ) : Clean (P661.nodeLim Φ n r d z a) := by
  set u := Φ.path z a with hu
  set L := r * Φ.size z a with hL
  have hL0 : 0 ≤ L := mul_nonneg hr (P661.size_nonneg Φ _ _ _)
  have hp : P1153.path (P661.nodeLim Φ n r d z a) = P661.limPath u L := rfl
  have hl : P1153.life (P661.nodeLim Φ n r d z a) = ENNReal.ofReal (L * u.1.toReal) := rfl
  have hreg : CornerRegular u := hG.regular a
  have hpol : Polarity u := (hg a).1.2.2.2.1
  constructor
  · intro s t
    rw [hp, scaled_side]
    exact mul_nonneg hL0 (P183.sidePath_nonneg hreg _ _)
  intro s t h1 h2 h3
  rw [hp] at h3 ⊢
  rcases hL0.eq_or_lt with hz | hL1
  · exfalso
    rw [← hz] at h3
    have e : sideV (P661.limPath u 0) s = fun _ => 0 := by funext x; rw [scaled_side, zero_mul]
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h1⟩
    have h4 := sideV_left (P661.limPath u 0) s t
    rw [e] at h3 h4
    rw [tendsto_nhds_unique h4 tendsto_const_nhds] at h3
    exact lt_irrefl _ h3
  rw [hl] at h2
  have hc : 0 < Real.toNNReal L⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL1)
  rw [scaled_side, scaled_left u hL1 s h1] at h3
  rw [scaled_side, scaled_valley u hL1]
  set τ := Real.toNNReal L⁻¹ * t with hτ
  have h2' : (τ : ℝ≥0∞) < u.1 := P1291.scaled_lt hreg.2.1 hL1 (by
    rw [← ENNReal.ofReal_coe_nnreal] at h2
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _)).1 h2)
  have hτ0 : 0 < τ := mul_pos hc h1
  have h3' : sidePath u (sideOf s) τ < sideLeft u (sideOf s) τ := lt_of_mul_lt_mul_left h3 hL1.le
  have hJ : IsJump u (τ, sideOf s) := ⟨hτ0, h2', by unfold sideJump; exact (sub_neg.2 h3').ne⟩
  refine ⟨fun he => P1230.land_ne hreg hpol hJ (mul_left_cancel₀ hL1.ne' he), fun hs hlow => ?_⟩
  have hlow := lt_of_mul_lt_mul_left hlow hL1.le
  -- a node which continues a list
  obtain ⟨hm, hrim⟩ := P964.rim_state h0 hg hn a
  have hσ := hG.marks.1 a 0
  have hw := P652.window_rim Φ (by simp [h0]) z a
  have hf : ¬ Φ.Fresh z a := fun hf => by
    have : (P661.nodeLim Φ n r d z a).2.2.2.1 = Φ.marks z a 0 := ite_eq_left hf
    rw [this] at hs; exact hσ.1.ne' hs
  have hin : ∀ k, P661.entryAt Φ z a k ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi → lb (P661.nodeLim Φ n r d z a) k = (Φ.rim z a).own (P661.entryAt Φ z a k) :=
    fun k hk => by
      change (P661.slotOf Φ z a k).getD 1 = _
      unfold P661.slotOf P661.placeAt; rw [ite_eq_left hk, ite_eq_right hf]; rfl
  have hI : ∀ k, lb (P661.nodeLim Φ n r d z a) k < 1 → P661.entryAt Φ z a k ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := fun k hk => by
    by_contra h
    have : lb (P661.nodeLim Φ n r d z a) k = 1 := by
      change (P661.slotOf Φ z a k).getD 1 = _
      unfold P661.slotOf; rw [ite_eq_right h]; rfl
    rw [this] at hk; exact lt_irrefl _ hk
  have hown : ∀ u ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi, (Φ.rim z a).own u ∈ Ioo (0 : ℝ) 1 := by
    rcases hrim with hr | ⟨-, h, -⟩
    · exact absurd ⟨by rw [hr]; rfl, fun _ => h0⟩ hf
    · exact h
  -- labels are dense
  have dens : ∀ p q, (Φ.rim z a).own (Φ.rim z a).lo ≤ p → p < q → q ≤ (Φ.rim z a).own (Φ.rim z a).hi →
      ∃ m, lb (P661.nodeLim Φ n r d z a) m < 1 ∧ p < lb (P661.nodeLim Φ n r d z a) m ∧ lb (P661.nodeLim Φ n r d z a) m < q := by
    intro p q g1 g2 g3
    have k0 : ∀ x y, (Φ.rim z a).back x < (Φ.rim z a).back y ↔ x < y := fun x y => by
      rw [← P660.own_mono hm, P660.own_back hm.ne', P660.own_back hm.ne']
    have k1 : (Φ.rim z a).lo ≤ (Φ.rim z a).back p := by
      by_contra h
      have := (P660.own_mono hm).2 (not_le.1 h)
      rw [P660.own_back hm.ne'] at this; exact absurd g1 (not_le.2 this)
    have k2 : (Φ.rim z a).back q ≤ (Φ.rim z a).hi := by
      by_contra h
      have := (P660.own_mono hm).2 (not_le.1 h)
      rw [P660.own_back hm.ne'] at this; exact absurd g3 (not_le.2 this)
    obtain ⟨m, m1, m2⟩ := hG.dense (Φ.rim z a).birth ((Φ.rim z a).back p) ((Φ.rim z a).back q) (hw.1.trans k1) ((k0 _ _).2 g2) (k2.trans hw.2.2)
    have hmem : P661.entryAt Φ z a m ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := ⟨k1.trans_lt m1, m2.trans_le k2⟩
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [hin m hmem]; exact (hown _ hmem).2
    · rw [hin m hmem]; have := (P660.own_mono hm).2 m1; rwa [P660.own_back hm.ne'] at this
    · rw [hin m hmem]; have := (P660.own_mono hm).2 m2; rwa [P660.own_back hm.ne'] at this
  -- the place of the target
  obtain ⟨x, ⟨j, hj, hx, -⟩, h4⟩ := hn.2 a
  have t1 : (Φ.rim z a).own (Φ.rim z a).lo < sidePath u .left 0 := by rw [h4]; exact (P660.own_mono hm).2 hx.1
  have t2 : sidePath u .left 0 < (Φ.rim z a).own (Φ.rim z a).hi := by rw [h4]; exact (P660.own_mono hm).2 hx.2
  have h00 : P661.limPath u L 0 0 = L * sidePath u .left 0 := by
    have := scaled_side u L .left 0; rw [mul_zero] at this; exact this
  have hper : P661.limPath u L 0 0 + P661.limPath u L 0 1 = L := by rw [P661.limPath_start, hG.one a, mul_one]
  have hland : 0 ≤ sidePath u (sideOf s) τ := P183.sidePath_nonneg hreg _ _
  obtain ⟨i, hi⟩ := ((P142.isJumpEnumeration.2 u).1 _).1 hJ
  have hfree := hF a i _ hi
  have quant : ∀ g : ℝ, 0 < g → ∃ n : ℕ, 1 / ((n : ℝ) + 1) ≤ L * g := fun g hg => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mul_pos hL1 hg); exact ⟨n, hn.le⟩
  cases s with
  | left =>
    have hgt_eq : ∀ m, hgt (P661.nodeLim Φ n r d z a) .left m = L * (sidePath u .left 0 - lb (P661.nodeLim Φ n r d z a) m) := fun m => by
      change P661.limPath u L 0 0 - (P661.limPath u L 0 0 + P661.limPath u L 0 1) * _ = _
      rw [hper, h00]; ring
    have hne := hfree.1 rfl
    simp only [hgt_eq]
    change sidePath u .left τ < lowest u .left τ at hlow
    change 0 ≤ sidePath u .left τ at hland
    rcases lt_or_gt_of_ne hne with h5 | h5
    · left
      obtain ⟨m, m1, m2, m3⟩ := dens (max ((Φ.rim z a).own (Φ.rim z a).lo) (sidePath u .left 0 - lowest u .left τ))
        (min (sidePath u .left 0 - sidePath u .left τ) ((Φ.rim z a).own (Φ.rim z a).hi)) (le_max_left _ _)
        (max_lt (lt_min h5 (t1.trans t2)) (lt_min (by linarith) (by linarith))) (min_le_right _ _)
      refine ⟨m, m1, mul_lt_mul_of_pos_left ?_ hL1, mul_lt_mul_of_pos_left ?_ hL1⟩
      · have := m3.trans_le (min_le_left _ _); change sidePath u .left τ < _; linarith
      · have := (le_max_right _ _).trans_lt m2; change _ < lowest u .left τ; linarith
    · right
      obtain ⟨n', hn'⟩ := quant _ (sub_pos.2 h5)
      refine ⟨n', fun m hm1 => ?_⟩
      have h6 := (P660.own_mono hm).2 (hI m hm1).1
      rw [← hin m (hI m hm1)] at h6
      have h7 := mul_lt_mul_of_pos_left h6 hL1
      change _ ≤ L * sidePath u .left τ - _
      linarith
  | right =>
    have hgt_eq : ∀ m, hgt (P661.nodeLim Φ n r d z a) .right m = L * (lb (P661.nodeLim Φ n r d z a) m - sidePath u .left 0) := fun m => by
      change (P661.limPath u L 0 0 + P661.limPath u L 0 1) * _ - P661.limPath u L 0 0 = _
      rw [hper, h00]; ring
    have hne := hfree.2 rfl
    simp only [hgt_eq]
    change sidePath u .right τ < lowest u .right τ at hlow
    change 0 ≤ sidePath u .right τ at hland
    rcases lt_or_gt_of_ne hne with h5 | h5
    · right
      obtain ⟨n', hn'⟩ := quant _ (sub_pos.2 h5)
      refine ⟨n', fun m hm1 => ?_⟩
      have h6 := (P660.own_mono hm).2 (hI m hm1).2
      rw [← hin m (hI m hm1)] at h6
      have h7 := mul_lt_mul_of_pos_left h6 hL1
      change _ ≤ L * sidePath u .right τ - _
      linarith
    · left
      obtain ⟨m, m1, m2, m3⟩ := dens (max ((Φ.rim z a).own (Φ.rim z a).lo) (sidePath u .left 0 + sidePath u .right τ))
        (min (sidePath u .left 0 + lowest u .right τ) ((Φ.rim z a).own (Φ.rim z a).hi)) (le_max_left _ _)
        (max_lt (lt_min (by linarith) (t1.trans t2)) (lt_min (by linarith) h5)) (min_le_right _ _)
      refine ⟨m, m1, mul_lt_mul_of_pos_left ?_ hL1, mul_lt_mul_of_pos_left ?_ hL1⟩
      · have := (le_max_right _ _).trans_lt m2; change sidePath u .right τ < _; linarith
      · have := m3.trans_le (min_le_left _ _); change _ < lowest u .right τ; linarith

end CriticalFK.P2124
