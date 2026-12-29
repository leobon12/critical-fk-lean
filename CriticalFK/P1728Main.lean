import CriticalFK.P1728Circle
import CriticalFK.P1728Panel
import CriticalFK.P1728Curve
import CriticalFK.P1702Plan

/-! P1728: **the placed central loops converge to the central loop** (`P1702.Gap1`). All slices of the central ring are balanced, so the natural
parametrization of the ring, turned to the root, is at the time `t` near the base number `t * palmBlue`; pins and the ring mesh do the rest. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal

namespace CriticalFK.P1728
section letters
open ST1 S03 I01 P1176

/-- **At the time `t` the central ring is in the slice of a letter `i` with `i / N` near `t`.** -/
theorem loop_letters {z : PalmSample} (hb : z.2.2.2 = false) (hc : ∃ pair, embeddedCut (markedLoop z) = some pair) (hk : 0 < palmBlue z)
    (H : P1656.Place z) : ∃ c : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∃ i : Fin (centralPanel z).length,
      |(i.val : ℝ) / (centralPanel z).length - t| ≤ 1 / (centralPanel z).length ∧
      ∃ p ∈ (centralPanel z).slice ((centralPanel z).baseIndex i) ((centralPanel z).baseIndex i + 1),
        P1656.loopH z H (markedLoop z).loop ((t + c : ℝ) : AddCircle (1 : ℝ)) = H p := by
  obtain ⟨w, f, h1, h2, h3, -, h5, h6⟩ := panel_reads hb hc
  have hN : 0 < palmBlue z + palmRed z := by omega
  obtain ⟨c, h7⟩ := circle_letters h1 (fun _ => by rw [h2 _ rfl]; exact hb) h3 hN (L := (markedLoop z).loop) (by rw [h2 _ rfl]; rfl)
  refine ⟨c, fun t ht => ?_⟩
  obtain ⟨i, b, p, a1, a2⟩ := h7 t ht
  obtain ⟨-, b2⟩ := h6 ⟨i.val, by rw [h5]; exact i.isLt⟩ i rfl
  refine ⟨⟨i.val, by rw [h5]; exact i.isLt⟩, ?_, _, ?_, congrArg H a2⟩
  · change |(i.val : ℝ) / _ - t| ≤ _
    rw [h5]; exact a1
  refine mem_iUnion₂.2 ⟨f i b, ⟨_, le_rfl, Nat.lt_succ_self _, _, b2, ?_⟩, p, rfl⟩
  have h8 : f i (!(w i)) = seam _ (f i (w i)) := h1.other i (w i)
  by_cases hbw : b = w i
  · rw [hbw]
  · have : b = !(w i) := by cases b <;> cases h : w i <;> simp_all
    rw [this, h8, P70.triangleOf_seam]

end letters

open S48 I01 P1637 P1702

/-- Letters and base numbers in the unit of the perimeter. -/
theorem ratio_near {n K E i b : ℝ} (hK : 0 < K) (hn : K ≤ n) (hb : 0 ≤ b) (hbK : b ≤ K) (h1 : |n - 2 * K| < E) (h2 : |i - 2 * b| ≤ E + 2) :
    |b / K - i / n| ≤ (2 * E + 2) / K := by
  have hn0 : 0 < n := hK.trans_le hn
  have e : b / K - i / n = (b * (n - 2 * K) - K * (i - 2 * b)) / (K * n) := by field_simp; ring
  have hE : 0 < E := (abs_nonneg _).trans_lt h1
  have h3 : |b * (n - 2 * K) - K * (i - 2 * b)| ≤ K * (2 * E + 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_pos hK]
    have h4 : b * |n - 2 * K| ≤ K * E := mul_le_mul hbK h1.le (abs_nonneg _) hK.le
    have h5 := mul_le_mul_of_nonneg_left h2 hK.le
    linarith
  rw [e, abs_div, abs_of_pos (mul_pos hK hn0), div_le_div_iff₀ (mul_pos hK hn0) hK]
  calc |b * (n - 2 * K) - K * (i - 2 * b)| * K ≤ K * (2 * E + 2) * n := mul_le_mul h3 hn hK.le (by positivity)
    _ = (2 * E + 2) * (K * n) := by ring

theorem chain {X : Type} [PseudoMetricSpace X] {a b c d : X} {ε : ℝ} (h1 : dist a b < ε) (h2 : dist b c < ε) (h3 : dist c d < ε) :
    dist a d ≤ 3 * ε := by linarith [dist_triangle a b d, dist_triangle b c d]

/-- **`P1702.Gap1`.** -/
theorem Gap1_of : CriticalFK.P1702.Gap1 := by
  intro Ω Z Y _ _ _ T Φ x q e y h
  obtain ⟨V, hV1, hV2⟩ := curve h
  set z : ℕ → PalmSample := fun j => x.primary.finite j y with hz
  set H : ∀ j, P1656.Place (z j) := fun j => x.primary.placement y j with hH
  set P : ℕ → ℝ := x.primary.scale with hPd
  obtain ⟨hP0, hP, hr, -, hpl, -, -⟩ := h.seen
  set r := (q y).2.1 with hrd
  have hK : Tendsto (fun j => (palmBlue (z j) : ℝ) / P j) atTop (𝓝 r) := P1178.blue_tendsto hpl
  obtain ⟨-, -, hring, -, hbal⟩ := P1179.one_mesh_iff.1 h.mesh
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨s, hs, hmesh⟩ := (hring (ε / 4) hε4).1
  let W : ℝ → ST1.Sphere := fun t => V (t : AddCircle (1 : ℝ))
  have hW : Continuous W := V.continuous.comp (AddCircle.continuous_mk' 1)
  obtain ⟨δ0, hδ0, hcont⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous hW.continuousOn) (ε / 4) hε4
  set δ := min δ0 (s / (7 * r)) with hδd
  have hδ : 0 < δ := lt_min hδ0 (by positivity)
  have hδs : 7 * r * δ ≤ s := by
    have := min_le_right δ0 (s / (7 * r))
    rw [← hδd, le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hex : ∀ k : Fin (m + 1), ∃ θ ∈ Ioo ((k.val : ℝ) / (m + 1)) (((k.val : ℝ) + 1) / (m + 1)), P1378.Pinned z H (ε / 4) θ (W θ) := by
    intro k
    have hk : (k.val : ℝ) + 1 ≤ m + 1 := by exact_mod_cast k.isLt
    obtain ⟨θ, h1, h2⟩ := h.pinned (u := (k.val : ℝ) / (m + 1)) (v := ((k.val : ℝ) + 1) / (m + 1)) (by positivity)
      (div_lt_div_of_pos_right (by linarith) hm0) ((div_le_one hm0).2 hk) hε4
    exact ⟨θ, h1, by change P1378.Pinned _ _ _ _ (V (θ : AddCircle (1 : ℝ))); rw [hV2]; exact h2⟩
  choose θ hθ hpin using hex
  have hκ : 0 < r * δ / 8 := by positivity
  filter_upwards [hmesh, (hbal (r * δ / 8) hκ).1, hP.eventually_gt_atTop (max (1 / (r * δ)) (12 / (r * δ))), hK.eventually (gt_mem_nhds (show r < 2 * r by linarith)),
    hK.eventually (lt_mem_nhds (show r / 2 < r by linarith)), eventually_all.2 fun k => hpin k δ hδ] with j m1 m2 m3 m4 m5 m6
  have hPj : 0 < P j := hP0 j
  have hrδ : 0 < r * δ := by positivity
  have n1 : 1 < P j * (r * δ) := (div_lt_iff₀ hrδ).1 ((le_max_left _ _).trans_lt m3)
  have n2 : 12 < P j * (r * δ) := (div_lt_iff₀ hrδ).1 ((le_max_right _ _).trans_lt m3)
  have hfin := h.finite j
  have hkb : 0 < palmBlue (z j) := hfin.blue
  obtain ⟨c1, c2, c3⟩ := panel_bases hfin.bit hfin.cut hkb
  change palmBlue (z j) ≤ (centralPanel (z j)).length at c1
  obtain ⟨d1, d2⟩ := place_near c2 c3 (E := r * δ / 8 * P j) m2
  obtain ⟨c, hc⟩ := loop_letters hfin.bit hfin.cut hkb (H j)
  set K : ℝ := (palmBlue (z j) : ℝ) with hKd
  have hK0 : 0 < K := Nat.cast_pos.2 hkb
  rw [div_lt_iff₀ hPj] at m4
  rw [lt_div_iff₀ hPj] at m5
  have hKn : K ≤ ((centralPanel (z j)).length : ℝ) := Nat.cast_le.2 c1
  rw [Real.dist_eq, sub_zero]
  have key : ∀ t ∈ Ico (0 : ℝ) 1, dist (P1656.loopH (z j) (H j) (markedLoop (z j)).loop ((t + c : ℝ) : AddCircle (1 : ℝ))) (W t) ≤ 3 * (ε / 4) := by
    intro t ht
    obtain ⟨i, a1, p, a2, a3⟩ := hc t ht
    rw [a3]
    set b := (centralPanel (z j)).baseIndex i with hbd
    have hbK : (b : ℝ) + 1 ≤ K := by rw [← Nat.cast_succ]; exact Nat.cast_le.2 (c3 i)
    have f1 := ratio_near hK0 hKn (Nat.cast_nonneg b) (by linarith) d1 (d2 i)
    have f2 : (1 : ℝ) / (centralPanel (z j)).length ≤ 1 / K := one_div_le_one_div_of_le hK0 hKn
    have f3 : (2 * (r * δ / 8 * P j) + 2) / K + 1 / K ≤ δ := by
      rw [← add_div, div_le_iff₀ hK0]
      have : δ * (r / 2 * P j) ≤ δ * K := mul_le_mul_of_nonneg_left m5.le hδ.le
      nlinarith
    have f4 : |(b : ℝ) / K - t| ≤ δ := by
      have := abs_sub_le ((b : ℝ) / K) ((i.val : ℝ) / (centralPanel (z j)).length) t
      linarith
    -- the pin next to `t`
    have hkm : ⌊t * (m + 1)⌋₊ < m + 1 := (Nat.floor_lt (mul_nonneg ht.1 hm0.le)).2 (by push_cast; nlinarith [ht.2])
    let k : Fin (m + 1) := ⟨⌊t * (m + 1)⌋₊, hkm⟩
    have g1 : (k.val : ℝ) / (m + 1) ≤ t := (div_le_iff₀ hm0).2 (Nat.floor_le (mul_nonneg ht.1 hm0.le))
    have g2 : t < ((k.val : ℝ) + 1) / (m + 1) := (lt_div_iff₀ hm0).2 (Nat.lt_floor_add_one _)
    have g3 : ((k.val : ℝ) + 1) / (m + 1) = (k.val : ℝ) / (m + 1) + 1 / (m + 1) := add_div _ _ _
    have g4 := hθ k
    have g5 : |θ k - t| < δ := abs_lt.2 ⟨by linarith [g4.1], by linarith [g4.2]⟩
    have g6 : θ k ∈ Icc (0 : ℝ) 1 := ⟨(by positivity : (0 : ℝ) ≤ (k.val : ℝ) / (m + 1)).trans g4.1.le,
      g4.2.le.trans ((div_le_one hm0).2 (by exact_mod_cast k.isLt))⟩
    obtain ⟨b', e1, e2⟩ := m6 k
    obtain ⟨p', p1, p2⟩ := e2 (min b b') (max b b' + 1) (min_le_right _ _) (Nat.lt_succ_of_le (le_max_right _ _))
    have e6 : |(b' : ℝ) / K - b / K| < 3 * δ := by
      rw [abs_lt] at e1 g5 ⊢
      rw [abs_le] at f4
      constructor <;> linarith [e1.1, e1.2, g5.1, g5.2, f4.1, f4.2]
    rw [← sub_div, abs_div, abs_of_pos hK0, div_lt_iff₀ hK0] at e6
    have e8 : ((max b b' + 1 : ℕ) : ℝ) - (min b b' : ℕ) ≤ s * P j := by
      have h2 : ((max b b' + 1 : ℕ) : ℝ) - (min b b' : ℕ) = |(b' : ℝ) - b| + 1 := by
        push_cast
        rw [← max_sub_min_eq_abs]; ring_nf
      rw [h2]
      have h3 : 3 * δ * K ≤ 3 * δ * (2 * r * P j) := mul_le_mul_of_nonneg_left m4.le (by positivity)
      have h4 : 7 * r * δ * P j ≤ s * P j := mul_le_mul_of_nonneg_right hδs hPj.le
      nlinarith
    have e9 := m1 _ _ e8 _ (mem_image_of_mem _ (P1378.slice_mono _ (min_le_left _ _) (Nat.succ_le_succ (le_max_left _ _)) a2)) _
      (mem_image_of_mem _ p1)
    have e10 := hcont (θ k) g6 t ⟨ht.1, ht.2.le⟩ (by rw [Real.dist_eq]; exact g5.trans_le (min_le_left _ _))
    exact chain (X := ST1.Sphere) e9 p2 e10
  let L := P1656.loopH (z j) (H j) (markedLoop (z j)).loop
  let R : ST3.LoopCircle ≃ₜ ST3.LoopCircle := Homeomorph.addRight ((c : ℝ) : AddCircle (1 : ℝ))
  have hdist : dist V (P12.reparam L R) ≤ 3 * (ε / 4) := by
    refine (ContinuousMap.dist_le (by positivity)).2 fun a => ?_
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) a
    rw [dist_comm]
    exact key t ht
  have hfin2 : ST3.dLoop (placedLoop x y j (markedLoop (x.primary.finite j y)).loop) (x.sphere y).2.1 ≤ 3 * (ε / 4) := by
    rw [← hV1, ST3.dLoop_properties.2.1]
    unfold placedLoop
    rw [ST3.dLoop_loopOf]
    exact (P12.frechet_le V L R).trans hdist
  have hnn : 0 ≤ ST3.dLoop (placedLoop x y j (markedLoop (x.primary.finite j y)).loop) (x.sphere y).2.1 := P12.frechet_nonneg _ _
  rw [abs_of_nonneg hnn]
  linarith

end CriticalFK.P1728
#print axioms CriticalFK.P1728.Gap1_of
