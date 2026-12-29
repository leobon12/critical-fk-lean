import CriticalFK.P660Mesh

/-! P660: the moduli at the end of a caller and of the rings; the balance of the rings. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P660
open S48 I01

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ} {P : ℕ → ℝ} {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere}
  {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} {B : ℝ → ℝ → PalmSample → Prop} {L : PrimaryLimit}

theorem end_mesh {κ : ℝ} (hκ0 : 0 < κ) (hκ : Transfer κ) (hP : Tendsto P atTop atTop) (hr : 0 < q.1) (hs : ∀ side a n, 0 < s (q.2 side) a n)
    (hT : Traced Φ (FineAt AllFine Φ s) B P x q E H) (hp : PlacedAt Φ P x q (fun side => shutOf (E side)) H)
    (hτ : ∀ side a, 0 < (Φ.path (q.2 side) a).1.toReal)
    (hL : ∀ side a v, L.tree (sideAddress side a) = .inr v →
      v.2.2.2.2.1 = ENNReal.ofReal (q.1 * Φ.size (q.2 side) a * (Φ.path (q.2 side) a).1.toReal)) :
    EndMesh (oneData P x H L) () := by
  intro A ε hε
  rw [← P661.sideAddress_sideOf A]
  generalize (P661.sideOf A).1 = side
  generalize (P661.sideOf A).2 = a
  intro v hv
  rw [hL side a v hv]
  obtain ⟨n, h1, h2⟩ := fine_eventually hκ0 hκ hP hr hT hp side a hε
  have hR : 0 < q.1 * Φ.size (q.2 side) a := mul_pos hr ((hT.1 side).2.1 a)
  have h3 := perAt_tendsto hp side a
  have h2k : ∀ᶠ j in atTop, 2 ≤ perAt (x j) (sideAddress side a) := large_of_ratio hP hR h3 2
  have h4 := P661.clock_ratio hP h2k h3
  set R := q.1 * Φ.size (q.2 side) a with hRd
  set τ := (Φ.path (q.2 side) a).1.toReal with hτd
  have hs0 := hs side a n
  have hτ0 : 0 < τ := hτ side a
  set σ := min (s (q.2 side) a n) τ with hσ
  have hσ0 : 0 < σ := lt_min hs0 hτ0
  have hσ1 : σ ≤ τ := min_le_right _ _
  have hσ2 : σ ≤ s (q.2 side) a n := min_le_left _ _
  refine ⟨ENNReal.ofReal_ne_top, R * (τ - σ / 2), by nlinarith, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith), ?_⟩
  have h5 : ∀ᶠ j in atTop, (τ - σ) * (F05.peelingTime (perAt (x j) (sideAddress side a)) / F05.peelingTime (P j)) < R * (τ - σ / 2) :=
    (h4.const_mul (τ - σ)).eventually (gt_mem_nhds (by nlinarith))
  filter_upwards [h2, h5, hP.eventually_gt_atTop 1] with j ⟨k', x', c, c', g, g1, g2, g3, g4, g5⟩ g7 g8 l z hl hz
  have hT0 : 0 < F05.peelingTime (P j) := by
    have := Real.log_pos g8; have := Real.pi_pos; unfold F05.peelingTime; positivity
  rw [perAt_eq g1, g2, ← mul_div_assoc, div_lt_iff₀ hT0] at g7
  have hTc : 0 ≤ F05.peelingTime (c'.disk.filling.1 : ℝ) := by
    unfold F05.peelingTime; positivity
  change requestState (x j) (sideAddress side a) l = some z at hz
  rw [state_eq g1] at hz
  obtain ⟨z', h6, h7, -⟩ := g4.2 l z hz
  have h8 : Small (1 / ((n : ℝ) + 1)) (g '' z'.disk.cell) := by
    refine g5.2.2 l z' ?_ h6
    have h9 : R * (τ - σ / 2) * F05.peelingTime (P j) ≤ l := hl
    nlinarith
  have h9 := h7.small (E := E side) h1 h8
  rwa [show κ * (ε / (3 * κ)) = ε / 3 by field_simp, show ε / 3 + 2 * (ε / 3) = ε by ring] at h9

theorem ring_faces {κ : ℝ} (hκ0 : 0 < κ) (hκ : Transfer κ) (hP : Tendsto P atTop atTop) (hr : 0 < q.1) (hs : ∀ side a n, 0 < s (q.2 side) a n)
    (hT : Traced Φ (FineAt AllFine Φ s) B P x q E H) (hp : PlacedAt Φ P x q (fun side => shutOf (E side)) H) {ε : ℝ} (hε : 0 < ε)
    (A : S12.Address) : ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ (l : ℕ) z e,
      requestState (x j) A l = some z → (requestTrace (x j) A)[l]? = some e →
      ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * P j → Small ε (H j '' (facePanel (x j).2.1 z e).slice lo hi) := by
  rw [← P661.sideAddress_sideOf A]
  generalize (P661.sideOf A).1 = side
  generalize (P661.sideOf A).2 = a
  obtain ⟨n, h1, h2⟩ := fine_eventually hκ0 hκ hP hr hT hp side a hε
  have hR : 0 < q.1 * Φ.size (q.2 side) a := mul_pos hr ((hT.1 side).2.1 a)
  have h3 := perAt_tendsto hp side a
  set R := q.1 * Φ.size (q.2 side) a with hRd
  have hs0 := hs side a n
  refine ⟨s (q.2 side) a n * R / 2, by positivity, ?_⟩
  filter_upwards [h2, h3.eventually (lt_mem_nhds (half_lt_self hR)), hP.eventually_gt_atTop 0] with j ⟨k', x', c, c', g, g1, g2, g3, g4, g5⟩ g6 hP0
    l z e hz he lo hi hlh
  rw [perAt_eq g1, g2, lt_div_iff₀ hP0] at g6
  rw [state_eq g1] at hz
  rw [trace_eq g1] at he
  obtain ⟨z', h6, -, h7⟩ := g4.2 l z hz
  obtain ⟨e', h8, h9⟩ := h7 e he
  have h10 := (h9 lo hi).small (E := E side) h1 (g5.1 l z' e' h6 h8 lo hi (hlh.trans (by nlinarith)))
  rwa [show κ * (ε / (3 * κ)) = ε / 3 by field_simp, show ε / 3 + 2 * (ε / 3) = ε by ring] at h10

/-- The labels of the boundary, put on the sphere, are uniformly continuous. -/
theorem label_uniform {y : LoopDisk} (hy : RegularDisk y) (f : ST3.Sphere ≃ₜ ST3.Sphere) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : ℝ, |u - v| < δ → dist (f (OnePoint.some (y.label u))) (f (OnePoint.some (y.label v))) < ε := by
  have hc : Continuous fun t : ℝ => f (OnePoint.some (y.label t)) := f.continuous.comp (OnePoint.continuous_coe.comp (label_continuous hy))
  have hK := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hK ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun u v huv => ?_⟩
  rw [lt_min_iff] at huv
  have hper : ∀ t : ℝ, y.label t = y.label (t - ⌊u⌋) := fun t => by
    have := label_shift y t (-⌊u⌋); push_cast at this; rw [← this, sub_eq_add_neg]
  rw [hper u, hper v]
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have h3 := abs_lt.1 huv.2
  exact h _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ (by rw [Real.dist_eq, sub_sub_sub_cancel_right]; exact huv.1)

theorem ring_central {κ κ' : ℝ} (hκ : Transfer κ) (hκ0 : 0 < κ') (hκ' : CentralTransfer κ') (h0 : Φ.start = none) (hP : Tendsto P atTop atTop)
    (hr : 0 < q.1) (hT : Traced Φ (FineAt AllFine Φ s) B P x q E H) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * P j → Small ε (H j '' (centralPanel (x j)).slice lo hi) := by
  obtain ⟨hz, -, v, hv, hT⟩ := hT
  set y := Φ.rooted (q.2 false) [] with hyd
  have hy : RegularDisk y := by rw [hyd, rooted_eq h0]; exact P495.rerootDisk_regular (hz false).1 _
  obtain ⟨δ, hδ, hlab⟩ := label_uniform hy (E false) (show 0 < ε / 5 by positivity)
  obtain ⟨δ', hδ', hE⟩ := uniform (f := E false) (show 0 < ε / 5 by positivity)
  set η := min δ' (ε / (5 * κ')) with hηd
  have hη : 0 < η := lt_min hδ' (by positivity)
  obtain ⟨η', h1, h2⟩ := term_fine (C := AllFine) (s := s) (E := E) hκ hz hη false [] 0
  have hpos : ∀ side, ∀ᶠ j in atTop, 0 < (codeDisk (v j).1 side).1 := fun side => large_of_ratio hP hr (hv side) 1
  have hinv : Tendsto (fun j => (P j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hP
  have h8 : Tendsto (fun j => (δ * q.1 / 2 + 4 * (P j)⁻¹) / (((codeDisk (v j).1 false).1 : ℝ) / P j)) atTop (𝓝 ((δ * q.1 / 2 + 4 * 0) / q.1)) :=
    ((hinv.const_mul 4).const_add _).div (hv false) hr.ne'
  have h9 : (δ * q.1 / 2 + 4 * 0) / q.1 < δ := by rw [div_lt_iff₀ hr]; nlinarith
  refine ⟨δ * q.1 / 2, by positivity, ?_⟩
  filter_upwards [hT η' h1, hpos false, hpos true, h8.eventually (gt_mem_nhds h9), hP.eventually_gt_atTop 0] with j h3 h4 h5 h6 hP0 lo hi hlh
  obtain ⟨-, F, hG, hBd⟩ := h2 (x j) (v j) (H j) (fun side => by cases side; exacts [h4, h5]) h3
  obtain ⟨σ, i₀, hσ, hC⟩ := hκ' η (x j) (v j) E F (H j) hG
  set k := (codeDisk (v j).1 false).1 with hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h4
  have hκη : κ' * η ≤ ε / 5 := by
    calc κ' * η ≤ κ' * (ε / (5 * κ')) := mul_le_mul_of_nonneg_left (min_le_right _ _) hκ0.le
      _ = ε / 5 := by field_simp
  -- one point: near the label of its base
  have key : ∀ p ∈ (centralPanel (x j)).slice lo hi, ∃ (n : ℕ) (d : ℤ), lo ≤ n ∧ n < hi ∧ |d| ≤ 2 ∧
      dist (H j p) (E false (OnePoint.some (y.label (((σ * n + i₀ + d : ℤ) : ℝ) / k)))) < 2 * (ε / 5) := by
    intro p hp
    obtain ⟨n, d, w, a1, a2, a3, i, b, t, r, a4, a5, a6, a7⟩ := hC lo hi p hp
    refine ⟨n, d, a1, a2, a3, ?_⟩
    have a8 := hE _ _ ((hBd i b t a5 r a6).trans_le (min_le_left _ _))
    have a9 : y.label ((i : ℝ) / k) = y.label (((σ * n + i₀ + d : ℤ) : ℝ) / k) := by
      refine Eq.trans (congrArg y.label ?_) (label_shift y _ w)
      have : (i : ℝ) = ((σ * n + i₀ + d : ℤ) : ℝ) + w * k := by exact_mod_cast a4
      rw [this, add_div, mul_div_assoc, div_self hk0.ne', mul_one]
    rw [← hyd, a9] at a8
    linarith [dist_triangle (H j p) (E false (F false |>.place (spot (F false).cap t r))) (E false (OnePoint.some (y.label (((σ * n + i₀ + d : ℤ) : ℝ) / k))))]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩
  obtain ⟨n, d, a1, a2, a3, a4⟩ := key p hp
  obtain ⟨n', d', b1, b2, b3, b4⟩ := key p' hp'
  have a5 : |((σ * n + i₀ + d : ℤ) : ℝ) / k - ((σ * n' + i₀ + d' : ℤ) : ℝ) / k| < δ := by
    rw [← sub_div, abs_div, abs_of_pos hk0]
    refine lt_of_le_of_lt ?_ h6
    rw [← div_div_eq_mul_div, div_div_eq_mul_div]
    have c1 : |((σ * n + i₀ + d : ℤ) : ℝ) - ((σ * n' + i₀ + d' : ℤ) : ℝ)| ≤ δ * q.1 / 2 * P j + 4 := by
      have e1 : ((σ * n + i₀ + d : ℤ) : ℝ) - ((σ * n' + i₀ + d' : ℤ) : ℝ) = σ * ((n : ℝ) - n') + (d - d') := by push_cast; ring
      have e2 : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
      have e3 : |((n : ℝ) - n')| ≤ (hi : ℝ) - lo := by
        have := (Nat.cast_le (α := ℝ)).2 a1; have := (Nat.cast_le (α := ℝ)).2 b1
        have := (Nat.cast_lt (α := ℝ)).2 a2; have := (Nat.cast_lt (α := ℝ)).2 b2
        rw [abs_le]; constructor <;> linarith
      have e4 : |(d : ℝ)| ≤ 2 := by exact_mod_cast a3
      have e5 : |(d' : ℝ)| ≤ 2 := by exact_mod_cast b3
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans (by linarith)))
      rw [abs_mul, e2, one_mul]; exact e3.trans hlh
    calc _ ≤ (δ * q.1 / 2 * P j + 4) / k := by gcongr
      _ = _ := by field_simp
  have a6 := hlab _ _ a5
  have := dist_triangle4 (H j p) (E false (OnePoint.some (y.label (((σ * n + i₀ + d : ℤ) : ℝ) / k))))
    (E false (OnePoint.some (y.label (((σ * n' + i₀ + d' : ℤ) : ℝ) / k)))) (H j p')
  rw [dist_comm] at b4
  linarith

/-- The rings of the caller at `A` are balanced up to `ε P`. -/
def Balanced (A : S12.Address) (ε P : ℝ) (x : PalmSample) : Prop :=
  ∀ e ∈ requestTrace x A, ∀ side runs, e.step = .face side runs → |(runs.length : ℝ) - runs.sum| < ε * P

/-- The same at the first addresses. -/
def BalancedUpTo (ε P : ℝ) (x : PalmSample) : Prop :=
  ∃ ε', 0 < ε' ∧ ε' ≤ ε ∧ ∀ A : S12.Address, (Encodable.encode A : ℝ) < 1 / ε' → Balanced A ε' P x

theorem balanced_mono (ε δ P : ℝ) (x : PalmSample) (h : ε ≤ δ) : BalancedUpTo ε P x → BalancedUpTo δ P x :=
  fun ⟨ε', h1, h2, h3⟩ => ⟨ε', h1, h2.trans h, h3⟩

theorem balance_of (hP : Tendsto P atTop atTop) (h : ∀ ε > 0, ∀ᶠ j in atTop, BalancedUpTo ε (P j) (x j)) : RingBalance (oneData P x H L) () := by
  intro A ε hε
  have h0 : 0 < min ε (1 / ((Encodable.encode A : ℝ) + 1)) := lt_min hε (by positivity)
  filter_upwards [h _ h0, hP.eventually_gt_atTop 0] with j ⟨ε', h1, h2, h3⟩ h4 e he side runs hs
  have h5 : (Encodable.encode A : ℝ) < 1 / ε' := by
    rw [lt_div_iff₀ h1]
    calc _ < ((Encodable.encode A : ℝ) + 1) * ε' := by nlinarith
      _ ≤ ((Encodable.encode A : ℝ) + 1) * (1 / ((Encodable.encode A : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (h2.trans (min_le_right _ _)) (by positivity)
      _ = 1 := by field_simp
  exact (h3 A h5 e he side runs hs).trans_le (mul_le_mul_of_nonneg_right (h2.trans (min_le_left _ _)) h4.le)

/-- If each address is balanced with high probability, so are the first ones together. -/
theorem balanced_likely (h : ∀ (A : S12.Address) (ε : ℝ), 0 < ε → Tendsto (fun P : ℝ => pairLaw P {x | ¬ Balanced A ε P x}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ P : ℝ in atTop, pairLaw P {x | ¬ BalancedUpTo ε P x} ≤ ENNReal.ofReal ε := by
  have hf : {A : S12.Address | (Encodable.encode A : ℝ) < 1 / ε}.Finite := by
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
    refine Finite.of_finite_image ((finite_Iio N).subset ?_) (Encodable.encode_injective (α := S12.Address)).injOn
    rintro _ ⟨A, hA, rfl⟩
    exact_mod_cast (show _ < _ from hA).trans_le hN
  have h1 : Tendsto (fun P : ℝ => ∑ A ∈ hf.toFinset, pairLaw P {x | ¬ Balanced A ε P x}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum hf.toFinset fun A _ => h A ε hε
  filter_upwards [h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))] with P hP
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le hf.toFinset fun A => {x | ¬ Balanced A ε P x}).trans hP)
  intro x hx
  by_contra hn
  refine hx ⟨ε, hε, le_rfl, fun A hA => ?_⟩
  by_contra hb
  exact hn (mem_iUnion₂.2 ⟨A, hf.mem_toFinset.2 hA, hb⟩)

end CriticalFK.P660
#print axioms CriticalFK.P660.end_mesh
#print axioms CriticalFK.P660.ring_central
#print axioms CriticalFK.P660.balanced_likely
