import CriticalFK.P1378Pin

/-! P1378: **marked slices of the central ring are Cauchy** (`P1179.Gap5`). Finitely many pinned places make a net of the slice, `RingMesh`
fills the intervals between them. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1378
open S48 I01 P660 P1179

theorem slice_mono {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) {lo hi lo' hi' : ℕ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    r.slice lo hi ⊆ r.slice lo' hi' := by
  intro p hp
  obtain ⟨t, ⟨i, a1, a2, a3⟩, h⟩ := mem_iUnion₂.1 hp
  exact mem_iUnion₂.2 ⟨t, ⟨i, h1.trans a1, a2.trans_le h2, a3⟩, h⟩

theorem slice_base {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) {lo hi : ℕ} {p} (hp : p ∈ r.slice lo hi) :
    ∃ b, lo ≤ b ∧ b < hi ∧ p ∈ r.slice b (b + 1) := by
  obtain ⟨t, ⟨i, a1, a2, a3⟩, h⟩ := mem_iUnion₂.1 hp
  exact ⟨r.baseIndex i, a1, a2, mem_iUnion₂.2 ⟨t, ⟨i, le_rfl, Nat.lt_succ_self _, a3⟩, h⟩⟩

/-- From some size on the slice between the marks `τ < υ` is near a fixed finite set, in both directions. -/
theorem slice_net {P : ℕ → ℝ} {x : ℕ → PalmSample} {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} {r : ℝ}
    (hr : 0 < r) (hP : Tendsto P atTop atTop) (hK : Tendsto (fun j => (palmBlue (x j) : ℝ) / P j) atTop (𝓝 r)) {ε : ℝ} {τ υ : ℝ}
    (h0 : 0 ≤ τ) (hτ : τ < υ) (h1 : υ ≤ 1)
    (hpin : ∀ u v, 0 ≤ u → u < v → v ≤ 1 → ∃ θ ∈ Ioo u v, ∃ w, Pinned x H (ε / 4) θ w)
    (hmesh : ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * P j → Small (ε / 4) (H j '' (centralPanel (x j)).slice lo hi)) :
    ∃ W : Set ST1.Sphere, ∀ᶠ j in atTop,
      let A := H j '' (centralPanel (x j)).slice ⌊(palmBlue (x j) : ℝ) * τ⌋₊ ⌊(palmBlue (x j) : ℝ) * υ⌋₊
      (∀ p ∈ A, ∃ w ∈ W, dist p w < ε / 2) ∧ ∀ w ∈ W, ∃ p ∈ A, dist p w < ε / 2 := by
  obtain ⟨s, hs, hmesh⟩ := hmesh
  set δ := s / (10 * r) with hδd
  have hδ : 0 < δ := by positivity
  have hex : ∀ c : ℝ, ∃ θ w, c ∈ Icc τ υ → θ ∈ Ioo τ υ ∧ |θ - c| < δ ∧ Pinned x H (ε / 4) θ w := by
    intro c
    by_cases hc : c ∈ Icc τ υ
    · obtain ⟨θ, h2, w, h3⟩ := hpin (max τ (c - δ)) (min υ (c + δ)) (h0.trans (le_max_left _ _))
        (max_lt (lt_min hτ (by linarith [hc.1])) (lt_min (by linarith [hc.2]) (by linarith))) ((min_le_left _ _).trans h1)
      have h4 := max_lt_iff.1 h2.1
      have h5 := lt_min_iff.1 h2.2
      exact ⟨θ, w, fun _ => ⟨⟨h4.1, h5.1⟩, abs_lt.2 ⟨by linarith [h4.2], by linarith [h5.2]⟩, h3⟩⟩
    · exact ⟨0, (OnePoint.some 0 : ST3.Sphere), fun h => absurd h hc⟩
  choose θ w hw using hex
  obtain ⟨t, ht, htf, hcov⟩ := (isCompact_Icc (a := τ) (b := υ)).finite_cover_balls hδ
  let γ : ℝ → ℝ := fun c => min δ (min (θ c - τ) (υ - θ c) / 2)
  have hγ : ∀ c ∈ t, 0 < γ c := fun c hc => by
    have h2 := (hw c (ht hc)).1
    exact lt_min hδ (half_pos (lt_min (sub_pos.2 h2.1) (sub_pos.2 h2.2)))
  have hKi : Tendsto (fun j => (palmBlue (x j) : ℝ)) atTop atTop := by
    refine (hK.pos_mul_atTop hr hP).congr' ?_
    filter_upwards [hP.eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ hj.ne'
  have hinv : Tendsto (fun j => 1 / (palmBlue (x j) : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp hKi
  refine ⟨w '' t, ?_⟩
  filter_upwards [hmesh, hP.eventually_gt_atTop 0, hK.eventually (gt_mem_nhds (show r < 2 * r by linarith)),
    hKi.eventually_gt_atTop 0, hinv.eventually (gt_mem_nhds hδ),
    (Filter.eventually_all_finite htf).2 fun c hc => (hw c (ht hc)).2.2 (γ c) (hγ c hc),
    (Filter.eventually_all_finite htf).2 fun c hc => hinv.eventually (gt_mem_nhds (hγ c hc))] with j m1 m2 m3 m4 m5 m6 m7
  set K : ℝ := (palmBlue (x j) : ℝ) with hKd
  rw [div_lt_iff₀ m2] at m3
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨b, b1, b2, b3⟩ := slice_base _ hp
    have b1' : K * τ < b + 1 := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ b1)
    have b2' : (b : ℝ) + 1 ≤ K * υ := (Nat.cast_le.2 b2 |>.trans (Nat.floor_le (mul_nonneg m4.le (h0.trans hτ.le)))) |> fun h => by push_cast at h; exact h
    have c1 : (b : ℝ) / K < υ := by rw [div_lt_iff₀ m4]; linarith
    have c2 : τ < b / K + 1 / K := by rw [← add_div, lt_div_iff₀ m4]; linarith
    obtain ⟨c, hc, hc'⟩ := mem_iUnion₂.1 (hcov (⟨le_max_left _ _, max_le hτ.le c1.le⟩ : max τ ((b : ℝ) / K) ∈ Icc τ υ))
    obtain ⟨b', e1, e2⟩ := m6 c hc
    have e3 := (hw c (ht hc)).2.1
    rw [mem_ball, Real.dist_eq] at hc'
    have e4 : γ c ≤ δ := min_le_left _ _
    have e5 : |max τ ((b : ℝ) / K) - b / K| ≤ 1 / K := by
      rcases max_cases τ ((b : ℝ) / K) with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2]
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [sub_self, abs_zero]; positivity
    have e6 : |(b' : ℝ) / K - b / K| < 4 * δ := by
      rw [abs_lt] at e1 e3 hc' ⊢
      rw [abs_le] at e5
      constructor <;> linarith [e1.1, e1.2, e3.1, e3.2, hc'.1, hc'.2, e5.1, e5.2]
    rw [← sub_div, abs_div, abs_of_pos m4, div_lt_iff₀ m4] at e6
    have e7 : 1 < δ * K := (div_lt_iff₀ m4).1 m5
    have e8 : ((max b b' + 1 : ℕ) : ℝ) - (min b b' : ℕ) ≤ s * P j := by
      have h2 : ((max b b' + 1 : ℕ) : ℝ) - (min b b' : ℕ) = |(b' : ℝ) - b| + 1 := by
        push_cast
        rw [← max_sub_min_eq_abs]; ring_nf
      rw [h2]
      have h3 : δ * K ≤ δ * (2 * r * P j) := mul_le_mul_of_nonneg_left m3.le hδ.le
      have h4 : 5 * (δ * (2 * r * P j)) = s * P j := by rw [hδd]; field_simp; ring
      linarith
    obtain ⟨p', p1, p2⟩ := e2 (min b b') (max b b' + 1) (min_le_right _ _) (Nat.lt_succ_of_le (le_max_right _ _))
    refine ⟨w c, mem_image_of_mem _ hc, ?_⟩
    have e9 := m1 _ _ e8 _ (mem_image_of_mem _ (slice_mono _ (min_le_left _ _) (Nat.succ_le_succ (le_max_left _ _)) b3)) _ (mem_image_of_mem _ p1)
    linarith [dist_triangle (H j p) (H j p') (w c)]
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨b, e1, e2⟩ := m6 c hc
    have e3 := m7 c hc
    have e4 : γ c ≤ min (θ c - τ) (υ - θ c) / 2 := min_le_right _ _
    have e5 := min_le_left (θ c - τ) (υ - θ c)
    have e6 := min_le_right (θ c - τ) (υ - θ c)
    have e7 := hγ c hc
    rw [abs_lt] at e1
    have f1 : τ < b / K := by linarith [e1.1]
    have f2 : (b : ℝ) / K + 1 / K < υ := by linarith [e1.2]
    rw [lt_div_iff₀ m4] at f1
    rw [← add_div, div_lt_iff₀ m4] at f2
    obtain ⟨p, p1, p2⟩ := e2 ⌊K * τ⌋₊ ⌊K * υ⌋₊ (Nat.floor_le_of_le (by linarith)) (Nat.le_floor (by push_cast; linarith))
    have : 0 ≤ dist (H j p) (w c) := dist_nonneg
    exact ⟨_, mem_image_of_mem _ p1, by linarith⟩

/-- **`P1179.Gap5`**, from `S48.FanMesh`. -/
theorem Gap5_of (hM : CriticalFK.S48.FanMesh) : CriticalFK.P1179.Gap5 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  have hp := hΦ.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have hf : ∀ᵐ q ∂pairFanLaw Φ, Fine Φ (q.2 false) := Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) false).ae (fine_ae hM hΦ))
  filter_upwards [hf] with q hq P x e H L hS hE _ h
  obtain ⟨-, hP, hr, -, hpl, -, -⟩ := hS
  refine Eventually.of_forall fun m hv i r hi hk => ?_
  obtain ⟨t, u, rfl⟩ : ∃ t u, r = .central t u := by cases r <;> simp [observationKind] at hk; exact ⟨_, _, rfl⟩
  have hobs : ∀ j, observationCell (oneData P x H L) h m i j =
      H j '' (centralPanel (x j)).slice ⌊(palmBlue (x j) : ℝ) * mosaicTime m t⌋₊ ⌊(palmBlue (x j) : ℝ) * mosaicTime m u⌋₊ := fun j => by
    unfold observationCell; rw [pieces_get hi]; rfl
  obtain ⟨j0, hj0⟩ := hv.exists
  have hval := hj0 _ (List.mem_of_getElem? (pieces_get hi))
  obtain ⟨-, -, -, -, -, -, -, h3, h4, h5, -⟩ := hval
  have h6 : mosaicTime m t < mosaicTime m u := by
    by_contra hn
    exact absurd h5 (not_lt.2 (Nat.floor_mono (mul_le_mul_of_nonneg_left (not_lt.1 hn) (Nat.cast_nonneg _))))
  intro ε hε
  obtain ⟨W, hW⟩ := slice_net hr hP (P1178.blue_tendsto hpl) h3 h6 h4
    (fun u v h1 h2 h3 => pinned_dense h0 hq hpl h1 h2 h3 (show 0 < ε / 4 by positivity))
    ((one_mesh_iff.1 hE).2.2.1 (ε / 4) (by positivity)).1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hW
  refine ⟨N, fun j hj k hk => ?_⟩
  obtain ⟨a1, a2⟩ := hN j hj
  obtain ⟨b1, b2⟩ := hN k hk
  rw [hobs j, hobs k]
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw, h7⟩ := a1 z hz
    obtain ⟨z', hz', h8⟩ := b2 w hw
    exact ⟨z', hz', by linarith [dist_triangle_right z z' w]⟩
  · obtain ⟨w, hw, h7⟩ := b1 z hz
    obtain ⟨z', hz', h8⟩ := a2 w hw
    exact ⟨z', hz', by linarith [dist_triangle_right z' z w]⟩

end CriticalFK.P1378
#print axioms CriticalFK.P1378.Gap5_of
