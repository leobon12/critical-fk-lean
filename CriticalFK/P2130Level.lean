import CriticalFK.P2130Hollow
import CriticalFK.P1644

/-! P2130: in a window of steps of one caller few heights of the frontier at the end were made by small jumps. If the heights made by jumps of size at most
P/(n+1) were more than ε P for every n, then a set of levels of positive measure would lie in the closure of the path (`P1644.seen`), against `hol_ae`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P2130
open P143 P1644 I01 P1153 P1374

/-- Heights below the length L r at the end which were made in the window by a step which adds at most d. -/
def LowSet (L : ℕ → ℕ) (l r : ℕ) (d : ℝ) : Set ℕ :=
  {h | h < L r ∧ ∃ i, l ≤ i ∧ i < r ∧ L i ≤ h + 1 ∧ h < L (i + 1) ∧ (L (i + 1) : ℝ) ≤ L i + d}

theorem lowSet_sub (L : ℕ → ℕ) (l r : ℕ) (d : ℝ) : LowSet L l r d ⊆ Iio (L r) := fun _ h => h.1

theorem lowSet_finite (L : ℕ → ℕ) (l r : ℕ) (d : ℝ) : (LowSet L l r d).Finite := (finite_Iio _).subset (lowSet_sub ..)

theorem lowSet_mono (L : ℕ → ℕ) (l r : ℕ) {d d' : ℝ} (h : d ≤ d') : LowSet L l r d ⊆ LowSet L l r d' :=
  fun _ ⟨a, i, b1, b2, b3, b4, b5⟩ => ⟨a, i, b1, b2, b3, b4, by linarith⟩

/-- The levels of a set of heights. -/
def Levels (P : ℝ) (H : Set ℕ) : Set ℝ := {r | 0 ≤ r ∧ ⌊r * P⌋₊ ∈ H}

theorem levels_meas (P : ℝ) (H : Set ℕ) : MeasurableSet (Levels P H) :=
  (measurableSet_le measurable_const measurable_id).inter ((Nat.measurable_floor.comp (measurable_id.mul_const P)) (.of_discrete (s := H)))

theorem levels_volume {P : ℝ} (hP : 0 < P) {H : Set ℕ} (hH : H.Finite) : ENNReal.ofReal (H.ncard / P) ≤ volume (Levels P H) := by
  have h1 : (⋃ h ∈ hH.toFinset, Ico ((h : ℝ) / P) ((h + 1) / P)) ⊆ Levels P H := by
    intro r hr
    obtain ⟨h, hh, h2, h3⟩ := mem_iUnion₂.1 hr
    have h0 : 0 ≤ r := le_trans (by positivity) h2
    refine ⟨h0, ?_⟩
    have : ⌊r * P⌋₊ = h := (Nat.floor_eq_iff (by positivity)).2 ⟨(div_le_iff₀ hP).1 h2, (lt_div_iff₀ hP).1 h3⟩
    rw [this]; exact hH.mem_toFinset.1 hh
  refine le_trans ?_ (measure_mono h1)
  rw [measure_biUnion_finset ?_ fun _ _ => measurableSet_Ico]
  · have h2 : ∀ h : ℕ, volume (Ico ((h : ℝ) / P) ((h + 1) / P)) = ENNReal.ofReal (1 / P) := fun h => by
      rw [Real.volume_Ico]; congr 1; ring
    simp only [h2, Finset.sum_const, nsmul_eq_mul]
    rw [ncard_eq_toFinset_card _ hH, div_eq_mul_one_div, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · intro h _ h' _ hne
    refine disjoint_left.2 fun r h1 h2 => hne ?_
    have a1 := (div_le_iff₀ hP).1 h1.1
    have a2 := (lt_div_iff₀ hP).1 h1.2
    have a3 := (div_le_iff₀ hP).1 h2.1
    have a4 := (lt_div_iff₀ hP).1 h2.2
    have a5 : h < h' + 1 := by exact_mod_cast a1.trans_lt a4
    have a6 : h' < h + 1 := by exact_mod_cast a3.trans_lt a2
    omega

/-- Sets of measure at least ε in a bounded interval have a common level infinitely often, outside of a null set. -/
theorem common {M ε : ℝ} (hε : 0 < ε) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n)) (hM : ∀ n, A n ⊆ Icc 0 M)
    (hv : ∀ n, ENNReal.ofReal ε ≤ volume (A n)) {N : Set ℝ} (hN : ∀ᵐ r : ℝ, r ∉ N) : ∃ r, r ∉ N ∧ ∃ᶠ n in atTop, r ∈ A n := by
  set B : ℕ → Set ℝ := fun n => ⋃ m, ⋃ _ : n ≤ m, A m with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n => .iUnion fun m => .iUnion fun _ => hA m
  have hBa : Antitone B := fun n n' h => iUnion_mono fun m => iUnion_subset fun h' => subset_iUnion_of_subset (h.trans h') subset_rfl
  have h1 : Tendsto (fun n => volume (B n)) atTop (𝓝 (volume (⋂ n, B n))) := by
    refine tendsto_measure_iInter_atTop (fun n => (hBm n).nullMeasurableSet) hBa ⟨0, ne_of_lt ?_⟩
    refine (measure_mono (iUnion₂_subset fun m _ => hM m)).trans_lt ?_
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have h2 : ENNReal.ofReal ε ≤ volume (⋂ n, B n) := ge_of_tendsto' h1 fun n =>
    (hv n).trans (measure_mono (subset_iUnion₂_of_subset n le_rfl subset_rfl))
  have h3 : volume (⋂ n, B n) ≠ 0 := fun h => by
    rw [h] at h2; exact absurd h2 (not_le.2 (ENNReal.ofReal_pos.2 hε))
  obtain ⟨r, h4, h5⟩ : ∃ r, r ∈ ⋂ n, B n ∧ r ∉ N := by
    by_contra hn
    push Not at hn
    exact h3 (measure_mono_null hn (measure_eq_zero_iff_ae_notMem.2 hN))
  refine ⟨r, h5, frequently_atTop.2 fun n => ?_⟩
  obtain ⟨m, hm, h6⟩ := mem_iUnion₂.1 (mem_iInter.1 h4 n)
  exact ⟨m, hm, h6⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- The length at the end of a window is of order P. -/
theorem end_bound (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f f' : ℕ → ℕ} {x y : ℝ≥0}
    (W : Win p ω a v f f' x y) (s : Fin 2) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop, (len p ω a j (f' j) s : ℝ) / p.scale j ≤ M := by
  by_contra hn
  push Not at hn
  have h1 : ∀ n : ℕ, ∃ᶠ j in atTop, (n : ℝ) + 1 < (len p ω a j (f' j) s : ℝ) / p.scale j := fun n =>
    (hn (n + 1) (by positivity)).mono fun j hj => hj
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  let V := Ultrafilter.of (atTop : Filter ℕ)
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hU : ((V.map φ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := (map_mono hV).trans hφ.tendsto_atTop
  obtain ⟨θ, h, -, -, -, -, h5, -⟩ := seen g hv hF W s hU (hU W.le) (.of_forall fun j => le_rfl)
  have h6 : Tendsto (fun n => (len p ω a (φ n) (f' (φ n)) s : ℝ) / p.scale (φ n)) V (𝓝 h) := h5
  have h7 : Tendsto (fun n => (len p ω a (φ n) (f' (φ n)) s : ℝ) / p.scale (φ n)) V atTop :=
    (tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => by linarith [h2 n]) tendsto_natCast_atTop_atTop).mono_left hV
  exact not_tendsto_nhds_of_tendsto_atTop h7 h h6

/-- **Few heights are made by small jumps.** -/
theorem low_small (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) (hH : Hol (side (path v), life v))
    {f f' : ℕ → ℕ} {x y : ℝ≥0} (W : Win p ω a v f f' x y) (s : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ᶠ j in atTop, ((LowSet (fun i => len p ω a j i s) (f j) (f' j) (p.scale j / (n + 1))).ncard : ℝ) ≤ ε * p.scale j := by
  by_contra hn
  push Not at hn
  have hP := g.scale.eventually_gt_atTop 0
  obtain ⟨M, hM0, hM⟩ := end_bound g hv hF W s
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently fun n => (hn n).and_eventually (hP.and hM)
  set H : ℕ → Set ℕ := fun n => LowSet (fun i => len p ω a (φ n) i s) (f (φ n)) (f' (φ n)) (p.scale (φ n) / (n + 1)) with hHdef
  obtain ⟨r, hr, hfr⟩ := common (M := M) hε (A := fun n => Levels (p.scale (φ n)) (H n)) (fun n => levels_meas _ _)
    (fun n r hr => by
      refine ⟨hr.1, ?_⟩
      obtain ⟨-, q1, q2⟩ := h2 n
      have q3 : ⌊r * p.scale (φ n)⌋₊ < len p ω a (φ n) (f' (φ n)) s := hr.2.1
      have q4 : r * p.scale (φ n) < len p ω a (φ n) (f' (φ n)) s := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast q3)
      exact ((lt_div_iff₀ q1).2 q4).le.trans q2)
    (fun n => by
      obtain ⟨q0, q1, -⟩ := h2 n
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (levels_volume q1 (lowSet_finite ..))
      exact (le_div_iff₀ q1).2 q0.le) hH
  apply hr
  -- the steps which make the level r
  have h3 : ∀ n, ∃ i, r ∈ Levels (p.scale (φ n)) (H n) → f (φ n) ≤ i ∧ i < f' (φ n) ∧ len p ω a (φ n) i s ≤ ⌊r * p.scale (φ n)⌋₊ + 1 ∧
      ⌊r * p.scale (φ n)⌋₊ < len p ω a (φ n) (i + 1) s ∧ (len p ω a (φ n) (i + 1) s : ℝ) ≤ len p ω a (φ n) i s + p.scale (φ n) / (n + 1) := fun n => by
    by_cases h : r ∈ Levels (p.scale (φ n)) (H n)
    · obtain ⟨-, -, i, hi⟩ := id h
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose i₀ hi₀ using h3
  obtain ⟨V, hV, hrV⟩ : ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop ∧ ∀ᶠ n in V, r ∈ Levels (p.scale (φ n)) (H n) := by
    have hne : (atTop ⊓ 𝓟 {n | r ∈ Levels (p.scale (φ n)) (H n)}).NeBot := frequently_mem_iff_neBot.1 hfr
    have hle := Ultrafilter.of_le (atTop ⊓ 𝓟 {n | r ∈ Levels (p.scale (φ n)) (H n)})
    exact ⟨Ultrafilter.of (atTop ⊓ 𝓟 {n | r ∈ Levels (p.scale (φ n)) (H n)}), hle.trans inf_le_left, (hle.trans inf_le_right) (mem_principal_self _)⟩
  have hU : ((V.map φ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := (map_mono hV).trans hφ.tendsto_atTop
  have hinv : ∀ n, Function.invFun φ (φ n) = n := Function.leftInverse_invFun hφ.injective
  obtain ⟨θ, h, -, -, h4, h5, h6, -⟩ := seen g hv hF W s hU (i := fun j => i₀ (Function.invFun φ j))
    (show ∀ᶠ n in V, f (φ n) ≤ i₀ (Function.invFun φ (φ n)) by filter_upwards [hrV] with n hn; rw [hinv]; exact (hi₀ n hn).1)
    (show ∀ᶠ n in V, i₀ (Function.invFun φ (φ n)) ≤ f' (φ n) by filter_upwards [hrV] with n hn; rw [hinv]; exact (hi₀ n hn).2.1.le)
  have h7 : Tendsto (fun n => (len p ω a (φ n) (i₀ n) s : ℝ) / p.scale (φ n)) V (𝓝 h) := by
    refine Tendsto.congr (fun n => ?_) (show Tendsto (fun n => (len p ω a (φ n) (i₀ (Function.invFun φ (φ n))) s : ℝ) / p.scale (φ n)) V (𝓝 h) from h6)
    rw [hinv]
  have hPV : Tendsto (fun n => p.scale (φ n)) V atTop := (g.scale.comp hφ.tendsto_atTop).mono_left hV
  have h8 : Tendsto (fun n => (len p ω a (φ n) (i₀ n) s : ℝ) / p.scale (φ n)) V (𝓝 r) := by
    have e1 : Tendsto (fun n : ℕ => r - 1 / ((n : ℝ) + 1)) V (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hV)
    have e2 : Tendsto (fun n => r + 1 / p.scale (φ n)) V (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hPV)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e1 e2 ?_ ?_
    · filter_upwards [hrV] with n hn
      obtain ⟨-, -, -, b4, b5⟩ := hi₀ n hn
      have q1 := (h2 n).2.1
      rw [le_div_iff₀ q1]
      have b6 : r * p.scale (φ n) < len p ω a (φ n) (i₀ n + 1) s := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast b4)
      have b7 : (r - 1 / ((n : ℝ) + 1)) * p.scale (φ n) = r * p.scale (φ n) - p.scale (φ n) / (n + 1) := by ring
      rw [b7]; linarith
    · filter_upwards [hrV] with n hn
      obtain ⟨-, -, b3, -, -⟩ := hi₀ n hn
      have q1 := (h2 n).2.1
      rw [div_le_iff₀ q1, add_mul, one_div, inv_mul_cancel₀ q1.ne']
      have b6 : (len p ω a (φ n) (i₀ n) s : ℝ) ≤ ⌊r * p.scale (φ n)⌋₊ + 1 := by exact_mod_cast b3
      have b7 : (⌊r * p.scale (φ n)⌋₊ : ℝ) ≤ r * p.scale (φ n) := Nat.floor_le (mul_nonneg hn.1 q1.le)
      linarith
  obtain rfl := tendsto_nhds_unique h7 h8
  exact ⟨θ, h4, s, h5.val g hv h4⟩

end CriticalFK.P2130
#print axioms CriticalFK.P2130.low_small
