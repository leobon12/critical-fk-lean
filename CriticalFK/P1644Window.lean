import CriticalFK.P1644Steps
import CriticalFK.P1513Follow

/-! P1644: windows of steps between two cuts of one caller. The least length of a side, divided by the scale, has a positive
limit; where it is reached, the limit path takes this value. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1644
open I01 S08 P1153 P1374 P143

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- A cut of the caller before its lifetime. -/
structure Cut (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (f : ℕ → ℕ) (t : ℝ≥0) : Prop where
  fin : End p ω a v f t
  lt : (t : ℝ≥0∞) < life v
  mark : G (path v) t = 0 → 0 < t → (t : ℝ) ∉ Rares (side (path v), life v)

/-- A window between two cuts. -/
structure Win (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (f f' : ℕ → ℕ) (x y : ℝ≥0) : Prop where
  first : Cut p ω a v f x
  last : Cut p ω a v f' y
  le : ∀ᶠ j in atTop, f j ≤ f' j

/-- Least length of a side over a window. -/
def mn (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (f f' : ℕ → ℕ) (s : Fin 2) (j : ℕ) : ℕ :=
  sInf {k | ∃ i, f j ≤ i ∧ i ≤ f' j ∧ k = len p ω a j i s}

theorem mn_le {f f' : ℕ → ℕ} {s : Fin 2} {j i : ℕ} (h1 : f j ≤ i) (h2 : i ≤ f' j) : mn p ω a f f' s j ≤ len p ω a j i s :=
  Nat.sInf_le ⟨i, h1, h2, rfl⟩

theorem mn_arg (f f' : ℕ → ℕ) (s : Fin 2) : ∃ i : ℕ → ℕ, ∀ j, f j ≤ f' j →
    f j ≤ i j ∧ i j ≤ f' j ∧ mn p ω a f f' s j = len p ω a j (i j) s := by
  have : ∀ j, ∃ i, f j ≤ f' j → f j ≤ i ∧ i ≤ f' j ∧ mn p ω a f f' s j = len p ω a j i s := fun j => by
    by_cases h : f j ≤ f' j
    · obtain ⟨i, hi⟩ := Nat.sInf_mem (s := {k | ∃ i, f j ≤ i ∧ i ≤ f' j ∧ k = len p ω a j i s}) ⟨_, f j, le_rfl, h, rfl⟩
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  exact ⟨fun j => (this j).choose, fun j => (this j).choose_spec⟩

/-- Data of one side at the limit time of steps: the value which the lengths approach. -/
structure Seen (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (F : Filter ℕ) (i : ℕ → ℕ) (θ : ℝ≥0)
    (s : Fin 2) (h : ℝ) : Prop where
  time : Tendsto (fun j => (i j : ℝ) / T p j) F (𝓝 θ)
  flat : G (path v) θ = 0 → h = sw v s θ
  jump : G (path v) θ ≠ 0 → ∀ I, At p ω a v I θ →
    ((∀ᶠ j in F, i j ≤ I j) ∧ h = Function.leftLim (sw v s) θ) ∨ ((∀ᶠ j in F, I j < i j) ∧ h = sw v s θ)

theorem jump_at (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v) (h : G (path v) θ ≠ 0) :
    ∃ I, At p ω a v I θ := by
  have h1 := lt_top (g.life a v hv) hθ
  obtain ⟨I, -, h2, -⟩ := jump_kid g hv (NNReal.coe_le_coe.1 (by linarith)) h
  exact ⟨I, h2⟩

theorem Seen.val (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {F : Filter ℕ} {i : ℕ → ℕ} {θ : ℝ≥0} {s : Fin 2} {h : ℝ}
    (hθ : (θ : ℝ≥0∞) < life v) (H : Seen p ω a v F i θ s h) : Val (sw v s) θ h := by
  by_cases h0 : G (path v) θ = 0
  · exact .inl (H.flat h0).symm
  · obtain ⟨I, hI⟩ := jump_at g hv hθ h0
    rcases H.jump h0 I hI with h1 | h1
    · exact .inr h1.2.symm
    · exact .inl h1.2.symm

theorem clamp_time {f f' k : ℕ → ℕ} (g : Base p ω) {x y θ : ℝ≥0} (h1 : Tendsto (fun j => (f j : ℝ) / T p j) atTop (𝓝 x))
    (h2 : Tendsto (fun j => (f' j : ℝ) / T p j) atTop (𝓝 y)) (h3 : Tendsto (fun j => (k j : ℝ) / T p j) atTop (𝓝 θ))
    (hx : x ≤ θ) (hy : θ ≤ y) : Tendsto (fun j => ((max (f j) (min (f' j) (k j)) : ℕ) : ℝ) / T p j) atTop (𝓝 θ) := by
  have h4 := h1.max (h2.min h3)
  rw [min_eq_right (NNReal.coe_le_coe.2 hy), max_eq_right (NNReal.coe_le_coe.2 hx)] at h4
  refine h4.congr' ?_
  filter_upwards [(T_atTop g.scale).eventually_gt_atTop 0] with j hj
  rw [Nat.cast_max, Nat.cast_min, min_div_div_right hj.le, max_div_div_right hj.le]

theorem floor_time (g : Base p ω) (θ : ℝ≥0) : Tendsto (fun j => ((⌊T p j * θ⌋₊ : ℕ) : ℝ) / T p j) atTop (𝓝 θ) := by
  refine ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (θ:ℝ)) θ.coe_nonneg).comp (T_atTop g.scale)).congr fun j => ?_
  simp only [Function.comp, mul_comm]

theorem at_next {I : ℕ → ℕ} {θ : ℝ≥0} (h0 : G (path v) θ ≠ 0) (hI : At p ω a v I θ) :
    End p ω a v (fun j => I j + 1) θ := .inr ⟨h0, I, 1, le_rfl, hI, .of_forall fun _ => rfl⟩

theorem at_here {I : ℕ → ℕ} {θ : ℝ≥0} (h0 : G (path v) θ ≠ 0) (hI : At p ω a v I θ) :
    End p ω a v I θ := .inr ⟨h0, I, 0, zero_le_one, hI, .of_forall fun _ => rfl⟩

/-- **Steps of a window along an ultrafilter**: their time, the value there, and steps of the window which approach this value
along all sizes. -/
theorem seen (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f f' : ℕ → ℕ} {x y : ℝ≥0}
    (W : Win p ω a v f f' x y) (s : Fin 2) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {i : ℕ → ℕ}
    (h1 : ∀ᶠ j in U, f j ≤ i j) (h2 : ∀ᶠ j in U, i j ≤ f' j) :
    ∃ θ h, x ≤ θ ∧ θ ≤ y ∧ (θ : ℝ≥0∞) < life v ∧ Seen p ω a v U i θ s h ∧
      Tendsto (fun j => (len p ω a j (i j) s : ℝ) / p.scale j) U (𝓝 h) ∧
      ∃ k : ℕ → ℕ, (∀ᶠ j in atTop, f j ≤ k j ∧ k j ≤ f' j) ∧
        Tendsto (fun j => (len p ω a j (k j) s : ℝ) / p.scale j) atTop (𝓝 h) := by
  have tf := W.first.fin.tendsto g hv
  have tf' := W.last.fin.tendsto g hv
  have hT := (T_atTop g.scale).eventually_gt_atTop 0
  have b1 : ∀ᶠ j in U, (f j : ℝ) / T p j ≤ (i j : ℝ) / T p j := by
    filter_upwards [h1, hU hT] with j q1 q2 using div_le_div_of_nonneg_right (by exact_mod_cast q1) q2.le
  have b2 : ∀ᶠ j in U, (i j : ℝ) / T p j ≤ (f' j : ℝ) / T p j := by
    filter_upwards [h2, hU hT] with j q1 q2 using div_le_div_of_nonneg_right (by exact_mod_cast q1) q2.le
  obtain ⟨θ', -, hθ'⟩ : ∃ θ' ∈ Icc (0:ℝ) (y + 1), Tendsto (fun j => (i j : ℝ) / T p j) U (𝓝 θ') := by
    have : ∀ᶠ j in U, (i j : ℝ) / T p j ∈ Icc (0:ℝ) (y + 1) := by
      filter_upwards [b2, hU hT, hU (tf'.eventually_lt_const (show (y:ℝ) < y + 1 by linarith))] with j q1 q2 q3
      exact ⟨by positivity, q1.trans q3.le⟩
    exact isCompact_Icc.ultrafilter_le_nhds' (U.map fun j => (i j : ℝ) / T p j) this
  have c1 := le_of_tendsto_of_tendsto (tf.mono_left hU) hθ' b1
  have c2 := le_of_tendsto_of_tendsto hθ' (tf'.mono_left hU) b2
  lift θ' to ℝ≥0 using x.coe_nonneg.trans c1 with θ
  have hx : x ≤ θ := NNReal.coe_le_coe.1 c1
  have hy : θ ≤ y := NNReal.coe_le_coe.1 c2
  have hθ : (θ : ℝ≥0∞) < life v := (ENNReal.coe_le_coe.2 hy).trans_lt W.last.lt
  by_cases h0 : G (path v) θ = 0
  · refine ⟨θ, sw v s θ, hx, hy, hθ, ⟨hθ', fun _ => rfl, fun h => absurd h0 h⟩, lim_flat g hv hF hθ h0 hU hθ' s,
      fun j => max (f j) (min (f' j) ⌊T p j * θ⌋₊), ?_, lim_flat g hv hF hθ h0 le_rfl (clamp_time g tf tf' (floor_time g θ) hx hy) s⟩
    filter_upwards [W.le] with j hj
    exact ⟨le_max_left _ _, max_le hj (min_le_left _ _)⟩
  · obtain ⟨I, hI⟩ := jump_at g hv hθ h0
    have tI := at_tendsto g hv hI
    have tI' := (at_next h0 hI).tendsto g hv
    rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (U : Filter ℕ)) fun j => le_or_gt (i j) (I j)) with h3 | h3
    · refine ⟨θ, _, hx, hy, hθ, ⟨hθ', fun h => absurd h h0, fun _ I' hI' => .inl ⟨?_, rfl⟩⟩, lim_before g hv hθ h0 hI hU hθ' h3 s,
        fun j => max (f j) (min (f' j) (I j)), ?_, lim_before g hv hθ h0 hI le_rfl (clamp_time g tf tf' tI hx hy) ?_ s⟩
      · filter_upwards [h3, hU (hI.same g hv hI')] with j q1 q2 using q2 ▸ q1
      · filter_upwards [W.le] with j hj
        exact ⟨le_max_left _ _, max_le hj (min_le_left _ _)⟩
      · have := P1513.order_persist g hv W.first.fin (at_next h0 hI)
          ((h1.and h3).frequently.filter_mono hU |>.mono fun j hj => Nat.lt_succ_of_le (hj.1.trans hj.2))
        filter_upwards [this] with j hj
        exact max_le (Nat.lt_succ_iff.1 hj) (min_le_right _ _)
    · refine ⟨θ, _, hx, hy, hθ, ⟨hθ', fun h => absurd h h0, fun _ I' hI' => .inr ⟨?_, rfl⟩⟩, lim_after g hv hθ h0 hI hU hθ' h3 s,
        fun j => max (f j) (min (f' j) (I j + 1)), ?_, lim_after g hv hθ h0 hI le_rfl (clamp_time g tf tf' tI' hx hy) ?_ s⟩
      · filter_upwards [h3, hU (hI.same g hv hI')] with j q1 q2 using q2 ▸ q1
      · filter_upwards [W.le] with j hj
        exact ⟨le_max_left _ _, max_le hj (min_le_left _ _)⟩
      · have := P1513.order_persist g hv (at_here h0 hI) W.last.fin
          ((h2.and h3).frequently.filter_mono hU |>.mono fun j hj => hj.2.trans_le hj.1)
        filter_upwards [this] with j hj
        exact lt_max_of_lt_right (lt_min hj (Nat.lt_succ_self _))

/-- **The least length has a positive limit.** -/
theorem mn_limit (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f f' : ℕ → ℕ} {x y : ℝ≥0}
    (W : Win p ω a v f f' x y) (s : Fin 2) :
    ∃ m : ℝ, 0 < m ∧ Tendsto (fun j => (mn p ω a f f' s j : ℝ) / p.scale j) atTop (𝓝 m) := by
  obtain ⟨i, hi⟩ := mn_arg (p := p) (ω := ω) (a := a) f f' s
  have hi' := W.le.mono hi
  have hP := g.scale.eventually_gt_atTop 0
  have key : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∃ h, 0 < h ∧
      Tendsto (fun j => (mn p ω a f f' s j : ℝ) / p.scale j) U (𝓝 h) ∧
      ∃ k : ℕ → ℕ, (∀ᶠ j in atTop, f j ≤ k j ∧ k j ≤ f' j) ∧ Tendsto (fun j => (len p ω a j (k j) s : ℝ) / p.scale j) atTop (𝓝 h) := by
    intro U hU
    obtain ⟨θ, h, -, -, h3, h4, h5, h6⟩ := seen g hv hF W s hU (hU (hi'.mono fun j h => h.1)) (hU (hi'.mono fun j h => h.2.1))
    refine ⟨h, ?_, h5.congr' (hU (hi'.mono fun j h => ?_)), h6⟩
    · by_contra hn
      obtain ⟨s', hs'⟩ : ∃ s' : Fin 2, s ≠ s' := ⟨s + 1, by fin_cases s <;> decide⟩
      refine hF θ θ 0 h3 ⟨s, s', hs', .inr (.inl ?_)⟩
      exact (h4.val g hv h3).imp (fun e => e.trans_le (not_lt.1 hn)) fun e => e.trans_le (not_lt.1 hn)
    · simp only [h.2.2]
  have comp : ∀ {U V : Ultrafilter ℕ} {h h' : ℝ} (hV : (V : Filter ℕ) ≤ atTop),
      Tendsto (fun j => (mn p ω a f f' s j : ℝ) / p.scale j) V (𝓝 h') →
      (∃ k : ℕ → ℕ, (∀ᶠ j in atTop, f j ≤ k j ∧ k j ≤ f' j) ∧ Tendsto (fun j => (len p ω a j (k j) s : ℝ) / p.scale j) atTop (𝓝 h)) →
      h' ≤ h := by
    rintro U V h h' hV q1 ⟨k, q2, q3⟩
    refine le_of_tendsto_of_tendsto q1 (q3.mono_left hV) (hV ?_)
    filter_upwards [q2, hP] with j r1 r2
    exact div_le_div_of_nonneg_right (by exact_mod_cast mn_le r1.1 r1.2) r2.le
  have hU0 := Ultrafilter.of_le (atTop : Filter ℕ)
  obtain ⟨m, m1, m2, m3⟩ := key _ hU0
  refine ⟨m, m1, tendsto_iff_ultrafilter _ _ _ |>.2 fun V hV => ?_⟩
  obtain ⟨m', -, m5, m6⟩ := key V hV
  have : m' = m := le_antisymm (comp (U := V) hV m5 m3) (comp (U := V) hU0 m2 m6)
  exact this ▸ m5

/-- The path stays above the limit of the least length inside of the window. -/
theorem above (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f f' : ℕ → ℕ} {x y : ℝ≥0}
    (W : Win p ω a v f f' x y) (s : Fin 2) {m : ℝ} (hm : Tendsto (fun j => (mn p ω a f f' s j : ℝ) / p.scale j) atTop (𝓝 m))
    {u : ℝ≥0} (h1 : x < u) (h2 : u < y) : m ≤ sw v s u := by
  have hu : (u : ℝ≥0∞) < life v := (ENNReal.coe_lt_coe.2 h2).trans W.last.lt
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℕ → ℕ, Tendsto (fun j => (k j : ℝ) / T p j) atTop (𝓝 u) ∧
      Tendsto (fun j => (len p ω a j (k j) s : ℝ) / p.scale j) atTop (𝓝 (sw v s u)) := by
    by_cases h0 : G (path v) u = 0
    · exact ⟨_, floor_time g u, lim_flat g hv hF hu h0 le_rfl (floor_time g u) s⟩
    · obtain ⟨I, hI⟩ := jump_at g hv hu h0
      have h3 := (at_next h0 hI).tendsto g hv
      exact ⟨_, h3, lim_after g hv hu h0 hI le_rfl h3 (.of_forall fun j => Nat.lt_succ_self _) s⟩
  refine le_of_tendsto_of_tendsto hm hk' ?_
  filter_upwards [lt_ev g tendsto_id (W.first.fin.tendsto g hv) hk (NNReal.coe_lt_coe.2 h1),
    lt_ev g tendsto_id hk (W.last.fin.tendsto g hv) (NNReal.coe_lt_coe.2 h2), g.scale.eventually_gt_atTop 0] with j q1 q2 q3
  exact div_le_div_of_nonneg_right (by exact_mod_cast mn_le q1.le q2.le) q3.le

end CriticalFK.P1644
#print axioms CriticalFK.P1644.mn_limit
#print axioms CriticalFK.P1644.above
