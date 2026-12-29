import CriticalFK.P1923Defs
import CriticalFK.P1956Word
import CriticalFK.P1790Jump
import CriticalFK.P593Rank
import CriticalFK.P966Cross

/-! P1956: jumps of near paths; `Calm` is open; an open set of scales with a jump near a cutoff, read on the words of a key. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1956
open I01 P1923

theorem coord_left (w : S12.SidePath) (a : Fin 2) (t : ℝ≥0) :
    Function.leftLim (fun r => w r a) t = Function.leftLim (fun r => w r) t a := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [leftLim_eq_of_isBot (fun _ => zero_le), leftLim_eq_of_isBot (fun _ => zero_le)]
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
  have hc : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u a := by fun_prop
  exact leftLim_eq_of_tendsto ((hc.tendsto _).comp (P1790.left_tendsto w t))

theorem leap_zero (w : S12.SidePath) (a : Fin 2) : leap w a 0 = 0 := by
  unfold leap; rw [leftLim_eq_of_isBot (fun _ => zero_le), sub_self]

theorem leap_le (w : S12.SidePath) (a : Fin 2) (t : ℝ≥0) : |leap w a t| ≤ P1294.jumpSize w t := by
  unfold leap; rw [coord_left]
  exact PiLp.norm_apply_le (w t - Function.leftLim (fun r => w r) t) a

/-- Near paths have near jumps at near times. -/
theorem leap_close (x : S12.SidePath) {η : ℝ} (hη : 0 < η) (K : ℝ≥0) : ∀ᶠ z in 𝓝 x, ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t : ℝ≥0, |(l t : ℝ) - t| ≤ η) ∧
    ∀ τ ≤ K, ∀ a, |leap z a (l τ) - leap x a τ| ≤ 2 * η := by
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 (tendsto_id (x := 𝓝 x)) η hη K] with z hz
  obtain ⟨l, l1, l2⟩ := hz
  refine ⟨l, l1, fun τ hτ a => ?_⟩
  rcases eq_or_ne τ 0 with rfl | h0
  · rw [show l 0 = 0 from l.map_bot, leap_zero, leap_zero, sub_self, abs_zero]; positivity
  have h1 := P1790.leap_near l2 (pos_iff_ne_zero.2 h0) hτ
  rw [dist_eq_norm] at h1
  refine le_trans ?_ h1
  unfold leap; rw [coord_left, coord_left]
  exact PiLp.norm_apply_le ((z (l τ) - Function.leftLim (fun r => z r) (l τ)) - (x τ - Function.leftLim (fun r => x r) τ)) a

/-- What `Calm` asks at one time: L, duration, time, jump. -/
def quiet (κ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) := {q | (q.2.1 < q.2.2.1 ∨ |q.2.2.2| ≠ κ * q.1) ∧ (q.2.2.1 ≠ q.2.1 ∨ |q.2.2.2| < κ * q.1)}

theorem quiet_open (κ : ℝ) : IsOpen (quiet κ) := by
  have a1 : IsOpen {q : ℝ × ℝ × ℝ × ℝ | q.2.1 < q.2.2.1} := isOpen_lt (by fun_prop) (by fun_prop)
  have a2 : IsOpen {q : ℝ × ℝ × ℝ × ℝ | |q.2.2.2| ≠ κ * q.1} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have a3 : IsOpen {q : ℝ × ℝ × ℝ × ℝ | q.2.2.1 ≠ q.2.1} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have a4 : IsOpen {q : ℝ × ℝ × ℝ × ℝ | |q.2.2.2| < κ * q.1} := isOpen_lt (by fun_prop) (by fun_prop)
  exact (a1.union a2).inter (a3.union a4)

theorem quiet_iff {κ L d j : ℝ} {t : ℝ≥0} : (L, d, (t : ℝ), j) ∈ quiet κ ↔ ((t : ℝ) ≤ d → |j| ≠ κ * L) ∧ ((t : ℝ) = d → |j| < κ * L) := by
  simp only [quiet, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1.resolve_left (not_lt.2 h), fun h => h2.resolve_left (not_not.2 h)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases lt_or_ge d t with h | h
      · exact Or.inl h
      · exact Or.inr (h1 h)
    · by_cases h : (t : ℝ) = d
      · exact Or.inr (h2 h)
      · exact Or.inl h

theorem cutoffs_finite (c : FiniteChartCode) : (cutoffs c).Finite := by
  let f : S12.Address → ℚ := fun b => ((childName b).map fun x => x.2.1).getD 0
  refine ((P1302.callers c).toFinset.finite_toSet.image f).subset ?_
  rintro κ ⟨-, b, hb, g, r, h⟩
  exact ⟨b, by simpa using hb, by simp [f, h]⟩

/-- One sweep, one cutoff, one side. -/
theorem quiet_near (c : FiniteChartCode) (w : Fin c.firsts → ℝ) (i : ℕ) (a : Fin 2) {κ : ℝ} (hκ : 0 < κ) (s : ChartScales) (hL : 0 < lin c w s)
    (h : ∀ t : ℝ≥0, (lin c w s, s.2.1 i, (t : ℝ), leap (s.2.2 i) a t) ∈ quiet κ) :
    ∀ᶠ s' in 𝓝 s, ∀ t : ℝ≥0, (lin c w s', s'.2.1 i, (t : ℝ), leap (s'.2.2 i) a t) ∈ quiet κ := by
  set L := lin c w s
  set d := s.2.1 i
  let K : ℝ≥0 := Real.toNNReal (d + 2)
  have hfin : {τ : ℝ≥0 | τ ≤ K ∧ κ * L / 4 < |leap (s.2.2 i) a τ|}.Finite :=
    (P593.finite_big (s.2.2 i) K (show 0 < κ * L / 4 by positivity)).subset fun τ hτ => ⟨hτ.1, hτ.2.trans_le (leap_le _ _ _)⟩
  have hball : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ τ ∈ hfin.toFinset, Metric.ball (L, d, (τ : ℝ), leap (s.2.2 i) a τ) ρ ⊆ quiet κ := by
    refine (Finset.eventually_all _).2 fun τ _ => ?_
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (quiet_open κ) _ (h τ)
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    exact (Metric.ball_subset_ball hr.2.le).trans hb
  obtain ⟨ρ, hb, hρ⟩ := (hball.and self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρ
  set η := min (ρ / 4) (min (1 / 2) (κ * L / 16)) with hη
  have hη0 : 0 < η := by positivity
  have m1 : η ≤ ρ / 4 := min_le_left _ _
  have m2 : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : η ≤ κ * L / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have c1 := (lin_continuous c w).tendsto s
  have c2 : Tendsto (fun s' : ChartScales => s'.2.1 i) (𝓝 s) (𝓝 d) := ((continuous_apply i).comp continuous_snd.fst).tendsto s
  have c3 : Tendsto (fun s' : ChartScales => s'.2.2 i) (𝓝 s) (𝓝 (s.2.2 i)) := ((continuous_apply i).comp continuous_snd.snd).tendsto s
  filter_upwards [c1 (Metric.ball_mem_nhds _ hη0), c1 (lt_mem_nhds (show L / 2 < L by linarith)), c2 (Metric.ball_mem_nhds _ hη0),
    c3 (leap_close (s.2.2 i) hη0 K)] with s' g1 g2 g3 g4 t
  obtain ⟨l, l1, l2⟩ := g4
  have g1 : |lin c w s' - L| < η := g1
  have g2 : L / 2 < lin c w s' := g2
  have g3 : |s'.2.1 i - d| < η := g3
  obtain ⟨τ, rfl⟩ := l.surjective t
  have hlt := l1 τ
  by_cases ht : (l τ : ℝ) ≤ s'.2.1 i
  · have hK : τ ≤ K := by
      refine NNReal.coe_le_coe.1 (le_trans ?_ (Real.le_coe_toNNReal _))
      linarith [(abs_lt.1 g3).2, (abs_le.1 hlt).1]
    have hj := l2 τ hK a
    by_cases hτ : κ * L / 4 < |leap (s.2.2 i) a τ|
    · refine hb τ (hfin.mem_toFinset.2 ⟨hK, hτ⟩) ?_
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      simp only [Real.dist_eq]
      exact max_lt (by linarith) (max_lt (by linarith) (max_lt (by linarith) (by linarith)))
    · rw [quiet_iff]
      have h1 : |leap (s'.2.2 i) a (l τ)| < κ * lin c w s' := by
        have := abs_sub_abs_le_abs_sub (leap (s'.2.2 i) a (l τ)) (leap (s.2.2 i) a τ)
        have h3 : κ * (L / 2) < κ * lin c w s' := by gcongr
        have : 0 < κ * L := by positivity
        linarith [not_lt.1 hτ]
      exact ⟨fun _ => h1.ne, fun _ => h1⟩
  · rw [quiet_iff]
    exact ⟨fun h => absurd h ht, fun h => absurd h.le ht⟩

theorem calm_open (c : FiniteChartCode) : IsOpen (Calm c) := by
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨h0, h1⟩
  have hc := lin_continuous c (centralForm c)
  rcases lt_or_gt_of_ne h0 with h | h
  · filter_upwards [(hc.tendsto s) (gt_mem_nhds h)] with s' hs'
    exact ⟨ne_of_lt hs', fun h2 => absurd h2 (not_lt.2 (le_of_lt hs'))⟩
  have h2 : ∀ᶠ s' in 𝓝 s, ∀ i ∈ Finset.range c.key.schema.sweeps, ∀ κ ∈ (cutoffs_finite c).toFinset, ∀ a : Fin 2, ∀ t : ℝ≥0,
      (lin c (centralForm c) s', s'.2.1 i, (t : ℝ), leap (s'.2.2 i) a t) ∈ quiet κ := by
    refine (Finset.eventually_all _).2 fun i hi => (Finset.eventually_all _).2 fun κ hκ => eventually_all.2 fun a => ?_
    have hκ := (cutoffs_finite c).mem_toFinset.1 hκ
    have h3 := h1 h i (Finset.mem_range.1 hi) κ hκ a
    exact quiet_near c _ i a (by exact_mod_cast hκ.1) s h fun t => quiet_iff.2 ⟨h3.1 t, h3.2 t⟩
  filter_upwards [h2, (hc.tendsto s) (lt_mem_nhds h)] with s' h3 h4
  exact ⟨ne_of_gt h4, fun _ i hi κ hκ a =>
    have h5 := fun t => quiet_iff.1 (h3 i (Finset.mem_range.2 hi) κ ((cutoffs_finite c).mem_toFinset.2 hκ) a t)
    ⟨fun t => (h5 t).1, fun t => (h5 t).2⟩⟩

/-- Scales with a jump near the cutoff κ, or a jump not much smaller near the end. -/
def Loud (c : FiniteChartCode) (w : Fin c.firsts → ℝ) (i : ℕ) (κ lam ε : ℝ) : Set ChartScales :=
  {s | lam < lin c w s ∧ ∃ (a : Fin 2) (t : ℝ≥0), (t : ℝ) < s.2.1 i + ε ∧ κ * lin c w s - ε < |leap (s.2.2 i) a t| ∧
    (|leap (s.2.2 i) a t| < κ * lin c w s + ε ∨ s.2.1 i - ε < t)}

theorem loud_open (c : FiniteChartCode) (w : Fin c.firsts → ℝ) (i : ℕ) (κ lam ε : ℝ) : IsOpen (Loud c w i κ lam ε) := by
  let A : Set (ℝ × ℝ × ℝ × ℝ) := {q | q.2.2.1 < q.2.1 + ε ∧ κ * q.1 - ε < |q.2.2.2| ∧ (|q.2.2.2| < κ * q.1 + ε ∨ q.2.1 - ε < q.2.2.1)}
  have hA : IsOpen A := by
    have a1 : IsOpen {q : ℝ × ℝ × ℝ × ℝ | q.2.2.1 < q.2.1 + ε} := isOpen_lt (by fun_prop) (by fun_prop)
    have a2 : IsOpen {q : ℝ × ℝ × ℝ × ℝ | κ * q.1 - ε < |q.2.2.2|} := isOpen_lt (by fun_prop) (by fun_prop)
    have a3 : IsOpen {q : ℝ × ℝ × ℝ × ℝ | |q.2.2.2| < κ * q.1 + ε} := isOpen_lt (by fun_prop) (by fun_prop)
    have a4 : IsOpen {q : ℝ × ℝ × ℝ × ℝ | q.2.1 - ε < q.2.2.1} := isOpen_lt (by fun_prop) (by fun_prop)
    exact a1.inter (a2.inter (a3.union a4))
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨h0, a, t, h1⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hA (lin c w s, s.2.1 i, (t : ℝ), leap (s.2.2 i) a t) h1
  have hη : 0 < ρ / 4 := by positivity
  have c1 := (lin_continuous c w).tendsto s
  have c2 : Tendsto (fun s' : ChartScales => s'.2.1 i) (𝓝 s) (𝓝 (s.2.1 i)) := ((continuous_apply i).comp continuous_snd.fst).tendsto s
  have c3 : Tendsto (fun s' : ChartScales => s'.2.2 i) (𝓝 s) (𝓝 (s.2.2 i)) := ((continuous_apply i).comp continuous_snd.snd).tendsto s
  filter_upwards [c1 (Metric.ball_mem_nhds _ hη), c1 (lt_mem_nhds h0), c2 (Metric.ball_mem_nhds _ hη), c3 (leap_close (s.2.2 i) hη t)] with s' g1 g2 g3 g4
  obtain ⟨l, l1, l2⟩ := g4
  refine ⟨g2, a, l t, ?_⟩
  refine hb (a := (lin c w s', s'.2.1 i, (l t : ℝ), leap (s'.2.2 i) a (l t))) ?_
  have g1 : |lin c w s' - lin c w s| < ρ / 4 := g1
  have g3 : |s'.2.1 i - s.2.1 i| < ρ / 4 := g3
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  simp only [Real.dist_eq]
  exact max_lt (by linarith) (max_lt (by linarith) (max_lt (by linarith [l1 t]) (by linarith [l2 t le_rfl a])))

/-- Scales which are not calm are loud, for every ε. -/
theorem not_calm {c : FiniteChartCode} {s : ChartScales} (h0 : lin c (centralForm c) s ≠ 0) (h : s ∉ Calm c) :
    ∃ i < c.key.schema.sweeps, ∃ κ ∈ cutoffs c, 0 < lin c (centralForm c) s ∧
      ∀ lam ε : ℝ, 0 < ε → lam < lin c (centralForm c) s → s ∈ Loud c (centralForm c) i κ lam ε := by
  by_contra hn
  push Not at hn
  refine h ⟨h0, fun hL i hi κ hκ a => ?_⟩
  obtain ⟨lam, ε, hε, hlam, h1⟩ := hn i hi κ hκ hL
  refine ⟨fun t ht he => h1 ⟨hlam, a, t, by linarith, by linarith, Or.inl (by linarith)⟩, fun t ht => ?_⟩
  by_contra h2
  exact h1 ⟨hlam, a, t, by linarith, by linarith [not_lt.1 h2], Or.inr (by linarith)⟩

/-- The jumps of the path of a word are its steps. -/
theorem word_leap {P : ℝ} (hP : 1 < P) (w : List S08.RawMove) (a : Fin 2) (t : ℝ≥0) (h : leap (stepWordPath P w) a t ≠ 0) :
    ∃ (l : ℕ) (z : S08.RawMove), w[l]? = some z ∧ |leap (stepWordPath P w) a t| = |(z.2 : ℝ)| / P ∧ (t : ℝ) = (l + 1) / F05.peelingTime P := by
  have hP0 : 0 < P := by linarith
  have hm := P163.clockMesh_pos hP
  have hT := P163.clock_pos hP
  have hmT : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  have ht : 0 < t := pos_iff_ne_zero.2 (by rintro rfl; exact h (leap_zero _ _))
  let y : ℕ → ℝ := fun n => (WithLp.toLp 2 ![((wordEndpoint (w.take n)).1 : ℝ) / P, ((wordEndpoint (w.take n)).2 : ℝ) / P] : EuclideanSpace ℝ (Fin 2)) a
  have e : (fun r => stepWordPath P w r a) = fun r : ℝ≥0 => y ⌊r / P163.clockMesh P⌋₊ := by
    funext r; rw [P966.stepWordPath_apply hP]
  have e1 : leap (stepWordPath P w) a t = y ⌊t / P163.clockMesh P⌋₊ - Function.leftLim (fun r : ℝ≥0 => y ⌊r / P163.clockMesh P⌋₊) t := by
    unfold leap; rw [e]; exact congrArg (· - _) (congrFun e t)
  obtain ⟨l, h1, h2, h3⟩ := P163.floor_path_jump hm ht y (fun h' => h (by rw [e1, h', sub_self]))
  rw [e1, h2, h3] at h ⊢
  have ht' : (t : ℝ) = (l + 1) / F05.peelingTime P := by rw [h1]; push_cast; rw [hmT]; ring
  cases hz : w[l]? with
  | none =>
    exfalso; apply h
    simp only [y, List.take_add_one, hz, Option.toList_none, List.append_nil, sub_self]
  | some z =>
    refine ⟨l, z, hz, ?_, ht'⟩
    have e2 : y (l + 1) - y l = if (z.1 = .left ↔ a = 0) then (z.2 : ℝ) / P else 0 := by
      simp only [y, List.take_add_one, hz, Option.toList_some]
      rcases z with ⟨s, d⟩
      cases s <;> fin_cases a <;> simp [wordEndpoint, add_div]
    rw [e2] at h ⊢
    split_ifs at h ⊢ with h4
    · rw [abs_div, abs_of_pos hP0]
    · exact absurd rfl h

/-- A loud key has a hit in its word. -/
theorem loud_hit (c : FiniteChartCode) (w : Fin c.firsts → ℝ) {i : ℕ} (hi : i < c.key.schema.sweeps) {κ lam ε P : ℝ} (hκ : 0 < κ)
    (hε : ε ≤ κ * lam) (hP : 1 < P) (k : RawChartKey c) (h : keyScales c P k ∈ Loud c w i κ lam ε) :
    lam < lin c w (keyScales c P k) ∧ Hit P ε (κ * lin c w (keyScales c P k)) (keyWord c k i) := by
  obtain ⟨h0, a, t, -, h2, h3⟩ := h
  have hT := P163.clock_pos hP
  have h4 : κ * lam < κ * lin c w (keyScales c P k) := by gcongr
  obtain ⟨l, z, e1, e2, e3⟩ := word_leap hP (keyWord c k i) a t (abs_pos.1 (by
    change _ < |leap (stepWordPath P (keyWord c k i)) a t| at h2; linarith))
  have e4 : (keyScales c P k).2.1 i = ((keyWord c k i).length : ℝ) / F05.peelingTime P := ite_eq_left hi
  change _ < |leap (stepWordPath P (keyWord c k i)) a t| at h2
  change |leap (stepWordPath P (keyWord c k i)) a t| < _ ∨ _ at h3
  rw [e2] at h2 h3
  refine ⟨h0, l, z, e1, h2, h3.imp_right fun h5 => ?_⟩
  rw [e4, e3, sub_lt_iff_lt_add, div_lt_iff₀ hT, add_mul, div_mul_cancel₀ _ hT.ne'] at h5
  linarith

end CriticalFK.P1956
