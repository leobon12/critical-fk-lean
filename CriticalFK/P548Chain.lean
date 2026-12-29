import CriticalFK.S17DefsPorts
import CriticalFK.S12DefsObservations

/-! P548: a path which passes through the same chain of small balls as a given path satisfies the same finite list of
open conditions, in the same order (deterministic; no hypotheses). -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P548

variable {X : Type*} [MetricSpace X]

/-- The path p goes through the balls around p₀(i/N), in this order, at the times s i. -/
def Chain (p₀ p : ℝ → X) (N : ℕ) (ρ : ℝ) (s : ℕ → ℝ) : Prop :=
  Monotone s ∧ s 0 = 0 ∧ s N = 1 ∧ ∀ i < N, ∀ u ∈ Icc (s i) (s (i + 1)), dist (p u) (p₀ ((i : ℝ) / N)) < ρ

theorem exists_segment {s : ℕ → ℝ} {a b : ℕ} (hab : a < b) {u : ℝ} (hu : u ∈ Icc (s a) (s b)) :
    ∃ i, a ≤ i ∧ i < b ∧ u ∈ Icc (s i) (s (i + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, Nat.lt_succ_self a, hu⟩
  | succ b hb ih =>
    rcases le_total u (s b) with h | h
    · obtain ⟨i, h1, h2, h3⟩ := ih ⟨hu.1, h⟩
      exact ⟨i, h1, h2.trans (Nat.lt_succ_self b), h3⟩
    · exact ⟨b, (Nat.le_succ a).trans hb, Nat.lt_succ_self b, h, hu.2⟩

/-- The time change of a chain. -/
def clockOf (s : ℕ → ℝ) (N : ℕ) (v : ℝ) : ℝ := s ⌊v * N⌋₊

theorem chain_close {p₀ p : ℝ → X} {N : ℕ} (hN : 0 < N) {ρ : ℝ}
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u'| ≤ 1 / N → dist (p₀ u) (p₀ u') < ρ)
    {s : ℕ → ℝ} (h : Chain p₀ p N ρ s) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {u : ℝ}
    (hu : u ∈ Icc (clockOf s N a) (clockOf s N b)) : ∃ v ∈ Icc a b, dist (p u) (p₀ v) < 2 * ρ := by
  obtain ⟨hs, -, -, hc⟩ := h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hb0 : 0 ≤ b := ha.trans hab
  have ha1 : a ≤ 1 := hab.trans hb
  have fl : ∀ x : ℝ, 0 ≤ x → (⌊x * N⌋₊ : ℝ) / N ≤ x ∧ x ≤ (⌊x * N⌋₊ : ℝ) / N + 1 / N := fun x hx => by
    have h1 := Nat.floor_le (mul_nonneg hx hN'.le)
    have h2 := Nat.lt_floor_add_one (x * N)
    rw [← add_div, div_le_iff₀ hN', le_div_iff₀ hN']
    exact ⟨h1, h2.le⟩
  have fN : ∀ x : ℝ, x ≤ 1 → ⌊x * N⌋₊ ≤ N := fun x hx => Nat.floor_le_of_le (by nlinarith)
  have key : ∀ i < N, ∀ v ∈ Icc (0 : ℝ) 1, |(i : ℝ) / N - v| ≤ 1 / N → u ∈ Icc (s i) (s (i + 1)) →
      dist (p u) (p₀ v) < 2 * ρ := fun i hi v hv hd hui => by
    have h1 := hc i hi u hui
    have h2 := hf ((i : ℝ) / N) ⟨by positivity, by
      rw [div_le_one hN']; exact_mod_cast hi.le⟩ v hv hd
    linarith [dist_triangle (p u) (p₀ ((i : ℝ) / N)) (p₀ v)]
  have hle : ⌊a * N⌋₊ ≤ ⌊b * N⌋₊ := Nat.floor_le_floor (by nlinarith)
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨i, h1, h2, h3⟩ := exists_segment hlt hu
    have hiN : i < N := h2.trans_le (fN b hb)
    have hib : (i : ℝ) / N ≤ b := le_trans (by gcongr) (fl b hb0).1
    have hia : a ≤ (i : ℝ) / N + 1 / N := (fl a ha).2.trans (by gcongr)
    refine ⟨max a (i / N), ⟨le_max_left _ _, max_le hab hib⟩, key i hiN _
      ⟨ha.trans (le_max_left _ _), max_le ha1 (hib.trans hb)⟩ ?_ h3⟩
    rcases le_total a ((i : ℝ) / N) with h | h
    · rw [max_eq_right h, sub_self, abs_zero]; positivity
    · rw [max_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; linarith
  · unfold clockOf at hu
    rw [← heq] at hu
    have hua : u = s ⌊a * N⌋₊ := le_antisymm hu.2 hu.1
    rcases (fN a ha1).lt_or_eq with hlt | hNe
    · refine ⟨a, ⟨le_rfl, hab⟩, key _ hlt a ⟨ha, ha1⟩ ?_ ⟨hua.ge, hua.le.trans (hs (Nat.le_succ _))⟩⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (fl a ha).1)]
      linarith [(fl a ha).2]
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      have h1 := (fl a ha).1
      rw [hNe, div_self hN'.ne'] at h1
      refine ⟨a, ⟨le_rfl, hab⟩, key M (Nat.lt_succ_self M) a ⟨ha, ha1⟩ ?_ ?_⟩
      · rw [show a = 1 from le_antisymm ha1 h1, abs_sub_comm]
        have : (1 : ℝ) - (M : ℝ) / ((M + 1 : ℕ) : ℝ) = 1 / ((M + 1 : ℕ) : ℝ) := by
          rw [eq_div_iff hN'.ne', sub_mul, div_mul_cancel₀ _ hN'.ne']; push_cast; ring
        rw [this, abs_of_nonneg (by positivity)]
      · rw [hua, hNe]; exact ⟨hs (Nat.le_succ M), le_rfl⟩

theorem exists_fine {p₀ : ℝ → X} (hp : Continuous p₀) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, 0 < N ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u'| ≤ 1 / N → dist (p₀ u) (p₀ u') < ρ := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (hp.continuousOn (s := Icc (0 : ℝ) 1))) ρ hρ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  exact ⟨n + 1, Nat.succ_pos n, fun u hu u' hu' hd => h u hu u' hu' (by
    rw [Real.dist_eq]; push_cast at hd; exact hd.trans_lt hn)⟩

/-- Finitely many open conditions on pieces of p₀ hold for every path in a fine chain around p₀. -/
theorem exists_chain {ι : Type*} [Finite ι] {p₀ : ℝ → X} (hp : Continuous p₀) {a b : ι → ℝ} {U : ι → Set X}
    (hab : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) (hU : ∀ i, IsOpen (U i)) (h : ∀ i, p₀ '' Icc (a i) (b i) ⊆ U i) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ N : ℕ, 0 < N →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u'| ≤ 1 / N → dist (p₀ u) (p₀ u') < ρ) →
      ∀ (p : ℝ → X) (s : ℕ → ℝ), Chain p₀ p N ρ s →
        ∀ i, p '' Icc (clockOf s N (a i)) (clockOf s N (b i)) ⊆ U i := by
  have h1 : ∀ i, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.thickening (2 * ρ) (p₀ '' Icc (a i) (b i)) ⊆ U i := fun i => by
    obtain ⟨δ, hδ, hs⟩ := (isCompact_Icc.image hp).exists_thickening_subset_open (hU i) (h i)
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ρ hρ
    exact (Metric.thickening_mono (by linarith [hρ.2]) _).trans hs
  filter_upwards [eventually_all.2 h1] with ρ hρ N hN hf p s hc i
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, hd⟩ := chain_close hN hf hc (hab i).1 (hab i).2.1 (hab i).2.2 hu
  exact hρ i (Metric.mem_thickening_iff.2 ⟨_, ⟨v, hv, rfl⟩, hd⟩)

theorem clockOf_mono {s : ℕ → ℝ} (hs : Monotone s) (N : ℕ) : Monotone (clockOf s N) := fun _ _ h =>
  hs (Nat.floor_le_floor (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N)))

theorem clockOf_zero {s : ℕ → ℝ} (h : s 0 = 0) (N : ℕ) : clockOf s N 0 = 0 := by simp [clockOf, h]

theorem clockOf_one {s : ℕ → ℝ} {N : ℕ} (h : s N = 1) : clockOf s N 1 = 1 := by simp [clockOf, h]

theorem clockOf_mem {p₀ p : ℝ → X} {N : ℕ} {ρ : ℝ} {s : ℕ → ℝ} (h : Chain p₀ p N ρ s) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : clockOf s N v ∈ Icc (0 : ℝ) 1 := by
  have := clockOf_mono h.1 N hv.1
  have h2 := clockOf_mono h.1 N hv.2
  rw [clockOf_zero h.2.1] at this
  rw [clockOf_one h.2.2.1] at h2
  exact ⟨this, h2⟩

/-- Open conditions with visits in weak order can be met with visits in strict order. -/
theorem accepts_of_monotone {t : S12.BufferedTest X} (h1 : ∀ i, IsOpen (t.port i))
    (h3 : ∀ q ∈ t.subpaths, IsOpen q.2.2) {p : ℝ → X} (hp : Continuous p) {v : Fin t.ports → ℝ} (hv : Monotone v)
    (hI : ∀ i, v i ∈ Icc (0 : ℝ) 1 ∧ p (v i) ∈ t.port i) (hc : p '' Icc 0 1 ⊆ t.confinement)
    (hs : ∀ q ∈ t.subpaths, q.1 ≤ q.2.1 ∧ p '' Icc (v q.1) (v q.2.1) ⊆ q.2.2) : t.Accepts p := by
  let f : ℝ → Fin t.ports → ℝ := fun η i => (1 - η) * v i + η * (((i : ℕ) : ℝ) + 1) / (t.ports + 1)
  have hlim : ∀ i, Tendsto (fun η => f η i) (𝓝[>] 0) (𝓝 (v i)) := fun i => by
    have : Continuous fun η => f η i := by fun_prop
    have h := this.tendsto 0
    simp only [f, sub_zero, one_mul, zero_mul, zero_div, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have e1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, p (f η i) ∈ t.port i := eventually_all.2 fun i =>
    ((hp.tendsto _).comp (hlim i)).eventually ((h1 i).mem_nhds (hI i).2)
  have e2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ q : {q // q ∈ t.subpaths}, p '' Icc (f η q.1.1) (f η q.1.2.1) ⊆ q.1.2.2 := by
    have : Finite {q // q ∈ t.subpaths} := (List.finite_toSet t.subpaths).to_subtype
    refine eventually_all.2 fun ⟨q, hq⟩ => ?_
    obtain ⟨δ, hδ, hs'⟩ := isCompact_Icc.exists_thickening_subset_open ((h3 q hq).preimage hp)
      (image_subset_iff.1 (hs q hq).2)
    filter_upwards [(hlim q.1).eventually (Metric.ball_mem_nhds _ hδ),
      (hlim q.2.1).eventually (Metric.ball_mem_nhds _ hδ)] with η h4 h5
    rintro _ ⟨u, hu, rfl⟩
    simp only [Real.dist_eq, abs_lt] at h4 h5
    have hle : v q.1 ≤ v q.2.1 := hv (hs q hq).1
    refine hs' (Metric.mem_thickening_iff.2 ⟨max (v q.1) (min (v q.2.1) u), ⟨le_max_left _ _,
      max_le hle (min_le_left _ _)⟩, ?_⟩)
    have hu1 := hu.1
    have hu2 := hu.2
    rw [Real.dist_eq, abs_lt]
    rcases max_cases (v q.1) (min (v q.2.1) u) with h | h <;> rcases min_cases (v q.2.1) u with h' | h' <;>
      constructor <;> linarith
  obtain ⟨η, ⟨h4, h5⟩, hη0, hη1⟩ := ((e1.and e2).and (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
  have hm : (0 : ℝ) < t.ports + 1 := by positivity
  refine ⟨f η, fun i j hij => ?_, fun i => ⟨?_, h4 i⟩, hc, fun q hq => ⟨(hs q hq).1, h5 ⟨q, hq⟩⟩⟩
  · have h6 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    have h7 := mul_le_mul_of_nonneg_left (hv hij.le) (sub_nonneg.2 hη1.le)
    have h8 : η * (((i : ℕ) : ℝ) + 1) / (t.ports + 1) < η * (((j : ℕ) : ℝ) + 1) / (t.ports + 1) := by gcongr
    exact add_lt_add_of_le_of_lt h7 h8
  · have h6 : ((i : ℕ) : ℝ) + 1 ≤ t.ports + 1 := by
      have := i.2.le
      have : ((i : ℕ) : ℝ) ≤ t.ports := by exact_mod_cast this
      linarith
    have h7 : (((i : ℕ) : ℝ) + 1) / (t.ports + 1) ≤ 1 := (div_le_one hm).2 h6
    have h8 : 0 ≤ (((i : ℕ) : ℝ) + 1) / (t.ports + 1) := by positivity
    have h9 : f η i = (1 - η) * v i + η * ((((i : ℕ) : ℝ) + 1) / (t.ports + 1)) := by simp only [f]; ring
    rw [h9]
    obtain ⟨ha, hb⟩ := (hI i).1
    constructor <;> nlinarith

/-- Every path in a fine chain around an accepted path is accepted. -/
theorem accepts_of_chain {t : S12.BufferedTest X} (h1 : ∀ i, IsOpen (t.port i)) (h2 : IsOpen t.confinement)
    (h3 : ∀ q ∈ t.subpaths, IsOpen q.2.2) {p₀ : ℝ → X} (hp₀ : Continuous p₀) (h : t.Accepts p₀) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ N : ℕ, 0 < N →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u'| ≤ 1 / N → dist (p₀ u) (p₀ u') < ρ) →
      ∀ (p : ℝ → X) (s : ℕ → ℝ), Continuous p → Chain p₀ p N ρ s → t.Accepts p := by
  obtain ⟨v, hv, hp, hc, hs⟩ := h
  have : Finite {q // q ∈ t.subpaths} := (List.finite_toSet t.subpaths).to_subtype
  have e1 := exists_chain hp₀ (a := v) (b := v) (U := t.port) (fun i => ⟨(hp i).1.1, le_rfl, (hp i).1.2⟩) h1
    (fun i => by rw [Icc_self, image_singleton]; exact singleton_subset_iff.2 (hp i).2)
  have e2 := exists_chain (ι := Unit) hp₀ (a := fun _ => 0) (b := fun _ => 1) (U := fun _ => t.confinement)
    (fun _ => ⟨le_rfl, zero_le_one, le_rfl⟩) (fun _ => h2) fun _ => hc
  have e3 := exists_chain (ι := {q // q ∈ t.subpaths}) hp₀ (a := fun q => v q.1.1) (b := fun q => v q.1.2.1)
    (U := fun q => q.1.2.2) (fun q => ⟨(hp _).1.1, hv.monotone (hs q.1 q.2).1, (hp _).1.2⟩) (fun q => h3 q.1 q.2)
    fun q => (hs q.1 q.2).2
  filter_upwards [e1, e2, e3] with ρ a1 a2 a3 N hN hf p s hpc hch
  have b2 := a2 N hN hf p s hch ()
  rw [clockOf_zero hch.2.1, clockOf_one hch.2.2.1] at b2
  exact accepts_of_monotone h1 h3 hpc (v := fun i => clockOf s N (v i)) ((clockOf_mono hch.1 N).comp hv.monotone)
    (fun i => ⟨clockOf_mem hch (hp i).1, a1 N hN hf p s hch i ⟨_, ⟨le_rfl, le_rfl⟩, rfl⟩⟩) b2
    fun q hq => ⟨(hs q hq).1, a3 N hN hf p s hch ⟨q, hq⟩⟩

end CriticalFK.P548
