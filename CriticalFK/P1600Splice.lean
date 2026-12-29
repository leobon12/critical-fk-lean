import CriticalFK.P1600Late
import CriticalFK.P542Restrict

/-! P1600: a recoupling whose bounds hold from stage N on becomes a recoupling in the sense of `P1382.Follows` when the
first N stages are left out, and also when one of them is kept as stage 0. The clauses of an extraction pass from these
subsequences back to the whole sequence. So the pieces of `P1382Plan` can be used for a family as they are. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1600
open I01 P1382

/-- Stage j₀, then all stages above N. -/
def splice (N j₀ : ℕ) : ℕ → ℕ
  | 0 => j₀
  | n + 1 => n + 1 + N

theorem splice_mono {N j₀ : ℕ} (h : j₀ ≤ N) : StrictMono (splice N j₀) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  cases n with
  | zero => change j₀ < 0 + 1 + N; omega
  | succ n => change n + 1 + N < n + 1 + 1 + N; omega

theorem up {N : ℕ} {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (n + 1 + N)) : ∀ᶠ j in atTop, P j := by
  rw [← map_add_atTop_eq_nat (1 + N), eventually_map]
  exact h.mono fun n hn => by rwa [← add_assoc]

theorem ev {N j₀ : ℕ} {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (splice N j₀ n)) : ∀ᶠ j in atTop, P j :=
  up ((tendsto_add_atTop_nat 1).eventually h)

theorem tend {N j₀ : ℕ} {X : Type*} {F : Filter X} {f : ℕ → X} (h : Tendsto (fun n => f (splice N j₀ n)) atTop F) :
    Tendsto f atTop F := fun _ hs => ev (h hs)

theorem every {N : ℕ} {P : ℕ → Prop} (h : ∀ j₀ ≤ N, ∀ n, P (splice N j₀ n)) (j : ℕ) : P j := by
  by_cases hj : j ≤ N
  · exact h j hj 0
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 + N := ⟨j - N - 1, by omega⟩
    exact h 0 (Nat.zero_le N) (n + 1)

/-- Witnesses for the first stages and for the late ones, put together. -/
theorem exists_splice {N : ℕ} {W : ℕ → Type*} {A : ∀ j, W j → Prop} (h0 : ∀ j ≤ N, ∃ w, A j w)
    (w1 : ∀ n, W (n + 1 + N)) (h1 : ∀ n, A _ (w1 n)) :
    ∃ w : ∀ j, W j, (∀ j, A j (w j)) ∧ ∀ n, w (n + 1 + N) = w1 n := by
  have h : ∀ j, ∃ w, A j w ∧ ∀ n (e : n + 1 + N = j), w = e ▸ w1 n := by
    intro j
    by_cases hj : j ≤ N
    · obtain ⟨w, hw⟩ := h0 j hj
      exact ⟨w, hw, fun n e => by omega⟩
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 + N := ⟨j - N - 1, by omega⟩
      refine ⟨w1 n, h1 n, fun m e => ?_⟩
      obtain rfl : m = n := by omega
      rfl
  choose w a b using h
  exact ⟨w, a, fun n => b _ n rfl⟩

theorem fullLoop_splice {N : ℕ} {x : ℕ → S09.FiniteSample} {y : S09.SphereSample}
    {H : ∀ n, S09.Source (x n) ≃ₜ ST3.Sphere}
    (h : ∀ j₀ ≤ N, S09.FullLoopComparison (fun n => x (splice N j₀ n)) y fun n => H (splice N j₀ n)) :
    S09.FullLoopComparison x y H := by
  obtain ⟨η, a, b⟩ := h 0 (Nat.zero_le N)
  obtain ⟨w, h1, h2⟩ := exists_splice (N := N) (W := fun n => S09.SourceLoop (x n) → ST3.ParametrizedLoop)
    (A := fun n η => ∀ i, Function.Injective (η i) ∧ Set.range (η i) = H n ''
      ST1.interfaceTrace (ST1.representative (x n).2.1).1.val (ST1.representative (x n).2.1).2 i)
    (fun j hj => by obtain ⟨η, a, -⟩ := h j hj; exact ⟨η 0, a 0⟩) (fun n => η (n + 1)) (fun n => a (n + 1))
  refine ⟨w, h1, fun ε hε => up (N := N) ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (b ε hε)] with n hn
  rw [h2 n]; exact hn

theorem finiteWeakly_splice {N : ℕ} {μ : ℕ → Measure ST3.Sphere} {ν : Measure ST3.Sphere}
    (h : ∀ j₀ ≤ N, S09.FiniteWeakly (fun n => μ (splice N j₀ n)) ν) : S09.FiniteWeakly μ ν :=
  ⟨every fun j hj => (h j hj).1, (h 0 (Nat.zero_le N)).2.1, fun f hf hb => tend ((h 0 (Nat.zero_le N)).2.2 f hf hb)⟩

theorem marked_splice {N : ℕ} {x : ℕ → S09.FiniteMarked} {y : S09.SphereMarked}
    (h : ∀ j₀ ≤ N, S09.MarkedComparison (fun n => x (splice N j₀ n)) y) : S09.MarkedComparison x y := by
  obtain ⟨H, θ, a, b, c, ⟨η, d, d'⟩, e, f, g, i, k, l⟩ := h 0 (Nat.zero_le N)
  obtain ⟨w, h1, h2⟩ := exists_splice (N := N)
    (W := fun n => (S09.Source (x n).1 ≃ₜ ST3.Sphere) × ST3.ParametrizedLoop ×
      (S09.SourceLoop (x n).1 → ST3.ParametrizedLoop))
    (A := fun n w => S09.PositivePlacement (x n).1 w.1 ∧ IsFiniteMeasure (S09.placedArea (x n).1 w.1) ∧
      (Function.Injective w.2.1 ∧ Set.range w.2.1 = w.1 ''
        ST1.interfaceTrace (ST1.representative (x n).1.2.1).1.val (ST1.representative (x n).1.2.1).2 (x n).2.1) ∧
      ∀ i, Function.Injective (w.2.2 i) ∧ Set.range (w.2.2 i) = w.1 ''
        ST1.interfaceTrace (ST1.representative (x n).1.2.1).1.val (ST1.representative (x n).1.2.1).2 i)
    (fun j hj => by
      obtain ⟨H, θ, a, -, c, ⟨η, d, -⟩, e, -⟩ := h j hj
      exact ⟨(H 0, θ 0, η 0), a 0, c.1 0, e 0, d 0⟩)
    (fun n => (H (n + 1), θ (n + 1), η (n + 1))) (fun n => ⟨a (n + 1), c.1 (n + 1), e (n + 1), d (n + 1)⟩)
  have t := tendsto_add_atTop_nat 1
  have T : ∀ {X : Type} [TopologicalSpace X] {l : X} {F : ∀ n, (S09.Source (x n).1 ≃ₜ ST3.Sphere) × ST3.ParametrizedLoop ×
      (S09.SourceLoop (x n).1 → ST3.ParametrizedLoop) → X},
      Tendsto (fun n => F (n + 1 + N) (H (n + 1), θ (n + 1), η (n + 1))) atTop (𝓝 l) →
        Tendsto (fun n => F n (w n)) atTop (𝓝 l) := fun {X _ l F} hF s hs => up (N := N) (by
    filter_upwards [hF hs] with n hn
    rw [h2 n]; exact hn)
  refine ⟨fun n => (w n).1, fun n => (w n).2.1, fun n => (h1 n).1, fun ε hε => up (N := N) ?_,
    ⟨fun n => (h1 n).2.1, c.2.1, fun φ hφ hb => ?_⟩, ⟨fun n => (w n).2.2, fun n => (h1 n).2.2.2, fun ε hε => up (N := N) ?_⟩,
    fun n => (h1 n).2.2.1, ?_, fun s => ?_, fun s => ?_, fun s => tend (k s), tend l⟩
  · filter_upwards [t.eventually (b ε hε)] with n hn
    rw [h2 n]; exact hn
  · exact T (F := fun n w => ∫ p, φ p ∂S09.placedArea (x n).1 w.1) ((c.2.2 φ hφ hb).comp t)
  · filter_upwards [t.eventually (d' ε hε)] with n hn
    rw [h2 n]; exact hn
  · exact T (F := fun n w => ST3.dLoop (ST3.loopOf w.2.1) y.2.1) (f.comp t)
  · exact T (F := fun n w => (S09.placedArea (x n).1 w.1 (S08.sideDomain (ST3.loopOf w.2.1) s)).toReal) ((g s).comp t)
  · exact T (F := fun n w => w.1 ((x n).1.2.2.val s)) ((i s).comp t)

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem spatial_splice {N : ℕ} {x : RawSurfaceData Ω} {ω : Ω}
    (h : ∀ j₀ ≤ N, (x.restrict (splice N j₀)).SpatialComparison ω) : x.SpatialComparison ω := by
  obtain ⟨-, h2, -, -, h5, ⟨η, a, b⟩, -, h9⟩ := h 0 (Nat.zero_le N)
  refine ⟨every fun j hj => (h j hj).1, fun ε hε => ev (N := N) (j₀ := 0) (h2 ε hε),
    finiteWeakly_splice fun j hj => (h j hj).2.2.1, fullLoop_splice fun j hj => (h j hj).2.2.2.1,
    fun i => tend (N := N) (j₀ := 0) (h5 i), ?_, marked_splice fun j hj => (h j hj).2.2.2.2.2.2.1,
    tend (N := N) (j₀ := 0) h9⟩
  obtain ⟨w, h1, h2⟩ := exists_splice (N := N) (W := fun _ => ST3.ParametrizedLoop)
    (A := fun j η => Function.Injective η ∧ Set.range η = x.primary.placement ω j '' ST1.interfaceTrace
        (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val
        (ST1.representative (x.primary.finite j ω).2.1.1.1).2 (markedLoop (x.primary.finite j ω)).loop)
    (fun j hj => by obtain ⟨η, a, -⟩ := (h j hj).2.2.2.2.2.1; exact ⟨η 0, a 0⟩) (fun n => η (n + 1))
    (fun n => a (n + 1))
  refine ⟨w, h1, fun s hs => up (N := N) ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (b hs)] with n hn
  rw [h2 n]; exact hn

/-- The list of events with a growing number of controlled events. -/
def grow (e : Events Ω) : Events Ω := ⟨e.stage, e.limit, fun j => (Finset.range (j + 1)).sup e.count⟩

omit [MeasurableSpace Ω] in
theorem count_le_grow (e : Events Ω) {i j : ℕ} (h : i ≤ j) : e.count i ≤ (grow e).count j :=
  Finset.le_sup (f := e.count) (Finset.mem_range.2 (by omega))

/-- Without the first stages, and with one of them as stage 0, a late recoupling is one in the sense of P1382. -/
theorem FollowsLate.splice {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (h : FollowsLate x (grow e) y r) :
    ∃ N, ∀ j₀ ≤ N, Follows x e (y.restrict (splice N j₀)) (r ∘ splice N j₀) := by
  obtain ⟨h1, h2, h3, π, Z, N, a1, a2, a3, a4, a5, a6, a7⟩ := h
  refine ⟨N, fun j₀ hj => ⟨h1.comp (splice_mono hj), h2, ?_, π, fun j => Z (P1600.splice N j₀ j), a1, a2, a3,
    fun j => a4 _, a5.mono fun ω h j => h _, fun j => ?_, fun j => ?_⟩⟩
  · change y.primary.scale ∘ _ = _; rw [h3]; rfl
  · cases j with
    | zero => rw [pow_zero]; exact prob_le_one (μ := y.primary.law)
    | succ n =>
      refine (measure_mono ?_).trans ((a6 (n + 1 + N) (Nat.le_add_left _ _)).trans
        (pow_le_pow_right_of_le_one' (by simp) (Nat.le_add_right _ _)))
      rintro ω ⟨c, h4, h5⟩
      exact ⟨c, h4.trans (count_le_grow e (Nat.le_add_right _ _)), h5⟩
  · cases j with
    | zero => rw [pow_zero]; exact prob_le_one (μ := y.primary.law)
    | succ n =>
      refine (measure_mono ?_).trans ((a7 (n + 1 + N) (Nat.le_add_left _ _)).trans
        (pow_le_pow_right_of_le_one' (by simp) (Nat.le_add_right _ _)))
      rintro ω ⟨c, h4, h5⟩
      exact ⟨c, h4.trans (count_le_grow e (Nat.le_add_right _ _)), h5⟩

end CriticalFK.P1600
