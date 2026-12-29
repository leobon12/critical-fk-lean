import CriticalFK.P2223Rows
import CriticalFK.P2025Defs

/-! P2201, part 1: one interface of a slice of a ring. The place of the slots between two lengths is the intersection of the parts of the slice between rational fractions around them (`Port`, `port_of`), forwards or backwards (d).
No exploration is used: slots and bases are compared directly (`sub_part`, `part_sub`). `converts_of`: two interfaces with one direction and the same parts convert. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2201
open I01 P2025 P2223
open P1867 (RingRun)
open P701 (affineSphere)

/-- The fractions q.1, q.2 stand strictly around a and b; for a ring which is counted backwards around 1 - b and 1 - a. -/
def Around (d : Bool) (a b : ℝ) (q : ℚ × ℚ) : Prop := 0 < q.1 ∧ q.2 < 1 ∧ if d then (q.1 : ℝ) < a ∧ b < q.2 else (q.1 : ℝ) < 1 - b ∧ 1 - a < q.2

section one
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The slots with positions between φ P and ψ P. -/
def window (x : RawSurfaceData Ω) (ω : Ω) (F : ℕ → List (ℕ × ℕ)) (φ ψ : ℝ) (j : ℕ) : Set ST1.Sphere :=
  gaugePlacement .marks x ω j '' ⋃ a ∈ {a : ℕ × ℕ | a ∈ F j ∧ φ * x.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ ψ * x.primary.scale j}, edges x ω j a.1

theorem trace_window (F : ℕ → List (ℕ × ℕ)) (α β : ℝ) : trace x ω F α β = ⋂ n : ℕ, spatialUpperLimit (window x ω F (α - 1 / (n + 1)) (β + 1 / (n + 1))) := rfl

/-- What is known of one interface: it has the length l, and the place of the slots between two lengths is read from the parts of the slice. -/
structure Port (x : RawSurfaceData Ω) (ω : Ω) (F : ℕ → List (ℕ × ℕ)) (l : ℝ) (d : Bool) (parts : ℚ × ℚ → Set ST1.Sphere) : Prop where
  covers : ∀ α β, 0 ≤ α → α < β → (Covers x.primary.scale F α β ↔ β ≤ l)
  places : ∀ α β, 0 < α → α ≤ β → β < l → trace x ω F α β = ⋂ q : ℚ × ℚ, ⋂ _ : Around d (α / l) (β / l) q, parts q

/-- The positions of a list are all numbers up to its length; the position 0 may be missing. -/
def Whole (F : List (ℕ × ℕ)) : Prop := (∀ a ∈ F, a.2 ≤ F.length) ∧ ∀ n : ℕ, 1 ≤ n → n < F.length → ∃ a ∈ F, a.2 = n

theorem covers_of {P : ℕ → ℝ} {F : ℕ → List (ℕ × ℕ)} {l : ℝ} (hP : Tendsto P atTop atTop) (hF : ∀ᶠ j in atTop, Whole (F j)) (hl : Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 l))
    {α β : ℝ} (h0 : 0 ≤ α) (h1 : α < β) : Covers P F α β ↔ β ≤ l := by
  constructor
  · intro h
    by_contra hn
    have hm : max α l < β := max_lt h1 (not_le.1 hn)
    have m1 := le_max_left α l
    have m2 := le_max_right α l
    set μ := max α l
    obtain ⟨j, j1, j2, j3, j4, j5⟩ := ((h (μ + (β - μ) / 3) (μ + 2 * (β - μ) / 3) (by linarith) (by linarith) (by linarith)).and (hF.and ((hl.eventually_lt_const (show l < μ + (β - μ) / 3 by linarith)).and
      ((hP.eventually_gt_atTop 0).and (hP.eventually_ge_atTop (3 / (β - μ))))))).exists
    have hp : 0 ≤ (μ + (β - μ) / 3) * P j := mul_nonneg (by linarith) j4.le
    have k1 := Nat.le_ceil ((μ + (β - μ) / 3) * P j)
    have k2 := Nat.ceil_lt_add_one hp
    rw [div_le_iff₀ (by linarith)] at j5
    obtain ⟨a, a1, a2⟩ := j1 ⌈(μ + (β - μ) / 3) * P j⌉₊ k1 (by nlinarith)
    have k3 := j2.1 a a1
    rw [a2] at k3
    rw [div_lt_iff₀ j4] at j3
    have k4 : (⌈(μ + (β - μ) / 3) * P j⌉₊ : ℝ) ≤ (F j).length := by exact_mod_cast k3
    linarith
  · intro h α' β' a1 a2 a3
    have ha : 0 < α' := h0.trans_lt a1
    filter_upwards [hF, hl.eventually_const_lt (a3.trans_le h), hP.eventually_gt_atTop 0] with j j1 j2 j3 n n1 n2
    rw [lt_div_iff₀ j3] at j2
    have n0 : (0 : ℝ) < n := (mul_pos ha j3).trans_le n1
    exact j1.2 n (by exact_mod_cast n0) (by exact_mod_cast n2.trans_lt j2)

variable {R : ∀ j, RingPanel (ST1.representative (x.primary.finite j ω).2.1.1.1)} {F : ℕ → List (ℕ × ℕ)} {lo hi lo' hi' : ℕ → ℕ} {d : Bool} {A l s t φ ψ : ℝ}

/-- The slots of a window lie in a part which reaches farther. -/
theorem sub_part (hP : Tendsto x.primary.scale atTop atTop) (K : Seated x ω R F lo hi d) (h1 : Tendsto (fun j => (lo j : ℝ) / x.primary.scale j) atTop (𝓝 A)) (h2 : Tendsto (fun j => (hi j : ℝ) / x.primary.scale j) atTop (𝓝 (A + l)))
    (h3 : Tendsto (fun j => (lo' j : ℝ) / x.primary.scale j) atTop (𝓝 (A + s * l))) (h4 : Tendsto (fun j => (hi' j : ℝ) / x.primary.scale j) atTop (𝓝 (A + t * l)))
    (h : if d then s * l < φ ∧ ψ < t * l else s * l < l - ψ ∧ l - φ < t * l) :
    spatialUpperLimit (window x ω F φ ψ) ⊆ spatialUpperLimit fun j => gaugePlacement .marks x ω j '' (R j).slice (lo' j) (hi' j) := by
  obtain ⟨ε, hε, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ (if d then s * l + 4 * ε ≤ φ else s * l + 4 * ε ≤ l - ψ) ∧ if d then ψ + 4 * ε ≤ t * l else l - φ + 4 * ε ≤ t * l := by
    cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢
    · exact ⟨min (l - ψ - s * l) (t * l - (l - φ)) / 4, by have := lt_min (sub_pos.2 h.1) (sub_pos.2 h.2); linarith, by linarith [min_le_left (l - ψ - s * l) (t * l - (l - φ))], by linarith [min_le_right (l - ψ - s * l) (t * l - (l - φ))]⟩
    · exact ⟨min (φ - s * l) (t * l - ψ) / 4, by have := lt_min (sub_pos.2 h.1) (sub_pos.2 h.2); linarith, by linarith [min_le_left (φ - s * l) (t * l - ψ)], by linarith [min_le_right (φ - s * l) (t * l - ψ)]⟩
  refine upper_sub fun η hη => ?_
  filter_upwards [K.sits ε hε, near_of hP h1 hε, near_of hP h2 hε, near_of hP h3 hε, near_of hP h4 hε, hP.eventually_ge_atTop (1 / ε), hP.eventually_gt_atTop 0] with j k1 k2 k3 k4 k5 k6 k7
  rw [div_le_iff₀ hε] at k6
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨a, ⟨a1, a2, a3⟩, hz⟩ := mem_iUnion₂.1 hz
  obtain ⟨o, o1, o2, -⟩ := k1 a a1
  rw [abs_le] at o1 k2 k3 k4 k5
  have g : (lo' j : ℝ) ≤ o ∧ (o : ℝ) + 1 ≤ hi' j := by
    cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true, place] at e1 e2 o1 <;>
      have e1 := mul_le_mul_of_nonneg_right e1 k7.le <;> have e2 := mul_le_mul_of_nonneg_right e2 k7.le <;>
      constructor <;> linarith [o1.1, o1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2]
  exact ⟨_, mem_image_of_mem _ (P1480.slice_mono (by exact_mod_cast g.1) (by exact_mod_cast g.2) (o2 hz)), by rwa [dist_self]⟩

/-- Bases with near numbers have near places. -/
theorem near_bases {b : S12.Address} {left : Bool} {ρ : ℝ} (H : RingRun x.primary ω b left ρ R) {η : ℝ} (hη : 0 < η) : ∃ τ : ℝ, 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ τ → ∀ᶠ j in atTop, ∀ o o' : ℕ, |(o : ℝ) - o'| ≤ 2 * (ε * x.primary.scale j) →
    1 ≤ ε * x.primary.scale j → ∀ z ∈ (R j).slice o (o + 1), ∀ z' ∈ (R j).slice o' (o' + 1), dist (gaugePlacement .marks x ω j z) (gaugePlacement .marks x ω j z') < η := by
  obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (gaugeMap .marks (x.sphere ω).1).continuous) η hη
  obtain ⟨t, ht, hm⟩ := H.mesh δ hδ
  refine ⟨t / 3, by positivity, fun ε _ he => ?_⟩
  filter_upwards [hm, H.scale.eventually_gt_atTop 0] with j j1 j2 o o' j3 j4 z hz z' hz'
  have j5 : 3 * (ε * x.primary.scale j) ≤ t * x.primary.scale j := by nlinarith [mul_le_mul_of_nonneg_right he j2.le]
  refine hg (j1 (min o o') (max o o' + 1) ?_ _ (mem_image_of_mem _ (P1480.slice_mono (min_le_left _ _) (by omega) hz)) _ (mem_image_of_mem _ (P1480.slice_mono (min_le_right _ _) (by omega) hz')))
  push_cast
  rcases le_total (o : ℝ) o' with k | k
  · rw [min_eq_left k, max_eq_right k]; rw [abs_of_nonpos (by linarith)] at j3; linarith
  · rw [min_eq_right k, max_eq_left k]; rw [abs_of_nonneg (by linarith)] at j3; linarith

theorem room (hs : 0 < s * l) (ht : t * l < l) (h : if d then φ < s * l ∧ t * l < ψ else l - ψ < s * l ∧ t * l < l - φ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ≤ ε₀, 4 * ε ≤ s * l ∧ t * l + 4 * ε ≤ l ∧ (if d then φ + 4 * ε ≤ s * l else l - ψ + 4 * ε ≤ s * l) ∧ if d then t * l + 4 * ε ≤ ψ else t * l + 4 * ε ≤ l - φ := by
  have key : ∀ p q : ℝ, 0 < p → 0 < q → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ≤ ε₀, 4 * ε ≤ s * l ∧ 4 * ε ≤ l - t * l ∧ 4 * ε ≤ p ∧ 4 * ε ≤ q := fun p q hp hq =>
    ⟨min (min (s * l) (l - t * l)) (min p q) / 4, by have := lt_min (lt_min hs (sub_pos.2 ht)) (lt_min hp hq); linarith, fun ε he => by
      have m1 := min_le_left (min (s * l) (l - t * l)) (min p q)
      have m2 := min_le_right (min (s * l) (l - t * l)) (min p q)
      exact ⟨by linarith [min_le_left (s * l) (l - t * l)], by linarith [min_le_right (s * l) (l - t * l)], by linarith [min_le_left p q], by linarith [min_le_right p q]⟩⟩
  cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢
  · obtain ⟨ε₀, g0, g⟩ := key _ _ (sub_pos.2 h.1) (sub_pos.2 h.2)
    exact ⟨ε₀, g0, fun ε he => by obtain ⟨g1, g2, g3, g4⟩ := g ε he; exact ⟨g1, by linarith, by linarith, by linarith⟩⟩
  · obtain ⟨ε₀, g0, g⟩ := key _ _ (sub_pos.2 h.1) (sub_pos.2 h.2)
    exact ⟨ε₀, g0, fun ε he => by obtain ⟨g1, g2, g3, g4⟩ := g ε he; exact ⟨g1, by linarith, by linarith, by linarith⟩⟩

/-- A part inside of the slice lies near the slots of a window which reaches farther. -/
theorem part_sub {b : S12.Address} {left : Bool} {ρ : ℝ} (H : RingRun x.primary ω b left ρ R) (K : Seated x ω R F lo hi d) (h1 : Tendsto (fun j => (lo j : ℝ) / x.primary.scale j) atTop (𝓝 A)) (h2 : Tendsto (fun j => (hi j : ℝ) / x.primary.scale j) atTop (𝓝 (A + l)))
    (h3 : Tendsto (fun j => (lo' j : ℝ) / x.primary.scale j) atTop (𝓝 (A + s * l))) (h4 : Tendsto (fun j => (hi' j : ℝ) / x.primary.scale j) atTop (𝓝 (A + t * l)))
    (hs : 0 < s * l) (ht : t * l < l) (h : if d then φ < s * l ∧ t * l < ψ else l - ψ < s * l ∧ t * l < l - φ) :
    (spatialUpperLimit fun j => gaugePlacement .marks x ω j '' (R j).slice (lo' j) (hi' j)) ⊆ spatialUpperLimit (window x ω F φ ψ) := by
  have hP := H.scale
  obtain ⟨ε₀, hε₀, e0⟩ := room hs ht h
  refine upper_sub fun η hη => ?_
  obtain ⟨τ, hτ, hm⟩ := near_bases H hη
  obtain ⟨ε, hε, he, he'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ τ ∧ ε ≤ ε₀ := ⟨min τ ε₀, lt_min hτ hε₀, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨u1, u2, u3, u4⟩ := e0 ε he'
  filter_upwards [hm ε hε he, K.sits ε hε, K.full ε hε, near_of hP h1 hε, near_of hP h2 hε, near_of hP h3 hε, near_of hP h4 hε, hP.eventually_ge_atTop (1 / ε), hP.eventually_gt_atTop 0] with j k0 k1 k1' k2 k3 k4 k5 k6 k7
  rw [div_le_iff₀ hε] at k6
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨o, o1, o2, hz⟩ := P1480.slice_point hz
  have o1 : (lo' j : ℝ) ≤ o := by exact_mod_cast o1
  have o2 : (o : ℝ) + 1 ≤ hi' j := by exact_mod_cast o2
  rw [abs_le] at k2 k3 k4 k5
  have v1 := mul_le_mul_of_nonneg_right u1 k7.le
  have v2 := mul_le_mul_of_nonneg_right u2 k7.le
  have w1 : lo j < o := by
    have : (lo j : ℝ) < o := by linarith [k2.1, k2.2, k4.1, k4.2]
    exact_mod_cast this
  have w2 : o < hi j := by
    have : (o : ℝ) < hi j := by linarith [k3.1, k3.2, k5.1, k5.2]
    exact_mod_cast this
  obtain ⟨n, n1, n2⟩ : ∃ n : ℕ, n + lo j < hi j ∧ (n : ℝ) = place d (lo j) (hi j) o := by
    cases d
    · exact ⟨hi j - o, by omega, by simp [place, Nat.cast_sub w2.le]⟩
    · exact ⟨o - lo j, by omega, by simp [place, Nat.cast_sub w1.le]⟩
  obtain ⟨a, a1, a2⟩ := k1' n n1
  obtain ⟨o', b1, b2, z', hz'⟩ := k1 a a1
  rw [n2] at a2
  have g : φ * x.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ ψ * x.primary.scale j := by
    rw [abs_le] at a2
    cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true, place] at u3 u4 a2 <;>
      have u3 := mul_le_mul_of_nonneg_right u3 k7.le <;> have u4 := mul_le_mul_of_nonneg_right u4 k7.le <;>
      constructor <;> linarith [a2.1, a2.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2]
  refine ⟨_, mem_image_of_mem _ (mem_iUnion₂.2 ⟨a, ⟨a1, g⟩, hz'⟩), k0 o o' ?_ (by linarith) z hz z' (b2 hz')⟩
  rw [place_dist d (lo j) (hi j), abs_le]
  rw [abs_le] at a2 b1
  constructor <;> linarith [a2.1, a2.2, b1.1, b1.2]

/-- **The interface of a slice of a ring.** -/
theorem port_of {b : S12.Address} {left : Bool} {ρ : ℝ} (H : RingRun x.primary ω b left ρ R) (K : Seated x ω R F lo hi d) (h1 : Tendsto (fun j => (lo j : ℝ) / x.primary.scale j) atTop (𝓝 A)) (h2 : Tendsto (fun j => (hi j : ℝ) / x.primary.scale j) atTop (𝓝 (A + l)))
    (hl : 0 < l) (hw : ∀ᶠ j in atTop, Whole (F j)) (hF : Tendsto (fun j => ((F j).length : ℝ) / x.primary.scale j) atTop (𝓝 l)) {parts : ℚ × ℚ → Set ST1.Sphere}
    (hp : ∀ q : ℚ × ℚ, 0 < q.1 → q.1 < q.2 → q.2 < 1 → ∃ lo' hi' : ℕ → ℕ, Tendsto (fun j => (lo' j : ℝ) / x.primary.scale j) atTop (𝓝 (A + q.1 * l)) ∧ Tendsto (fun j => (hi' j : ℝ) / x.primary.scale j) atTop (𝓝 (A + q.2 * l)) ∧
      parts q = spatialUpperLimit fun j => gaugePlacement .marks x ω j '' (R j).slice (lo' j) (hi' j)) : Port x ω F l d parts := by
  refine ⟨fun α β h0 h => covers_of H.scale hw hF h0 h, fun α β h0 h3 h4 => ?_⟩
  have a1 : 0 < α / l := by positivity
  have a2 : α / l ≤ β / l := by gcongr
  have a3 : β / l < 1 := (div_lt_one hl).2 h4
  have r1 : α / l * l = α := div_mul_cancel₀ _ hl.ne'
  have r2 : β / l * l = β := div_mul_cancel₀ _ hl.ne'
  rw [trace_window]
  refine Subset.antisymm (subset_iInter₂ fun q hq => ?_) (subset_iInter fun n => ?_)
  · obtain ⟨q1, q2, q3⟩ := hq
    have q12 : (q.1 : ℝ) < q.2 := by cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at q3 <;> linarith [q3.1, q3.2]
    obtain ⟨lo', hi', p1, p2, p3⟩ := hp q q1 (by exact_mod_cast q12) q2
    have hg : 0 < if d then min (α - q.1 * l) (q.2 * l - β) else min (l - β - q.1 * l) (q.2 * l - (l - α)) := by
      cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at q3 ⊢ <;> refine lt_min ?_ ?_ <;> nlinarith [q3.1, q3.2]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hg
    refine (iInter_subset _ n).trans ?_
    rw [p3]
    refine sub_part H.scale K h1 h2 p1 p2 ?_
    cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true, lt_min_iff] at hn ⊢ <;> constructor <;> linarith [hn.1, hn.2]
  · have hn : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    set δ : ℝ := 1 / (n + 1)
    have hδ : 0 < δ / l := by positivity
    have r3 : δ / l * l = δ := div_mul_cancel₀ _ hl.ne'
    have key : ∀ u v : ℝ, 0 < u → u ≤ v → v < 1 → ∃ q : ℚ × ℚ, 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < 1 ∧ u - δ / l < q.1 ∧ (q.1 : ℝ) < u ∧ v < q.2 ∧ (q.2 : ℝ) < v + δ / l := fun u v hu huv hv => by
      obtain ⟨s, s1, s2⟩ := exists_rat_btwn (show max 0 (u - δ / l) < u from max_lt hu (by linarith))
      obtain ⟨t, t1, t2⟩ := exists_rat_btwn (show v < min 1 (v + δ / l) from lt_min hv (by linarith))
      rw [max_lt_iff] at s1
      rw [lt_min_iff] at t2
      exact ⟨(s, t), by exact_mod_cast s1.1, by exact_mod_cast (s2.trans_le huv).trans t1, by exact_mod_cast t2.1, s1.2, s2, t1, t2.2⟩
    cases d
    · obtain ⟨q, q1, q2, q3, q4, q5, q6, q7⟩ := key (1 - β / l) (1 - α / l) (by linarith) (by linarith) (by linarith)
      obtain ⟨lo', hi', p1, p2, p3⟩ := hp q q1 q2 q3
      refine (iInter₂_subset q ⟨q1, q3, by simpa using ⟨q5, q6⟩⟩).trans ?_
      have q1 : (0 : ℝ) < q.1 := by exact_mod_cast q1
      have q3 : (q.2 : ℝ) < 1 := by exact_mod_cast q3
      rw [p3]
      exact part_sub H K h1 h2 p1 p2 (by positivity) (by nlinarith) (by simp only [Bool.false_eq_true, ite_false]; constructor <;> nlinarith)
    · obtain ⟨q, q1, q2, q3, q4, q5, q6, q7⟩ := key (α / l) (β / l) a1 a2 a3
      obtain ⟨lo', hi', p1, p2, p3⟩ := hp q q1 q2 q3
      refine (iInter₂_subset q ⟨q1, q3, by simpa using ⟨q5, q6⟩⟩).trans ?_
      have q1 : (0 : ℝ) < q.1 := by exact_mod_cast q1
      have q3 : (q.2 : ℝ) < 1 := by exact_mod_cast q3
      rw [p3]
      exact part_sub H K h1 h2 p1 p2 (by positivity) (by nlinarith) (by simp only [ite_true]; constructor <;> nlinarith)

end one

/-- **Two interfaces with one direction, corresponding lengths and corresponding parts convert.** -/
theorem converts_of {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {ω : Ω} {ω' : Ω'} {t l l' : ℝ} {z a : ℂ} {F F' : ℕ → List (ℕ × ℕ)} {d : Bool} {parts parts' : ℚ × ℚ → Set ST1.Sphere}
    (ht : 0 < t) (hl : 0 < l) (h : Port x ω F l d parts) (h' : Port y ω' F' l' d parts') (hl' : l' = l / t) (hp : ∀ q, parts' q = affineSphere z a ⁻¹' parts q) : Converts x y t z a ω ω' F F' := by
  intro α β h0 h1
  have e1 := h.covers α β h0 h1
  have e2 := h'.covers (α / t) (β / t) (by positivity) (by gcongr)
  refine ⟨by rw [e1, e2, hl', div_le_div_iff_of_pos_right ht], fun hc α' β' k1 k2 k3 => ?_⟩
  rw [h.places α' β' (h0.trans_lt k1) k2 (k3.trans_le (e1.1 hc)), h'.places (α' / t) (β' / t) (div_pos (h0.trans_lt k1) ht) (by gcongr) (by rw [hl']; have := k3.trans_le (e1.1 hc); gcongr), hl', div_div_div_cancel_right₀ ht.ne', div_div_div_cancel_right₀ ht.ne']
  simp only [preimage_iInter, hp]

end CriticalFK.P2201
#print axioms CriticalFK.P2201.port_of
#print axioms CriticalFK.P2201.converts_of
