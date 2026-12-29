import CriticalFK.P1698Path
import CriticalFK.P660Mesh
import CriticalFK.P912Code

/-! P1698: a finite disk which is near to a limit fan `z` is near to every fan `z'` with nearly the same readings (one caller). -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1698
open S48 I01 P660

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Along `l` all readings of the fan converge to those of `z₀`. `s`: moduli. -/
structure Reads (Φ : FanSpace T Z) (s : Z → List ℕ → ℕ → ℝ) (z₀ : Z) (l : Filter Z) : Prop where
  size : ∀ a, Tendsto (fun z => Φ.size z a) l (𝓝 (Φ.size z₀ a))
  area : ∀ a, Tendsto (fun z => (T.disk (Φ.node z a)).totalArea) l (𝓝 (T.disk (Φ.node z₀ a)).totalArea)
  life : ∀ a, Tendsto (fun z => (Φ.path z a).1.toReal) l (𝓝 (Φ.path z₀ a).1.toReal)
  source : ∀ a, Tendsto (fun z => Φ.marks z a 0) l (𝓝 (Φ.marks z₀ a 0))
  entry : ∀ a j, Tendsto (fun z => entryAt Φ z a j) l (𝓝 (entryAt Φ z₀ a j))
  place : ∀ a j, Tendsto (fun z => placeAt Φ z a j) l (𝓝 (placeAt Φ z₀ a j))
  modulus : ∀ a n, Tendsto (fun z => s z a n) l (𝓝 (s z₀ a n))
  fresh : ∀ a, ∀ᶠ z in l, (Φ.Fresh z a ↔ Φ.Fresh z₀ a)
  positive : ∀ a, ∀ᶠ z in l, Φ.positive z a = Φ.positive z₀ a
  rightward : ∀ a, ∀ᶠ z in l, Φ.rightward z a = Φ.rightward z₀ a
  window : ∀ a j, ∀ᶠ z in l, (((Φ.rim z a).birth = [] → entryAt Φ z a j ∈ Ioo (startRim Φ.start).lo (startRim Φ.start).hi) ↔
    ((Φ.rim z₀ a).birth = [] → entryAt Φ z₀ a j ∈ Ioo (startRim Φ.start).lo (startRim Φ.start).hi))
  inside : ∀ a j, ∀ᶠ z in l, (entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi ↔ entryAt Φ z₀ a j ∈ Ioo (Φ.rim z₀ a).lo (Φ.rim z₀ a).hi)
  path : ∀ a, Tendsto (fun z => pathOf (Φ.path z a)) l (𝓝 (pathOf (Φ.path z₀ a)))
  cell : ∀ a, ∀ ε > 0, ∀ᶠ z in l, (∀ w ∈ closedBall (0 : ℂ) 1, ∃ w' ∈ closedBall (0 : ℂ) 1,
      dist (OnePoint.some (Φ.view z a w) : ST3.Sphere) (OnePoint.some (Φ.view z₀ a w')) < ε) ∧
    ∀ w ∈ closedBall (0 : ℂ) 1, ∃ w' ∈ closedBall (0 : ℂ) 1, dist (OnePoint.some (Φ.view z₀ a w) : ST3.Sphere) (OnePoint.some (Φ.view z a w')) < ε
  label : ∀ ε > 0, ∀ᶠ z in l, ∀ t, dist (OnePoint.some ((Φ.rooted z []).label t) : ST3.Sphere) (OnePoint.some ((Φ.rooted z₀ []).label t)) < ε
  finite : ∀ᶠ z in l, ∀ a, (Φ.path z a).1 < ⊤
  regular : ∀ a, S07.CornerRegular (Φ.path z₀ a)
  sizePos : ∀ a, 0 < Φ.size z₀ a
  modPos : ∀ a n, 0 < s z₀ a n

section
variable {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ} {z₀ : Z} {l : Filter Z}

omit [MeasurableSpace Z] in
theorem pair_near {f : Z → ℝ} {c : ℝ} (h : Tendsto f l (𝓝 c)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ q in l ×ˢ l, |f q.1 - f q.2| < ε := by
  have h1 := (h.comp tendsto_fst).sub (h.comp (tendsto_snd (f := l) (g := l)))
  rw [sub_self] at h1
  filter_upwards [Metric.tendsto_nhds.1 h1 ε hε] with q hq
  rwa [Real.dist_eq, sub_zero] at hq

omit [MeasurableSpace Z] in
theorem pair_iff {P : Z → Prop} {c : Prop} (h : ∀ᶠ z in l, (P z ↔ c)) : ∀ᶠ q in l ×ˢ l, (P q.1 ↔ P q.2) := by
  filter_upwards [h.prod_mk h] with q hq using hq.1.trans hq.2.symm

theorem shift_near {x a b δ ε : ℝ} (h : |x - a| < δ) (hab : |a - b| < ε / 2) (hδ : δ ≤ ε / 2) : |x - b| < ε := by
  calc |x - b| ≤ |x - a| + |a - b| := abs_sub_le _ _ _
    _ < ε := by linarith

/-- The path clause along `l`. -/
theorem path_pair (h : Reads Φ s z₀ l) (a : List ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ q in l ×ˢ l, ∀ (k : ℕ) b w,
    1 / δ ≤ (k : ℝ) → PathNearLate δ k b w (Φ.path q.1 a) → PathNearLate ε k b w (Φ.path q.2 a) := by
  obtain ⟨δ, hδ, η, H, hη, h1⟩ := path_stable (h.regular a) hε
  refine ⟨δ, hδ, ?_⟩
  have h2 : ∀ᶠ z in l, Close η H (Φ.path z₀ a) (Φ.path z a) ∧ |(Φ.path z a).1.toReal - (Φ.path z₀ a).1.toReal| < η ∧ (Φ.path z a).1 < ⊤ := by
    filter_upwards [close_of_tendsto (h.path a) hη H, Metric.tendsto_nhds.1 (h.life a) η hη, h.finite] with z a1 a2 a3 using ⟨a1, a2, a3 a⟩
  filter_upwards [h2.prod_mk h2] with q ⟨⟨a1, a2, _⟩, b1, b2, b3⟩ using h1 _ _ a1 b1 a2 b2 b3

/-- **One caller.** -/
theorem caller_stable (h : Reads Φ s z₀ l) (a : List ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ q in l ×ˢ l, ∀ δ' > 0, δ' ≤ δ →
    ∀ (P unit : ℝ) (k : ℕ) (x : FiniteSample k) (place : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere) (c : FanCaller (ST1.representative x.1.1))
      (p p' : Prop), 1 / δ' ≤ P → (p' → p) →
      CallerNear Φ δ' P unit 1 x place OnePoint.some c q.1 a p → CallerNear Φ ε P unit 1 x place OnePoint.some c q.2 a p' := by
  obtain ⟨δp, hδp, hpath⟩ := path_pair h a hε
  have hs := h.sizePos a
  set s₀ := Φ.size z₀ a with hs₀
  have hf : {j : ℕ | (j : ℝ) < 1 / ε}.Finite := (finite_Iio (P912.top ε)).subset fun j hj => P912.lt_top_iff.2 hj
  have hε2 : 0 < ε / 2 := by positivity
  have hsq : Tendsto (fun z => Φ.size z a ^ 2 * (T.disk (Φ.node z a)).totalArea) l (𝓝 (s₀ ^ 2 * (T.disk (Φ.node z₀ a)).totalArea)) :=
    ((h.size a).pow 2).mul (h.area a)
  have hcell : ∀ᶠ q in l ×ˢ l, ∀ w ∈ closedBall (0 : ℂ) 1, ∃ w' ∈ closedBall (0 : ℂ) 1,
      dist (OnePoint.some (Φ.view q.1 a w) : ST3.Sphere) (OnePoint.some (Φ.view q.2 a w')) < ε / 2 := by
    have h1 := h.cell a (ε / 4) (by positivity)
    filter_upwards [h1.prod_mk h1] with q ⟨b1, b2⟩ w hw
    obtain ⟨w₁, c1, c2⟩ := b1.1 w hw
    obtain ⟨w₂, c3, c4⟩ := b2.2 w₁ c1
    exact ⟨w₂, c3, by linarith [dist_triangle (OnePoint.some (Φ.view q.1 a w) : ST3.Sphere) (OnePoint.some (Φ.view z₀ a w₁)) (OnePoint.some (Φ.view q.2 a w₂))]⟩
  have hbig : ∀ᶠ q in l ×ˢ l, s₀ * (3 / 4) < Φ.size q.1 a :=
    ((h.size a).comp tendsto_fst).eventually (lt_mem_nhds (by linarith))
  refine ⟨min (ε / 2) (min (s₀ / 4) (min δp (δp * s₀ / 2))), by positivity, ?_⟩
  filter_upwards [hpath, hcell, hbig, pair_near (h.size a) hε2, pair_near hsq hε2, pair_iff (h.fresh a), (h.positive a).prod_mk (h.positive a),
    (h.rightward a).prod_mk (h.rightward a), pair_near (h.source a) hε2, (eventually_all_finite hf).2 fun j _ => pair_near (h.entry a j) hε2,
    (eventually_all_finite hf).2 fun j _ => pair_near (h.place a j) hε2, (eventually_all_finite hf).2 fun j _ => pair_iff (h.window a j),
    (eventually_all_finite hf).2 fun j _ => pair_iff (h.inside a j)]
    with q u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 δ' hδ' hle P unit k x place c p p' hP hpp ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩
  simp only [le_min_iff] at hle
  obtain ⟨g1, g2, g3, g4⟩ := hle
  have hj : ∀ j : ℕ, (j : ℝ) < 1 / ε → (j : ℝ) < 1 / δ' := fun j hj => hj.trans_le (one_div_le_one_div_of_le hδ' (by linarith))
  simp only [one_mul] at n1 n2 ⊢
  refine ⟨?_, ?_, fun y hy => ?_, ?_, n5.trans (u7.1.trans u7.2.symm), fun ha => (n6 ha).trans (u8.1.trans u8.2.symm), shift_near n7 u9 g1,
    fun j hj1 => shift_near (n8 j (hj j hj1)) (u10 j hj1) g1, fun j hj1 hw => ?_, fun hp => ?_⟩
  · rw [one_mul]; exact shift_near n1 u4 g1
  · rw [one_mul]; exact shift_near n2 u5 g1
  · obtain ⟨w, hw, c1⟩ := n3 y hy
    obtain ⟨w', hw', c2⟩ := u2 w hw
    exact ⟨w', hw', by linarith [dist_triangle (place y) (OnePoint.some (Φ.view q.1 a w)) (OnePoint.some (Φ.view q.2 a w'))]⟩
  · rw [n4]; exact decide_eq_decide.2 u6
  · obtain ⟨t, t1, t2⟩ := n9 j (hj j hj1) ((u12 j hj1).2 hw)
    refine ⟨t, t1, ?_⟩
    by_cases hi : entryAt Φ q.1 a j ∈ Ioo (Φ.rim q.1 a).lo (Φ.rim q.1 a).hi
    · rw [ite_eq_left hi] at t2
      rw [ite_eq_left ((u13 j hj1).1 hi)]
      exact ⟨t2.1, shift_near t2.2 (u11 j hj1) g1⟩
    · rw [ite_eq_right hi] at t2
      rw [ite_eq_right fun h => hi ((u13 j hj1).2 h)]
      exact t2
  · have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
    have hk : 1 / δp ≤ (c.disk.filling.1 : ℝ) := by
      have h1 : s₀ / 2 < (c.disk.filling.1 : ℝ) / P := by linarith [(abs_lt.1 n1).1]
      rw [lt_div_iff₀ hP0] at h1
      have h2 : 1 ≤ P * δ' := (div_le_iff₀ hδ').1 hP
      have h3 : P * δ' ≤ P * (δp * s₀ / 2) := mul_le_mul_of_nonneg_left g4 hP0.le
      rw [div_le_iff₀ hδp]
      have h4 : s₀ / 2 * P * δp ≤ c.disk.filling.1 * δp := mul_le_mul_of_nonneg_right h1.le hδp.le
      nlinarith
    exact u1 _ _ _ hk (pathNear_mono g3 (n10 (hpp hp)))
end

end CriticalFK.P1698
