import CriticalFK.P502Interpolation

/-! P900: finitely many real coordinates on the flag sphere which separate the points
of the primal edges and in which every primal walk has finite length. No hypotheses. -/
noncomputable section
open Set Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P900
open ST1 I01 P368
variable {n : ℕ+} (σ : Rotation n)

abbrev Index (n : ℕ+) := Edge n ⊕ Dart n ⊕ Dart n

/-- The distance from the vertex along an edge; a bump on each half edge; a tent at
each vertex. -/
def coord (x : Flag n × Triangle) : Index n → ℝ
  | .inl e => if x.1.1.1 = e then x.2.1.1 else 0
  | .inr (.inl d) => if x.1.1 = d then x.2.1.1 * (1 - x.2.1.1 - x.2.1.2) else 0
  | .inr (.inr d) => if V σ x.1.1 = V σ d then 1 - x.2.1.1 - x.2.1.2 else 0

theorem coord_glue {x y : Flag n × Triangle} (h : FlagGluing σ x y) :
    coord σ x = coord σ y := by
  obtain ⟨t, p⟩ := x
  obtain ⟨i, hi, rfl⟩ := h
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  funext j
  rcases hi' with rfl | rfl | rfl
  · have h0 : 1 - p.1.1 - p.1.2 = 0 := by simpa [barycentric] using hi
    rcases j with e | d | d <;> simp [coord, h0, across]
  · have h0 : p.1.1 = 0 := by simpa [barycentric] using hi
    rcases j with e | d | d
    · simp [coord, h0]
    · simp [coord, h0]
    · simp only [coord, V_across_one]
  · rcases j with e | d | d <;> simp [coord, across]

def chart : FlagSphere σ → Index n → ℝ :=
  Quotient.lift (coord σ) (by
    intro x y h
    change Relation.EqvGen (FlagGluing σ) x y at h
    induction h with
    | rel x y h => exact coord_glue σ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2)

theorem chart_mk (t : Flag n) (p : Triangle) :
    chart σ (flagInclusion σ t p) = coord σ (t, p) := rfl

theorem chart_continuous : Continuous (chart σ) := by
  refine Continuous.quotient_lift ?_ _
  refine continuous_prod_of_discrete_left.2 fun t => continuous_pi fun j => ?_
  rcases j with e | d | d <;> simp only [coord] <;> split_ifs <;> fun_prop

/-- Points of the primal edges are separated. -/
theorem chart_injective {t t' : Flag n} {p p' : Triangle}
    (hp : p.1.2 = 0) (hp' : p'.1.2 = 0)
    (h : chart σ (flagInclusion σ t p) = chart σ (flagInclusion σ t' p')) :
    flagInclusion σ t p = flagInclusion σ t' p' := by
  rw [chart_mk, chart_mk] at h
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨a', b'⟩, hab'⟩ := p'
  dsimp only at hp hp'
  subst hp hp'
  have hE := fun e => congrFun h (.inl e)
  have hD := fun d => congrFun h (.inr (.inl d))
  have hV := fun d => congrFun h (.inr (.inr d))
  simp only [coord, sub_zero] at hE hD hV
  have hc : a = 0 → a' = 0 → flagInclusion σ t ⟨(a, 0), hab⟩ =
      flagInclusion σ t' ⟨(a', 0), hab'⟩ := by
    rintro rfl rfl
    have hz : (⟨(0, 0), hab⟩ : Triangle) = triangleCorner 0 := by simp [triangleCorner]
    rw [hz, V_eq, V_eq]
    by_contra hne
    have := hV t.1
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at this
    norm_num at this
  by_cases ha : a = 0
  · refine hc ha ?_
    have := hE t'.1.1
    rw [ite_eq_left rfl, ha] at this
    simpa using this.symm
  have he : t'.1.1 = t.1.1 := by
    by_contra hne
    have := hE t.1.1
    rw [ite_eq_left rfl, ite_eq_right hne] at this
    exact ha this
  have haa : a = a' := by simpa [he] using hE t.1.1
  subst haa
  by_cases h1 : a = 1
  · subst h1
    have hz : (⟨(1, 0), hab⟩ : Triangle) = triangleCorner 1 := by simp [triangleCorner]
    rw [hz, corner_one, corner_one, he]
  have hd : t'.1 = t.1 := by
    by_contra hne
    have := hD t.1
    rw [ite_eq_left rfl, ite_eq_right hne] at this
    exact (mul_ne_zero ha (sub_ne_zero.2 (Ne.symm h1))) this
  obtain ⟨d, s⟩ := t
  obtain ⟨d', s'⟩ := t'
  dsimp only at hd
  subst hd
  have hs := side σ 2 (d', s) ⟨(a, 0), hab⟩ (by simp [barycentric])
  by_cases hss : s' = s
  · rw [hss]
  · have : s' = !s := by cases s <;> cases s' <;> simp_all
    rw [this, ← hs]
    simp [across]

theorem clamp_lip (r s : ℝ) : |max 0 (min 1 r) - max 0 (min 1 s)| ≤ |r - s| := by
  have h1 := abs_max_sub_max_le_max 0 (min 1 r) 0 (min 1 s)
  have h2 := abs_min_sub_min_le_max 1 r 1 s
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min 1 r - min 1 s))] at h1
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (r - s))] at h2
  exact h1.trans h2

theorem half_lip (t : Flag n) (r s : ℝ) :
    dist (chart σ (flagInclusion σ t (edgeTriangle r)))
      (chart σ (flagInclusion σ t (edgeTriangle s))) ≤ |r - s| := by
  refine le_trans ?_ (clamp_lip r s)
  have ha0 : 0 ≤ max 0 (min 1 r) := le_max_left _ _
  have ha1 : max 0 (min 1 r) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hb0 : 0 ≤ max 0 (min 1 s) := le_max_left _ _
  have hb1 : max 0 (min 1 s) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rw [chart_mk, chart_mk]
  refine (dist_pi_le_iff (abs_nonneg _)).2 fun j => ?_
  rw [Real.dist_eq]
  rcases j with e | d | d <;> simp only [coord, edgeTriangle, sub_zero] <;> split_ifs
  · exact le_rfl
  · simp
  · generalize max 0 (min 1 r) = a at *
    generalize max 0 (min 1 s) = b at *
    have : a * (1 - a) - b * (1 - b) = (a - b) * (1 - a - b) := by ring
    rw [this, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  · simp
  · rw [abs_sub_comm (max 0 (min 1 r))]
    exact (congrArg abs (by ring)).le
  · simp

variable {k : ℕ} (c : ST1.F (ST4.size k))

theorem edge_lip (d : DartCode) :
    LipschitzWith 2 fun t => chart _ (P502.liftEdge c d t) := by
  let F := fun t => chart _ (P502.liftEdge c d t)
  have hhalf : ∀ t, 1/2 ≤ t → P502.liftEdge c d t =
      flagInclusion (ST1.representative c).1.val
        (across (ST1.representative c).1.val 0 (dartOf k d, false)) (edgeTriangle (2-2*t)) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · unfold P502.liftEdge
      norm_num
      exact (side _ 0 _ _ (by simp [barycentric, triangleCorner])).symm
    · simp only [P502.liftEdge, ite_eq_right (not_le.2 ht)]
  have hlo : ∀ s t, s ≤ 1/2 → t ≤ 1/2 → dist (F s) (F t) ≤ 2 * |s - t| := by
    intro s t hs ht
    simp only [F, P502.liftEdge, ite_eq_left hs, ite_eq_left ht]
    refine (half_lip _ _ _ _).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_two]
  have hhi : ∀ s t, 1/2 ≤ s → 1/2 ≤ t → dist (F s) (F t) ≤ 2 * |s - t| := by
    intro s t hs ht
    simp only [F, hhalf s hs, hhalf t ht]
    refine (half_lip _ _ _ _).trans_eq ?_
    rw [show 2 - 2*s - (2 - 2*t) = 2 * (t - s) by ring, abs_mul, abs_two, abs_sub_comm]
  have hmix : ∀ s t, s ≤ 1/2 → 1/2 ≤ t → dist (F s) (F t) ≤ 2 * |s - t| := by
    intro s t hs ht
    refine (dist_triangle _ (F (1/2)) _).trans
      ((add_le_add (hlo s _ hs le_rfl) (hhi _ t le_rfl ht)).trans_eq ?_)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  change dist (F s) (F t) ≤ 2 * |s - t|
  rcases le_total s (1/2) with hs | hs <;> rcases le_total t (1/2) with ht | ht
  · exact hlo s t hs ht
  · exact hmix s t hs ht
  · rw [dist_comm, abs_sub_comm]
    exact hmix t s ht hs
  · exact hhi s t hs ht

theorem finite_pieces {E : Type*} [PseudoEMetricSpace E] (F : ℝ → E) (a : ℕ → ℝ)
    (ha : Monotone a) (N : ℕ)
    (h : ∀ i < N, eVariationOn F (Icc (a i) (a (i+1))) < ∞) :
    eVariationOn F (Icc (a 0) (a N)) < ∞ := by
  induction N with
  | zero => simp [eVariationOn.subsingleton]
  | succ N ih =>
    have := eVariationOn.Icc_add_Icc F (s := univ) (ha (Nat.zero_le N)) (ha N.le_succ)
      (mem_univ _)
    simp only [univ_inter] at this
    rw [← this]
    exact ENNReal.add_lt_top.2 ⟨ih fun i hi => h i (by omega), h N (by omega)⟩

/-- On the interval of its i-th edge the walk is that edge, both ends included. -/
theorem walk_on_edge (x : FiniteSample k) (w : WalkCode) (hw : w.Valid x) {i : ℕ}
    (hi : i < w.steps.length) {t : ℝ} (h1 : (i : ℝ) / w.steps.length ≤ t)
    (h2 : t ≤ ((i + 1 : ℕ) : ℝ) / w.steps.length) :
    P502.liftWalk x.1.1 w t =
      P502.liftEdge x.1.1 (w.at i) (t * w.steps.length - i) := by
  have hn : 0 < w.steps.length := by omega
  have hnr : (0 : ℝ) < w.steps.length := by exact_mod_cast hn
  have he : w.steps ≠ [] := List.length_pos_iff.1 hn
  have hjoin : P502.liftEdge x.1.1 (w.at i) 1 = P502.liftVertex x.1.1 (w.at (i+1)) := by
    rw [P502.liftEdge_one]
    exact congrArg (ST1.vertexPoint (ST1.representative x.1.1).1.val) (hw.2.2.2 i hi)
  rw [div_le_iff₀ hnr] at h1
  rw [le_div_iff₀ hnr] at h2
  push_cast at h2
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hiN : (i : ℝ) + 1 ≤ w.steps.length := by exact_mod_cast hi
  simp only [P502.liftWalk, List.isEmpty_iff, he, ite_false]
  by_cases h0 : t ≤ 0
  · have ht : t = 0 := le_antisymm h0 (by by_contra hh; push Not at hh; nlinarith)
    subst ht
    have : i = 0 := by
      have : (i : ℝ) = 0 := by linarith
      exact_mod_cast this
    subst this
    simp
  rw [ite_eq_right h0]
  rcases h2.eq_or_lt with h2 | h2
  · rw [show t * w.steps.length - i = 1 by linarith, hjoin]
    by_cases h3 : 1 ≤ t
    · rw [ite_eq_left h3]
      have : w.steps.length = i + 1 := by
        have : (w.steps.length : ℝ) ≤ i + 1 := by nlinarith
        have : w.steps.length ≤ i + 1 := by exact_mod_cast this
        omega
      rw [this]
    · rw [ite_eq_right h3]
      have hf : ⌊t * (w.steps.length : ℝ)⌋₊ = i + 1 := by
        rw [h2, ← Nat.cast_add_one, Nat.floor_natCast]
      simp only [hf]
      rw [h2]
      push_cast
      rw [sub_self, P502.liftEdge_zero]
  · rw [ite_eq_right (by intro h3; nlinarith)]
    have hf : ⌊t * (w.steps.length : ℝ)⌋₊ = i :=
      (Nat.floor_eq_iff (hi0.trans h1)).2 ⟨h1, h2⟩
    simp only [hf]

theorem walk_variation (x : FiniteSample k) (w : WalkCode) (hw : w.Valid x) :
    eVariationOn (fun t => chart _ (P502.liftWalk x.1.1 w t)) (Icc 0 1) < ∞ := by
  by_cases he : w.steps = []
  · rw [eVariationOn.constant_on]
    · exact ENNReal.zero_lt_top
    · rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩
      simp [P502.liftWalk, he]
  have hnr : (0 : ℝ) < w.steps.length := by exact_mod_cast List.length_pos_iff.2 he
  have h := finite_pieces (fun t => chart _ (P502.liftWalk x.1.1 w t))
    (fun i => (i : ℝ) / w.steps.length)
    (fun i j hij => by
      dsimp only
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      gcongr) w.steps.length (fun i hi => ?_)
  · simpa [div_self hnr.ne'] using h
  have hle : (i : ℝ) / w.steps.length ≤ ((i + 1 : ℕ) : ℝ) / w.steps.length := by
    push_cast
    gcongr
    linarith
  rw [eVariationOn.congr (g := fun t => chart _
    (P502.liftEdge x.1.1 (w.at i) (t * w.steps.length - i)))
    (fun t ht => congrArg (chart _) (walk_on_edge x w hw hi ht.1 ht.2))]
  have hl : LipschitzWith (2 * (w.steps.length : ℝ≥0)) fun t : ℝ => chart _
      (P502.liftEdge x.1.1 (w.at i) (t * w.steps.length - i)) := by
    refine (edge_lip x.1.1 (w.at i)).comp (LipschitzWith.of_dist_le_mul fun s t => ?_)
    rw [Real.dist_eq, Real.dist_eq, show s * (w.steps.length : ℝ) - i -
      (t * w.steps.length - i) = w.steps.length * (s - t) by ring, abs_mul,
      abs_of_pos hnr]
    simp
  have := (hl.lipschitzOnWith (s := univ)).locallyBoundedVariationOn _ _
    (mem_univ ((i : ℝ) / w.steps.length)) (mem_univ (((i + 1 : ℕ) : ℝ) / w.steps.length))
  rw [univ_inter] at this
  exact lt_top_iff_ne_top.2 this

/-- Every point of a walk lies on a primal edge. -/
theorem walk_point (w : WalkCode) (t : ℝ) : ∃ (f : Flag (ST4.size k)) (p : Triangle),
    p.1.2 = 0 ∧ P502.liftWalk c w t = flagInclusion (ST1.representative c).1.val f p := by
  have he : ∀ d s, ∃ (f : Flag (ST4.size k)) (p : Triangle), p.1.2 = 0 ∧
      P502.liftEdge c d s = flagInclusion (ST1.representative c).1.val f p := by
    intro d s
    by_cases hs : s ≤ 1/2
    · exact ⟨_, edgeTriangle (2*s), rfl, by simp only [P502.liftEdge, hs, ite_true]; rfl⟩
    · exact ⟨_, edgeTriangle (2-2*s), rfl, by simp only [P502.liftEdge, hs, ite_false]; rfl⟩
  have hv : ∀ d, ∃ (f : Flag (ST4.size k)) (p : Triangle), p.1.2 = 0 ∧
      P502.liftVertex c d = flagInclusion (ST1.representative c).1.val f p := by
    intro d
    rw [← P502.liftEdge_zero]
    exact he d 0
  unfold P502.liftWalk
  split_ifs
  · exact hv _
  · exact he _ _
  · exact hv _
  · exact he _ _

theorem walk_chart_eq (w : WalkCode) (s t : ℝ) :
    chart _ (P502.liftWalk c w s) = chart _ (P502.liftWalk c w t) ↔
      P502.liftWalk c w s = P502.liftWalk c w t := by
  refine ⟨fun h => ?_, fun h => congrArg _ h⟩
  obtain ⟨f, p, hp, hs⟩ := walk_point c w s
  obtain ⟨f', p', hp', ht⟩ := walk_point c w t
  rw [hs, ht] at h ⊢
  exact chart_injective _ hp hp' h

end CriticalFK.P900
