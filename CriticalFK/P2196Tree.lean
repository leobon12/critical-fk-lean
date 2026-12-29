import CriticalFK.P2196Close
import CriticalFK.P1997Cutoff
import CriticalFK.P1771Term

/-! P2196: nodes of a limit tree. A child which keeps a label of the left side is cut off by the jump of the left side over the height of the label. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2196
open S08 I01 P1153 P1159 P1163 P560 P1696 P1694 P1624 P1294 P1771

/-- What is known of almost every limit tree about labels and paths. -/
structure Sharp (t : S12.PrimaryInput) : Prop where
  cut : ∀ A k, P1997.Cutoff (seen (t A), seen (t (P873.child A k)))
  close : ∀ A, ∀ ε : ℝ, 0 < ε → ∃ j, Present t A j ∧ 0 < Int.fract (labelAt t A (aim t A) - labelAt t A j) ∧
    Int.fract (labelAt t A (aim t A) - labelAt t A j) < ε

theorem slim_label (t : S12.PrimaryInput) (A : S12.Address) (j : ℕ) : (P1691.slim (t A)).2.2.2.2 j = labelAt t A j := by
  unfold labelAt P1691.slim
  cases t A <;> rfl

theorem sharp_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind}
    {p : PrimaryData Ω} (hp : P599.IsMarked κ p) : ∀ᵐ ω ∂p.law, LabelFine (p.limit ω).tree → Sharp (p.limit ω).tree := by
  filter_upwards [P1997.cutoff_ae h1 h3 hp, close_ae h1 h3 hp] with ω a1 a2 hL
  refine ⟨a1, fun A ε hε => ?_⟩
  obtain ⟨s, a, rfl⟩ : ∃ s a, S48.sideAddress s a = A := ⟨_, _, P661.sideAddress_sideOf A⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨i, j, h4, h5, h6, h7⟩ := a2 s a n
  have e : ∀ l, P1691.lab (P1691.side (p.limit ω).tree s) a l = labelAt (p.limit ω).tree (S48.sideAddress s a) l := fun l => slim_label _ _ l
  have hp : ∀ l, P2023.here (P1691.side (p.limit ω).tree s a) l ↔ Present (p.limit ω).tree (S48.sideAddress s a) l := fun l => by
    unfold Present; rw [← e]; rfl
  obtain ⟨b1, b2, -⟩ := aim_spec hL (S48.sideAddress s a)
  obtain rfl : i = aim (p.limit ω).tree (S48.sideAddress s a) := by
    rcases lt_trichotomy i (aim (p.limit ω).tree (S48.sideAddress s a)) with h | h | h
    · exact absurd ((hp i).1 h4.1) (b2 i h)
    · exact h
    · exact absurd ((hp _).2 b1) (h4.2 _ h)
  rw [e, e] at h6 h7
  refine ⟨j, ?_, h6, h7.trans hn⟩
  unfold Present; rw [← e]; exact h5

/-- The side σ of X falls below D for the first time by its jump at τ. -/
structure Crossed (X : S12.SidePath) (σ : Fin 2) (D : ℝ) (τ : ℝ≥0) : Prop where
  below : X τ σ < D
  above : ∀ s < τ, D < X s σ
  neg : G X τ < 0
  side : J X σ τ ≠ 0

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {a : S12.Address} {v : S12.PrimaryNode}

/-- Place of the label j behind the source, in units of length. -/
def far (t : S12.PrimaryInput) (a : S12.Address) (v : S12.PrimaryNode) (j : ℕ) : ℝ :=
  Int.fract (labelAt t a j - v.2.2.2.1) * tot (path v) 0

theorem sides (r : Run c P x m t C) (K : Known t) (hv : t a = .inr v) : 0 < path v 0 0 ∧ 0 < path v 0 1 :=
  have h := fun i => (K.proper.alive a v hv 0 (by rw [ENNReal.coe_zero]; exact (node_good r hv).life_pos) i).1
  ⟨h 0, h 1⟩

theorem total_eq : tot (path v) 0 = path v 0 0 + path v 0 1 := rfl

/-- **The jump which cuts off a child with the label j.** -/
theorem cut_node (r : Run c P x m t C) (K : Known t) (Sh : Sharp t) (hv : t a = .inr v) {k j : ℕ} {τ : ℝ≥0} (hi : Inherits t (P873.child a k))
    (hp : Present t (P873.child a k) j) (h0 : G (path v) τ ≠ 0) (hs : P594.perimOf (t (P873.child a k)) = |G (path v) τ|) :
    (far t a v j < path v 0 0 ∧ Crossed (path v) 0 (path v 0 0 - far t a v j) τ) ∨
      (path v 0 0 < far t a v j ∧ Crossed (path v) 1 (far t a v j - path v 0 0) τ) := by
  have h1 := Sh.cut a k
  have hR := K.route a v hv
  obtain ⟨u, hu⟩ : ∃ u, t (P873.child a k) = .inr u := by
    cases h : t (P873.child a k) with
    | inl y => have h' := hi.1; rw [h] at h'; cases h'
    | inr u => exact ⟨u, rfl⟩
  have e1 : (seen (t (P873.child a k))).1.1 = true := by rw [hu]; rfl
  have e2 : (seen (t (P873.child a k))).1.2.1 = 0 := by have := hi.2; rw [hu] at this ⊢; exact this
  have e3 : (seen (t (P873.child a k))).1.2.2.2.2 j < 1 := by
    change (P1691.slim _).2.2.2.2 j < 1; rw [slim_label]; exact hp
  have e4 : (seen (t (P873.child a k))).1.2.2.2.1 = |G (path v) τ| := by rw [← hs, hu]; rfl
  have e5 : (seen (t a)).1.2.2.2.2 j = labelAt t a j := slim_label t a j
  have e6 : (seen (t a)).1.2.1 = v.2.2.2.1 := by rw [hv]; rfl
  have e7 : (seen (t a)).2 = path v := by rw [hv]; rfl
  have h2 := h1 e1 e2 j e3
  dsimp only at h2
  rw [e4, e5, e6, e7] at h2
  have hstop : ∀ (σ : Fin 2) (s : ℝ≥0), (life v).toNNReal ≤ s → path v s σ = 0 := fun σ s hs => by
    rw [r.fine.good.stop a v hv s (by
      have h : ((life v).toNNReal : ℝ≥0∞) = life v := ENNReal.coe_toNNReal (node_good r hv).life_top
      rw [← h]; exact_mod_cast hs)]; rfl
  have key : ∀ (σ : Fin 2) (D : ℝ), 0 ≤ D → P1997.Drop σ D |G (path v) τ| (path v) → Crossed (path v) σ D τ := by
    intro σ D hD h
    obtain ⟨τ', q0, q1, q2, q3⟩ := h.at hD (hstop σ)
    have q4 : J (path v) σ τ' = -|G (path v) τ| := by
      unfold J MoT.Lev.jump
      rw [left_coord _ q0]; linarith
    have q5 : J (path v) σ τ' ≠ 0 := by rw [q4]; exact neg_ne_zero.2 (abs_pos.2 h0).ne'
    have q6 : G (path v) τ' = -|G (path v) τ| := by rw [← J_eq hR.one q5]; exact q4
    obtain rfl : τ = τ' := r.fine.good.ties a v hv τ τ' h0 (by rw [q6, abs_neg, abs_abs])
    exact ⟨q1, q2, by rw [q6]; exact neg_neg_of_pos (abs_pos.2 h0), q5⟩
  rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact .inl ⟨h2, key _ _ (sub_pos.2 h2).le h3⟩
  · exact .inr ⟨h2, key _ _ (sub_pos.2 h2).le h3⟩

/-- Distance of a label from the target, on the left side. -/
theorem far_eq (r : Run c P x m t C) (K : Known t) (hv : t a = .inr v) {j : ℕ} :
    (far t a v j < path v 0 0 → Int.fract (labelAt t a (aim t a) - labelAt t a j) * tot (path v) 0 = path v 0 0 - far t a v j) ∧
    (Int.fract (labelAt t a (aim t a) - labelAt t a j) * tot (path v) 0 < path v 0 0 →
      Int.fract (labelAt t a (aim t a) - labelAt t a j) * tot (path v) 0 = path v 0 0 - far t a v j) := by
  obtain ⟨h0, h1⟩ := sides r K hv
  have hT : 0 < tot (path v) 0 := add_pos h0 h1
  obtain ⟨a1, a2, -⟩ := aim_spec r.fine.extra.labels a
  obtain ⟨z, hz⟩ := K.aim a _ a1 a2
  have e0 : P594.perimOf (t a) = tot (path v) 0 := by rw [hv]; rfl
  have e1 : sourceOf (t a) = v.2.2.2.1 := by rw [hv]; rfl
  have e2 : P560.leftOf (t a) = path v 0 0 := by rw [hv]; rfl
  rw [e0, e1, e2] at hz
  unfold far
  set g := path v 0 0 / tot (path v) 0 with hg
  have g1 : g * tot (path v) 0 = path v 0 0 := div_mul_cancel₀ _ hT.ne'
  have hA : labelAt t a (aim t a) = v.2.2.2.1 + g + z := by rw [hg]; field_simp; linarith
  have g0 : 0 < g := div_pos h0 hT
  have g2 : g < 1 := (div_lt_one hT).2 (by rw [total_eq]; linarith)
  set f := Int.fract (labelAt t a j - v.2.2.2.1) with hf
  set d := Int.fract (labelAt t a (aim t a) - labelAt t a j) with hd
  have f0 : 0 ≤ f := Int.fract_nonneg _
  have d0 : 0 ≤ d := Int.fract_nonneg _
  have f1 : f < 1 := Int.fract_lt_one _
  have d1 : d < 1 := Int.fract_lt_one _
  -- g - f - d is a whole number
  have hn : ((⌊labelAt t a (aim t a) - labelAt t a j⌋ + ⌊labelAt t a j - v.2.2.2.1⌋ - z : ℤ) : ℝ) = g - f - d := by
    push_cast
    linarith [Int.floor_add_fract (labelAt t a (aim t a) - labelAt t a j), Int.floor_add_fract (labelAt t a j - v.2.2.2.1)]
  generalize (⌊labelAt t a (aim t a) - labelAt t a j⌋ + ⌊labelAt t a j - v.2.2.2.1⌋ - z : ℤ) = n at hn
  constructor
  · intro h
    rw [← g1] at h ⊢
    have h := lt_of_mul_lt_mul_right h hT.le
    have h3 : (-1 : ℝ) < n := by linarith
    have h4 : (n : ℝ) < 1 := by linarith
    have h3 : -1 < n := by exact_mod_cast h3
    have h4 : n < 1 := by exact_mod_cast h4
    obtain rfl : n = 0 := by omega
    rw [show d = g - f by push_cast at hn; linarith]; ring
  · intro h
    rw [← g1] at h ⊢
    have h := lt_of_mul_lt_mul_right h hT.le
    have h3 : (-1 : ℝ) < n := by linarith
    have h4 : (n : ℝ) < 1 := by linarith
    have h3 : -1 < n := by exact_mod_cast h3
    have h4 : n < 1 := by exact_mod_cast h4
    obtain rfl : n = 0 := by omega
    rw [show d = g - f by push_cast at hn; linarith]; ring

/-- **Labels of children, close to the target on the left.** -/
theorem near_node (r : Run c P x m t C) (K : Known t) (Sh : Sharp t) (hv : t a = .inr v) {ε : ℝ} (hε : 0 < ε) :
    ∃ k j, Inherits t (P873.child a k) ∧ Present t (P873.child a k) j ∧ Present t a j ∧ j ≠ aim t a ∧ 0 < path v 0 0 - far t a v j ∧ path v 0 0 - far t a v j < ε := by
  obtain ⟨h0, h1⟩ := sides r K hv
  have hT : 0 < tot (path v) 0 := add_pos h0 h1
  obtain ⟨j, j1, j2, j3⟩ := Sh.close a (min ε (path v 0 0) / tot (path v) 0) (div_pos (lt_min hε h0) hT)
  have hne : j ≠ aim t a := fun h => by rw [h, sub_self, Int.fract_zero] at j2; exact lt_irrefl _ j2
  obtain ⟨k, ⟨k1, k2⟩, -⟩ := (aim_spec r.fine.extra.labels a).2.2.2 j hne j1
  have h2 := (lt_div_iff₀ hT).1 j3
  have h3 := (far_eq r K hv).2 (h2.trans_le (min_le_right _ _))
  rw [h3] at h2
  exact ⟨k, j, k1, k2, j1, hne, by rw [← h3]; exact mul_pos j2 hT, h2.trans_le (min_le_left _ _)⟩

/-- The left side stays away from 0 up to a time before the end. -/
theorem low (K : Known t) (hv : t a = .inr v) {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v) : ∃ ε : ℝ, 0 < ε ∧ ∀ s ≤ θ, ε ≤ path v s 0 := by
  by_contra! hc
  choose s hs h2 using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨τ, hτ, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (fun n => (⟨zero_le, hs n⟩ : s n ∈ Icc 0 θ))
  obtain ⟨a1, a2⟩ := K.proper.alive a v hv τ ((ENNReal.coe_le_coe.2 hτ.2).trans_lt hθ) 0
  obtain ⟨ε, hε, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ path v τ 0 ∧ (0 < τ → 2 * ε ≤ Function.leftLim (fun r => path v r) τ 0) := by
    rcases eq_or_ne τ 0 with rfl | h
    · exact ⟨path v 0 0 / 2, half_pos a1, by linarith, fun h => absurd h (lt_irrefl _)⟩
    · have a3 : 0 < Function.leftLim (fun r => path v r) τ 0 := by rw [← left_coord _ (pos_iff_ne_zero.2 h)]; exact a2 (pos_iff_ne_zero.2 h)
      exact ⟨min (path v τ 0) (Function.leftLim (fun r => path v r) τ 0) / 2, half_pos (lt_min a1 a3), by linarith [min_le_left (path v τ 0) (Function.leftLim (fun r => path v r) τ 0)],
        fun _ => by linarith [min_le_right (path v τ 0) (Function.leftLim (fun r => path v r) τ 0)]⟩
  obtain ⟨ρ, hρ, h3⟩ := path_near (path v) τ hε
  have l1 : Tendsto (fun n => (s (φ n) : ℝ)) atTop (𝓝 (τ : ℝ)) := (NNReal.continuous_coe.tendsto _).comp hlim
  have l2 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨n, n1, n2⟩ := ((Metric.tendsto_nhds.1 l1 ρ hρ).and (l2.eventually (gt_mem_nhds hε))).exists
  rw [Real.dist_eq] at n1
  have h4 := h2 (φ n)
  rcases lt_or_ge (s (φ n)) τ with h | h
  · have := abs_lt.1 ((coord_dist _ _ 0).trans_lt ((h3 _ n1).1 h))
    linarith [e2 (zero_le.trans_lt h), this.1]
  · have := abs_lt.1 ((coord_dist _ _ 0).trans_lt ((h3 _ n1).2 h))
    linarith [this.1]

end
end CriticalFK.P2196
