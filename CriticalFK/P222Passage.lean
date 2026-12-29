import CriticalFK.P222Gate
import CriticalFK.P222Chord

/-! A path in the closed disk which joins neighborhoods of two boundary points
reaches a fixed compact interior set or crosses one of six fixed gates twice. -/
noncomputable section
open Set Topology Metric Filter
namespace CriticalFK.P222

/-- `E` is the gate cut off by the closed set `T` near `z`. -/
def IsGate (T E : Set ℂ) (z : ℂ) (δ : ℝ) : Prop :=
  E ⊆ ball z δ ∧
    (∃ c ∈ sphere (0 : ℂ) 1, c ∈ ball z δ ∧ ∃ ρ > 0, ball c ρ ∩ closedBall 0 1 ⊆ E) ∧
    Disjoint E T ∧ ∀ S : Set ℂ, IsPreconnected S → S ⊆ closedBall 0 1 → Disjoint S T →
      (S ∩ E).Nonempty → S ⊆ E

theorem three_points {h : ℂ → ℝ} (hh : Continuous h)
    (hP : (sphere (0 : ℂ) 1 ∩ {z | 0 < h z}).Infinite) :
    ∃ (z : Fin 3 → ℂ) (δ : ℝ), 0 < δ ∧ δ < 2 ∧ (∀ k, ‖z k‖ = 1) ∧
      (∀ k, ball (z k) δ ⊆ {z | 0 < h z}) ∧
      ∀ k l, k ≠ l → Disjoint (ball (z k) δ) (ball (z l) δ) := by
  let e := hP.natEmbedding
  let z : Fin 3 → ℂ := fun k => (e k).1
  have hz : ∀ k, z k ∈ sphere (0 : ℂ) 1 ∩ {z | 0 < h z} := fun k => (e k).2
  have hinj : ∀ k l, k ≠ l → z k ≠ z l := fun k l hkl he =>
    hkl (Fin.ext (e.injective (Subtype.ext he)))
  have hop : IsOpen {z | 0 < h z} := isOpen_lt continuous_const hh
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, ball (z k) δ ⊆ {z | 0 < h z} := by
    refine eventually_all.2 fun k => ?_
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop _ (hz k).2
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    exact (ball_subset_ball hδ.2.le).trans hb
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k l, k ≠ l → Disjoint (ball (z k) δ) (ball (z l) δ) := by
    refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
    by_cases hkl : k = l
    · exact Eventually.of_forall fun _ hn => absurd hkl hn
    · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 (hinj k l hkl)))] with δ hδ _
      exact ball_disjoint_ball (by linarith [hδ.2])
  obtain ⟨δ, h1, h2, h3⟩ := (h1.and (h2.and (Ioo_mem_nhdsGT (two_pos : (0 : ℝ) < 2)))).exists
  exact ⟨z, δ, h3.1, h3.2, fun k => by simpa using (hz k).1, h1, h2⟩

/-- **Three gates.** A path which visits three disjoint gates crosses the middle one twice. -/
theorem three_gates {T E : Fin 3 → Set ℂ} {z : Fin 3 → ℂ} {δ : ℝ}
    (hE : ∀ k, IsGate (T k) (E k) (z k) δ)
    (hd : ∀ k l, k ≠ l → Disjoint (ball (z k) δ) (ball (z l) δ))
    {γ : ℝ → ℂ} {s t : ℝ} (hγ : ContinuousOn γ (Icc s t))
    (hm : MapsTo γ (Icc s t) (closedBall 0 1)) (hv : ∀ k, ∃ r ∈ Ioo s t, γ r ∈ E k) :
    ∃ k, ∃ r₁ r₂, s < r₁ ∧ r₁ < r₂ ∧ r₂ < t ∧ γ r₁ ∈ T k ∧ γ r₂ ∈ T k := by
  choose m hmI hmE using hv
  have hdE : ∀ k l, k ≠ l → γ (m k) ∉ E l := fun k l hkl h =>
    Set.disjoint_left.1 (hd k l hkl) ((hE k).1 (hmE k)) ((hE l).1 h)
  have hne : ∀ k l, k ≠ l → m k ≠ m l := fun k l hkl he => hdE k l hkl (he ▸ hmE l)
  have mid : ∀ i j k, m i < m j → m j < m k →
      ∃ k, ∃ r₁ r₂, s < r₁ ∧ r₁ < r₂ ∧ r₂ < t ∧ γ r₁ ∈ T k ∧ γ r₂ ∈ T k := by
    intro i j k hij hjk
    have hi : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    have hk : k ≠ j := by rintro rfl; exact lt_irrefl _ hjk
    have cross : ∀ x y, Icc x y ⊆ Ioo s t → m j ∈ Icc x y →
        (∃ w ∈ Icc x y, γ w ∉ E j) → ∃ r ∈ Icc x y, γ r ∈ T j := by
      rintro x y hxy hj ⟨w, hw, hwE⟩
      by_contra hn
      push Not at hn
      have hs' : Icc x y ⊆ Icc s t := hxy.trans Ioo_subset_Icc_self
      have := (hE j).2.2.2 (γ '' Icc x y) (isPreconnected_Icc.image _ (hγ.mono hs'))
        (by rintro _ ⟨r, hr, rfl⟩; exact hm (hs' hr))
        (Set.disjoint_left.2 (by rintro _ ⟨r, hr, rfl⟩; exact hn r hr))
        ⟨_, mem_image_of_mem γ hj, hmE j⟩
      exact hwE (this (mem_image_of_mem γ hw))
    have hoff : ∀ r, γ r ∈ T j → r ≠ m j := by
      rintro _ hr rfl
      exact Set.disjoint_left.1 (hE j).2.2.1 (hmE j) hr
    obtain ⟨r₁, h1, e1⟩ := cross (m i) (m j)
      (fun x hx => ⟨(hmI i).1.trans_le hx.1, hx.2.trans_lt (hmI j).2⟩)
      (right_mem_Icc.2 hij.le) ⟨m i, left_mem_Icc.2 hij.le, hdE i j hi⟩
    obtain ⟨r₂, h2, e2⟩ := cross (m j) (m k)
      (fun x hx => ⟨(hmI j).1.trans_le hx.1, hx.2.trans_lt (hmI k).2⟩)
      (left_mem_Icc.2 hjk.le) ⟨m k, right_mem_Icc.2 hjk.le, hdE k j hk⟩
    exact ⟨j, r₁, r₂, (hmI i).1.trans_le h1.1,
      (lt_of_le_of_ne h1.2 (hoff _ e1)).trans_le h2.1, h2.2.trans_lt (hmI k).2, e1, e2⟩
  have n01 := hne 0 1 (by decide)
  have n02 := hne 0 2 (by decide)
  have n12 := hne 1 2 (by decide)
  rcases lt_or_gt_of_ne n01 with a | a <;> rcases lt_or_gt_of_ne n02 with b | b <;>
    rcases lt_or_gt_of_ne n12 with c | c
  · exact mid 0 1 2 a c
  · exact mid 0 2 1 b c
  · exact absurd (a.trans c) (not_lt.2 b.le)
  · exact mid 2 0 1 b a
  · exact mid 1 0 2 a b
  · exact absurd (c.trans a) (not_lt.2 b.le)
  · exact mid 1 2 0 c b
  · exact mid 2 1 0 c a

/-- A path between boundary neighborhoods reaches the core or crosses a gate twice. -/
theorem plane_passage {G : Type*} (T : G → Set ℂ)
    (hG : ∀ z : ℂ, ‖z‖ = 1 → ∀ δ : ℝ, 0 < δ → δ < 2 → ∃ g E, IsGate (T g) E z δ)
    {a b : ℂ} (hab : a ≠ b) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ (Va Vb K : Set ℂ) (F : Set G), F.Finite ∧ IsOpen Va ∧ IsOpen Vb ∧ a ∈ Va ∧ b ∈ Vb ∧
      IsCompact K ∧ K ⊆ ball 0 1 ∧
      ∀ (γ : ℝ → ℂ) (s t : ℝ), s < t → ContinuousOn γ (Icc s t) →
        MapsTo γ (Icc s t) (closedBall 0 1) →
        ((γ s ∈ Va ∧ γ t ∈ Vb) ∨ (γ t ∈ Va ∧ γ s ∈ Vb)) →
        (∃ r ∈ Ioo s t, γ r ∈ K) ∨
          ∃ g ∈ F, ∃ r₁ r₂, s < r₁ ∧ r₁ < r₂ ∧ r₂ < t ∧ γ r₁ ∈ T g ∧ γ r₂ ∈ T g := by
  obtain ⟨z, δ, hδ, hδ2, hz, hzs, hzd⟩ :=
    three_points (continuous_side a b) (arc_infinite hab ha hb)
  obtain ⟨z', δ', hδ', hδ2', hz', hzs', hzd'⟩ :=
    three_points (continuous_side b a) (arc_infinite hab.symm hb ha)
  choose g E hE using fun k => hG (z k) (hz k) δ hδ hδ2
  choose g' E' hE' using fun k => hG (z' k) (hz' k) δ' hδ' hδ2'
  choose c hc hcz ρ hρ hcE using fun k => (hE k).2.1
  choose c' hc' hcz' ρ' hρ' hcE' using fun k => (hE' k).2.1
  have hneg : ∀ w, side a b w = -side b a w := fun w => by simp only [side]; ring
  choose f hf hfa hfb hf0 using fun j k => exists_chord hab ha hb
    (mem_sphere_zero_iff_norm.1 (hc j)) (mem_sphere_zero_iff_norm.1 (hc' k))
    (hzs j (hcz j)) (by rw [hneg]; exact neg_neg_of_pos (hzs' k (hcz' k)))
  let Kjk : Fin 3 × Fin 3 → Set ℂ := fun p => (closedBall 0 1 ∩ {w | f p.1 p.2 w = 0}) \
    (ball (c p.1) (ρ p.1) ∪ ball (c' p.2) (ρ' p.2))
  refine ⟨⋂ p : Fin 3 × Fin 3, {w | f p.1 p.2 w < 0}, ⋂ p : Fin 3 × Fin 3, {w | 0 < f p.1 p.2 w},
    ⋃ p, Kjk p, range g ∪ range g', (finite_range g).union (finite_range g'),
    isOpen_iInter_of_finite fun p => isOpen_lt (hf _ _) continuous_const,
    isOpen_iInter_of_finite fun p => isOpen_lt continuous_const (hf _ _),
    mem_iInter.2 fun p => hfa _ _, mem_iInter.2 fun p => hfb _ _,
    isCompact_iUnion fun p => ((isCompact_closedBall _ _).inter_right
      (isClosed_eq (hf _ _) continuous_const)).diff (isOpen_ball.union isOpen_ball), ?_, ?_⟩
  · refine iUnion_subset fun p w hw => ?_
    have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw.1.1
    refine mem_ball_zero_iff.2 (lt_of_le_of_ne hw1 fun h => ?_)
    rcases hf0 p.1 p.2 w h hw.1.2 with rfl | rfl
    · exact hw.2 (Or.inl (mem_ball_self (hρ _)))
    · exact hw.2 (Or.inr (mem_ball_self (hρ' _)))
  · intro γ s t hst hγ hm hends
    by_cases hK : ∃ r ∈ Ioo s t, γ r ∈ ⋃ p, Kjk p
    · exact Or.inl hK
    right
    have hpair : ∀ j k, (∃ r ∈ Ioo s t, γ r ∈ E j) ∨ ∃ r ∈ Ioo s t, γ r ∈ E' k := by
      intro j k
      have hcont : ContinuousOn (fun r => f j k (γ r)) (Icc s t) := (hf j k).comp_continuousOn hγ
      have h0 : ∃ r ∈ Ioo s t, f j k (γ r) = 0 := by
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact intermediate_value_Ioo hst.le hcont ⟨mem_iInter.1 h1 (j, k), mem_iInter.1 h2 (j, k)⟩
        · exact intermediate_value_Ioo' hst.le hcont ⟨mem_iInter.1 h1 (j, k), mem_iInter.1 h2 (j, k)⟩
      obtain ⟨r, hr, h0⟩ := h0
      have hrC := hm (Ioo_subset_Icc_self hr)
      by_contra hn
      push Not at hn
      refine hK ⟨r, hr, mem_iUnion.2 ⟨(j, k), ⟨hrC, h0⟩, ?_⟩⟩
      rintro (h | h)
      · exact hn.1 r hr (hcE j ⟨h, hrC⟩)
      · exact hn.2 r hr (hcE' k ⟨h, hrC⟩)
    by_cases hall : ∀ j, ∃ r ∈ Ioo s t, γ r ∈ E j
    · obtain ⟨k, h⟩ := three_gates hE hzd hγ hm hall
      exact ⟨g k, Or.inl (mem_range_self k), h⟩
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      obtain ⟨k, h⟩ := three_gates hE' hzd' hγ hm fun k =>
        (hpair j k).resolve_left (by push Not; exact hj)
      exact ⟨g' k, Or.inr (mem_range_self k), h⟩

end CriticalFK.P222
