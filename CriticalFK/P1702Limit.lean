import CriticalFK.P1702Sides
import CriticalFK.P1701

/-! P1702: the loops of the sphere and the positive addresses of the two limit fans: one loop for each positive address below a root, one
address for each loop. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1702
open I01 S48 P1637 P594 P654

section fan
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- The open cell does not meet its rim. -/
theorem ball_off {f : ℂ → ℂ} (h : P485.Chart f) : Disjoint (f '' ball 0 1) (f '' sphere 0 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, hvw⟩
  rw [mem_ball_zero_iff] at hw
  obtain ⟨r, h1, h2⟩ := exists_between hw
  have hr : 0 < r := (norm_nonneg w).trans_lt h1
  have hsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball h2.le
  have hO : IsOpen (f '' ball 0 r) := by
    rcases (h.diff.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨u, hu⟩ | h3
    · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have h3 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      have := h.inj h0 h3 ((hu 0 h0).trans (hu _ h3).symm)
      norm_num at this
    · exact h3 _ hsub isOpen_ball
  have hv1 : v ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hv
  have n1 : f ⁻¹' (f '' ball 0 r) ∈ 𝓝[closedBall 0 1] v :=
    (h.cont v hv1).preimage_mem_nhdsWithin (hO.mem_nhds (by rw [hvw]; exact ⟨w, by rwa [mem_ball_zero_iff], rfl⟩))
  have n2 : f ⁻¹' (f '' ball 0 r) ∈ 𝓝[ball 0 1] v := nhdsWithin_mono _ ball_subset_closedBall n1
  have n3 : (closedBall (0 : ℂ) r)ᶜ ∈ 𝓝[ball 0 1] v :=
    mem_nhdsWithin_of_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 hv]; exact not_le.2 h2))
  have : (𝓝[ball (0 : ℂ) 1] v).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]; exact hv1
  obtain ⟨v', ⟨⟨u, hu, huv⟩, h4⟩, h5⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem n2 n3) self_mem_nhdsWithin)
  obtain rfl := h.inj (hsub hu) h5 huv
  exact h4 (ball_subset_closedBall hu)

/-- The open cell is the bounded side of its rim. -/
theorem ball_inner {f : ℂ → ℂ} (h : P485.Chart f) (hJ : LQGMetric.JordanMap.IsJordanCurve (f '' sphere 0 1)) :
    f '' ball 0 1 = InteractingSLE.WangWu.jordanIn (f '' sphere 0 1) := by
  obtain ⟨o1, c1, -, -, o2, c2, b2, -, -⟩ := InteractingSLE.WangWu.JordanSides hJ
  set J := f '' sphere 0 1
  have hO : IsOpen (f '' ball 0 1) := P1701.chart_open h
  have hC : IsClosed (f '' closedBall 0 1) := ((isCompact_closedBall _ _).image_of_continuousOn h.cont).isClosed
  have hu : f '' closedBall 0 1 = f '' ball 0 1 ∪ J := by rw [← image_union, ball_union_sphere]
  have hdis : Disjoint (f '' ball 0 1) (f '' closedBall 0 1)ᶜ :=
    disjoint_left.2 fun x hx hx' => hx' (image_mono ball_subset_closedBall hx)
  have cov : ∀ x, x ∉ J → x ∈ f '' ball 0 1 ∪ (f '' closedBall 0 1)ᶜ := fun x hx => by
    by_cases hx' : x ∈ f '' closedBall 0 1
    · rw [hu] at hx'; exact hx'.elim Or.inl fun hj => absurd hj hx
    · exact Or.inr hx'
  have hbd : Bornology.IsBounded (f '' ball 0 1) := isBounded_ball.subset h.ball.image_subset
  have hout : InteractingSLE.WangWu.jordanOut J ⊆ (f '' closedBall 0 1)ᶜ := by
    rcases c2.subset_or_subset hO hC.isOpen_compl hdis (fun x hx => cov x hx.1) with h1 | h1
    · exact absurd (hbd.subset h1) b2
    · exact h1
  have hoff : ∀ x ∈ f '' ball 0 1, x ∉ J := fun x hx hj => (ball_off h).le_bot ⟨hx, hj⟩
  have hin : f '' ball 0 1 ⊆ InteractingSLE.WangWu.jordanIn J := fun x hx => by
    by_contra hn
    have hx' : x ∈ InteractingSLE.WangWu.jordanOut J := by
      have h0 := hoff x hx
      by_contra hn'
      exact (not_or.2 ⟨hn, hn'⟩) (by
        by_cases hb : Bornology.IsBounded (connectedComponentIn Jᶜ x)
        · exact .inl ⟨h0, hb⟩
        · exact .inr ⟨h0, hb⟩)
    exact hdis.le_bot ⟨hx, hout hx'⟩
  refine hin.antisymm ?_
  rcases c1.subset_or_subset hO hC.isOpen_compl hdis (fun x hx => cov x hx.1) with h1 | h1
  · exact h1
  · have h0 : f 0 ∈ f '' ball 0 1 := ⟨0, mem_ball_self one_pos, rfl⟩
    exact absurd (h1 (hin h0)) (fun h => h (image_mono ball_subset_closedBall h0))

/-- Disks of incomparable addresses are apart. -/
theorem balls_apart (h : Geo Φ z) (p : List ℕ) {m n : ℕ} (hmn : m ≠ n) (u w : List ℕ) :
    Disjoint (Φ.view z (p ++ m :: u) '' ball 0 1) (Φ.view z (p ++ n :: w) '' ball 0 1) := by
  have key : ∀ (k : ℕ) (v : List ℕ), Φ.view z (p ++ k :: v) = Φ.view z p ∘ T.map (Φ.node z p) (num Φ z p k) ∘ Φ.viewFrom z (p ++ [k]) v :=
    fun k v => by rw [FanSpace.view, viewFrom_append]; rfl
  have hc := viewFrom_chart Φ z h.chart
  have hd := (h.step p).2.2.2.2.2.2.2.2.2.2.1 (num Φ z p m) (num Φ z p n) (fun he => hmn (h.inj p he)) (h.some p m) (h.some p n)
  rw [key, key, image_comp, image_comp, image_comp, image_comp]
  have s1 : ∀ k v, T.map (Φ.node z p) (num Φ z p k) '' (Φ.viewFrom z (p ++ [k]) v '' ball 0 1) ⊆
      T.map (Φ.node z p) (num Φ z p k) '' ball 0 1 := fun k v => image_mono (hc _ _).ball.image_subset
  have s2 : ∀ k v, T.map (Φ.node z p) (num Φ z p k) '' (Φ.viewFrom z (p ++ [k]) v '' ball 0 1) ⊆ ball 0 1 :=
    fun k v => (s1 k v).trans (h.chart p k).ball.image_subset
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain rfl := (hc [] p).inj (s2 _ _ hy) (s2 _ _ hx) hxy
  exact hd.le_bot ⟨s1 _ _ hx, s1 _ _ hy⟩

theorem lists_split : ∀ a b : List ℕ, a ≠ b → (∃ c, c ≠ [] ∧ b = a ++ c) ∨ (∃ c, c ≠ [] ∧ a = b ++ c) ∨
    ∃ p m n u w, m ≠ n ∧ a = p ++ m :: u ∧ b = p ++ n :: w
  | [], b, h => .inl ⟨b, fun hb => h hb.symm, rfl⟩
  | a, [], h => .inr (.inl ⟨a, h, rfl⟩)
  | m :: a, n :: b, h => by
    by_cases hmn : m = n
    · subst hmn
      rcases lists_split a b (fun he => h (by rw [he])) with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩ | ⟨p, m', n', u, w, h1, h2, h3⟩
      · exact .inl ⟨c, h1, by rw [h2]; rfl⟩
      · exact .inr (.inl ⟨c, h1, by rw [h2]; rfl⟩)
      · exact .inr (.inr ⟨m :: p, m', n', u, w, h1, by rw [h2]; rfl, by rw [h3]; rfl⟩)
    · exact .inr (.inr ⟨[], m, n, a, b, hmn, rfl, rfl⟩)

/-- A positive cell inside of a cell does not touch its rim. -/
theorem rim_inside (h : Geo Φ z) (hr : ∀ a, RegularDisk (T.disk (Φ.node z a))) {a c : List ℕ} (hc : c ≠ [])
    (hp : Φ.positive z (a ++ c) = true) : Φ.view z (a ++ c) '' sphere 0 1 ⊆ Φ.view z a '' ball 0 1 := by
  obtain ⟨i, hi⟩ := P1701.loop_exists h c a hc hp
  have h1 := (hr a).2.2.2.2.2 i
  rw [hi.2.2.1] at h1
  have h2 : Φ.viewFrom z a c '' sphere 0 1 ⊆ ball 0 1 := (image_subset_image_iff OnePoint.coe_injective).1 h1
  rw [FanSpace.view, viewFrom_append, image_comp]
  exact image_mono h2

/-- **The rim of a positive cell determines its address.** -/
theorem address_unique (h : Geo Φ z) (hr : ∀ a, RegularDisk (T.disk (Φ.node z a))) {a b : List ℕ} (ha : Φ.positive z a = true)
    (hb : Φ.positive z b = true) (hJ : LQGMetric.JordanMap.IsJordanCurve (Φ.view z a '' sphere 0 1))
    (he : Φ.view z a '' sphere 0 1 = Φ.view z b '' sphere 0 1) : a = b := by
  have hc := viewFrom_chart Φ z h.chart []
  have hne : (Φ.view z a '' sphere 0 1).Nonempty := (NormedSpace.sphere_nonempty.2 zero_le_one).image _
  by_contra hab
  rcases lists_split a b hab with ⟨c, h1, rfl⟩ | ⟨c, h1, rfl⟩ | ⟨p, m, n, u, w, h1, rfl, rfl⟩
  · have h2 := rim_inside h hr h1 hb
    rw [← he] at h2
    obtain ⟨x, hx⟩ := hne
    exact (ball_off (hc a)).le_bot ⟨h2 hx, hx⟩
  · have h2 := rim_inside h hr h1 ha
    rw [he] at h2
    obtain ⟨x, hx⟩ := hne
    exact (ball_off (hc b)).le_bot ⟨h2 (he ▸ hx), he ▸ hx⟩
  · have h2 := ball_inner (hc _) hJ
    have h3 := ball_inner (hc _) (he ▸ hJ)
    rw [he] at h2
    have h4 := balls_apart h p h1 u w
    change Disjoint (Φ.viewFrom z [] _ '' _) (Φ.viewFrom z [] _ '' _) at h4
    rw [h2, h3] at h4
    have h5 : (InteractingSLE.WangWu.jordanIn (Φ.viewFrom z [] (p ++ n :: w) '' sphere 0 1)).Nonempty :=
      h3 ▸ ⟨_, 0, mem_ball_self one_pos, rfl⟩
    exact h5.ne_empty (disjoint_self.1 h4)

end fan
end CriticalFK.P1702
