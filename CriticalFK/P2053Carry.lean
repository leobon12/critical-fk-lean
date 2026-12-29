import CriticalFK.P2053Topo

/-! P2053, plane topology, second part: `Motion.carry`. A component of the complement of X which stays near X goes to a component of the
complement of f '' X; every other point near X is joined to a point at distance 9 δ, where the logarithm criterion holds. -/
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P2053

/-- f is a homeomorphism from N to N' with inverse g, which moves every point by at most δ; N and N' contain neighbourhoods of X and f '' X. -/
structure Motion (δ : ℝ) (X N N' : Set ST1.Sphere) (f g : ST1.Sphere → ST1.Sphere) : Prop where
  pos : 0 < δ
  closed : IsClosed X
  ne : X.Nonempty
  cf : ContinuousOn f N
  cg : ContinuousOn g N'
  mf : MapsTo f N N'
  mg : MapsTo g N' N
  gf : ∀ x ∈ N, g (f x) = x
  fg : ∀ y ∈ N', f (g y) = y
  small : ∀ x ∈ N, dist (f x) x ≤ δ
  near : ∀ y, ∀ x ∈ X, dist x y ≤ 9 * δ → y ∈ N
  near' : ∀ y, ∀ x ∈ X, dist (f x) y ≤ 11 * δ → y ∈ N'
  fin : N ⊆ range pt
  fin' : N' ⊆ range pt

namespace Motion
variable {δ : ℝ} {X N N' : Set ST1.Sphere} {f g : ST1.Sphere → ST1.Sphere} (M : Motion δ X N N' f g)
include M

theorem sub : X ⊆ N := fun x hx => M.near x x hx (by rw [dist_self]; linarith [M.pos])

theorem inj {x y : ST1.Sphere} (hx : x ∈ N) (hy : y ∈ N) (h : f x = f y) : x = y := by rw [← M.gf x hx, h, M.gf y hy]

theorem closed' : IsClosed (f '' X) := (M.closed.isCompact.image_of_continuousOn (M.cf.mono M.sub)).isClosed

theorem sub' : f '' X ⊆ range pt := by rintro _ ⟨x, hx, rfl⟩; exact M.fin' (M.mf (M.sub hx))

theorem off {x : ST1.Sphere} (hx : x ∈ N) (h : x ∉ X) : f x ∉ f '' X := by
  rintro ⟨y, hy, e⟩; exact h (M.inj (M.sub hy) hx e ▸ hy)

/-- Far points which are not separated by the image are not separated by X. -/
theorem back {a b : ℂ} (ha : ∀ x ∈ X, 9 * δ ≤ dist x (pt a)) (hb : ∀ x ∈ X, 9 * δ ≤ dist x (pt b)) (h : Joined (f '' X) (pt a) (pt b)) :
    Joined X (pt a) (pt b) :=
  joined_back M.pos M.closed (M.cf.mono M.sub) (fun x hx => M.small x (M.sub hx)) (M.sub.trans M.fin) M.sub'
    (fun x hx => by linarith [ha x hx, M.pos]) (fun x hx => by linarith [hb x hx, M.pos]) h

/-- A component which stays near X goes onto a component. -/
theorem onto {a : ST1.Sphere} (ha : a ∉ X) (h : ∀ y ∈ connectedComponentIn Xᶜ a, ∃ x ∈ X, dist x y < 9 * δ) {y : ST1.Sphere}
    (hy : Joined (f '' X) (f a) y) : ∃ u, Joined X a u ∧ y = f u ∧ u ∈ N := by
  set U := connectedComponentIn Xᶜ a with hU
  have hUN : U ⊆ N := fun u hu => by obtain ⟨x, hx, h1⟩ := h u hu; exact M.near u x hx h1.le
  have hUo : IsOpen U := M.closed.isOpen_compl.connectedComponentIn
  have haU : a ∈ U := mem_connectedComponentIn ha
  have hcl : closure U ⊆ U ∪ X := fun p hp => by
    by_cases hpX : p ∈ X
    · exact .inr hpX
    · have h1 : IsPreconnected (insert p U) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hp subset_closure)
      exact .inl (h1.subset_connectedComponentIn (mem_insert_of_mem _ haU)
        (insert_subset hpX (connectedComponentIn_subset _ _)) (mem_insert _ _))
  have hclN : closure U ⊆ N := hcl.trans (union_subset hUN M.sub)
  have hVo : IsOpen (f '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨x, hx, h1⟩ := h u hu
    have h2 : dist (f x) (f u) < 11 * δ := by
      have k1 := M.small x (M.sub hx)
      have k2 := M.small u (hUN hu)
      have k3 := dist_triangle4 (f x) x u (f u)
      rw [dist_comm u] at k3
      linarith
    have h3 : N' ∈ 𝓝 (f u) := by
      refine mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 ?_) : Metric.ball (f x) (11 * δ) ∈ 𝓝 (f u)) fun y hy => M.near' y x hx ?_
      · rw [dist_comm]; exact h2
      · rw [dist_comm]; exact (Metric.mem_ball.1 hy).le
    have h4 : g ⁻¹' U ∈ 𝓝 (f u) := (M.cg.continuousAt h3).preimage_mem_nhds (hUo.mem_nhds (by rw [M.gf u (hUN hu)]; exact hu))
    filter_upwards [h3, h4] with y h5 h6
    exact ⟨g y, h6, M.fg y h5⟩
  obtain ⟨C, c1, c2, c3, c4⟩ := hy
  have hsub : C ⊆ f '' U := by
    refine c1.subset_of_closure_inter_subset hVo ⟨_, c2, _, haU, rfl⟩ ?_
    rintro p ⟨hp, hpC⟩
    have h1 : IsClosed (f '' closure U) := (isClosed_closure.isCompact.image_of_continuousOn (M.cf.mono hclN)).isClosed
    obtain ⟨u, hu, rfl⟩ := closure_minimal (image_mono subset_closure) h1 hp
    rcases hcl hu with h2 | h2
    · exact ⟨u, h2, rfl⟩
    · exact absurd ⟨u, h2, rfl⟩ (disjoint_left.1 c4 hpC)
  obtain ⟨u, hu, rfl⟩ := hsub c3
  exact ⟨u, joined_of hu, rfl, hUN hu⟩

/-- A point near X whose component leaves the neighbourhood is joined to a point at distance 9 δ, before and after the motion. -/
theorem leave {a y : ST1.Sphere} (h : ∃ x ∈ X, dist x a < 9 * δ) (hy : Joined X a y) (hf : ∀ x ∈ X, 9 * δ ≤ dist x y) :
    ∃ b : ℂ, (∀ x ∈ X, 9 * δ ≤ dist x (pt b)) ∧ Joined X a (pt b) ∧ Joined (f '' X) (f a) (pt b) := by
  obtain ⟨c, rfl, rfl, hc⟩ := hy.path M.closed
  let D : unitInterval → ℝ := fun t => Metric.infDist (c t) X
  have hD : Continuous D := (Metric.continuous_infDist_pt X).comp c.continuous
  have far (t) : 9 * δ ≤ D t ↔ ∀ x ∈ X, 9 * δ ≤ dist x (c t) := by
    refine (Metric.le_infDist M.ne).trans ?_
    simp only [dist_comm]
  have h0 : D 0 < 9 * δ := by
    obtain ⟨x, hx, h1⟩ := h
    exact (Metric.infDist_le_dist_of_mem hx).trans_lt (by rwa [dist_comm])
  obtain ⟨t, ht, hmin⟩ := ((isClosed_le continuous_const hD).isCompact (X := unitInterval)).exists_isLeast ⟨1, (far 1).2 hf⟩
  have ht : 9 * δ ≤ D t := ht
  have hle : ∀ s ∈ Icc 0 t, D s ≤ 9 * δ := by
    intro s hs
    by_contra hcon
    have h1 : 9 * δ ∈ Icc (D 0) (D s) := ⟨h0.le, (not_le.1 hcon).le⟩
    obtain ⟨r, hr, h2⟩ := intermediate_value_Icc hs.1 hD.continuousOn h1
    have h3 : t ≤ r := hmin (show 9 * δ ≤ D r from h2.ge)
    have h4 : r = s := le_antisymm hr.2 (hs.2.trans h3)
    exact hcon (by rw [← h4]; exact h2.le)
  have hN : ∀ s ∈ Icc 0 t, c s ∈ N := fun s hs => by
    obtain ⟨x, hx, h1⟩ := M.closed.isCompact.exists_infDist_eq_dist M.ne (c s)
    refine M.near _ x hx ?_
    rw [dist_comm, ← h1]; exact hle s hs
  have hC : IsPreconnected (c '' Icc 0 t) := isPreconnected_Icc.image _ c.continuous.continuousOn
  have hCN : c '' Icc 0 t ⊆ N := by rintro _ ⟨s, hs, rfl⟩; exact hN s hs
  have m0 : c 0 ∈ c '' Icc 0 t := ⟨0, ⟨le_rfl, t.2.1⟩, rfl⟩
  have m1 : c t ∈ c '' Icc 0 t := ⟨t, ⟨t.2.1, le_rfl⟩, rfl⟩
  obtain ⟨b, hb⟩ := M.fin (hCN m1)
  obtain ⟨b', hb'⟩ := M.fin' (M.mf (hCN m1))
  have hfar := (far t).1 ht
  refine ⟨b, by rwa [hb], ⟨_, hC, m0, hb ▸ m1, disjoint_left.2 (by rintro _ ⟨s, -, rfl⟩; exact hc s)⟩, ?_⟩
  refine Joined.trans (y := pt b') ⟨f '' (c '' Icc 0 t), hC.image _ (M.cf.mono hCN), ⟨_, m0, rfl⟩, hb' ▸ ⟨_, m1, rfl⟩, disjoint_left.2 ?_⟩ ?_
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact M.off (hN s hs) (hc s)
  · refine (joined_near M.pos M.closed' (M.ne.image f) M.sub' ?_ ?_).symm
    · rw [hb, hb', dist_comm]; exact M.small _ (hCN m1)
    · rintro _ ⟨x, hx, rfl⟩
      rw [hb]
      have k1 := hfar x hx
      have k2 := M.small x (M.sub hx)
      have k3 := dist_triangle x (f x) (c t)
      rw [dist_comm x (f x)] at k3
      linarith

/-- The new place of a point, and what is known about its component. -/
theorem split {a : ℂ} (ha : (pt a : ST1.Sphere) ∉ X) : ∃ a' : ST1.Sphere, dist a' (pt a) ≤ δ ∧
    ((∃ b : ℂ, (∀ x ∈ X, 9 * δ ≤ dist x (pt b)) ∧ Joined X (pt a) (pt b) ∧ Joined (f '' X) a' (pt b)) ∨
      (pt a ∈ N ∧ a' = f (pt a) ∧ ∀ y, Joined (f '' X) a' y → ∃ u, Joined X (pt a) u ∧ y = f u ∧ u ∈ N)) := by
  by_cases h : ∀ x ∈ X, 9 * δ ≤ dist x (pt a)
  · refine ⟨pt a, by rw [dist_self]; exact M.pos.le, .inl ⟨a, h, ⟨{pt a}, isPreconnected_singleton, rfl, rfl, disjoint_singleton_left.2 ha⟩,
      ⟨{pt a}, isPreconnected_singleton, rfl, rfl, disjoint_singleton_left.2 ?_⟩⟩⟩
    rintro ⟨x, hx, e⟩
    have k1 := h x hx
    have k2 := M.small x (M.sub hx)
    rw [e, dist_comm] at k2
    linarith [M.pos]
  · push Not at h
    obtain ⟨x, hx, h1⟩ := h
    have hN : pt a ∈ N := M.near _ x hx h1.le
    refine ⟨f (pt a), M.small _ hN, ?_⟩
    by_cases h2 : ∃ y ∈ connectedComponentIn Xᶜ (pt a), ∀ x ∈ X, 9 * δ ≤ dist x y
    · obtain ⟨y, hy, h3⟩ := h2
      exact .inl (M.leave ⟨x, hx, h1⟩ (joined_of hy) h3)
    · push Not at h2
      exact .inr ⟨hN, rfl, fun y hy => M.onto ha h2 hy⟩

/-- **Separated points stay separated, up to δ.** -/
theorem carry {a b : ℂ} (ha : (pt a : ST1.Sphere) ∉ X) (hb : (pt b : ST1.Sphere) ∉ X) (h : ¬ Joined X (pt a) (pt b)) :
    ∃ a' b' : ST1.Sphere, dist a' (pt a) ≤ δ ∧ dist b' (pt b) ≤ δ ∧ ¬ Joined (f '' X) a' b' := by
  -- a component near X against a point which is joined to a far one
  have mix : ∀ {a b : ℂ} {a' : ST1.Sphere}, (∀ y, Joined (f '' X) a' y → ∃ u, Joined X (pt a) u ∧ y = f u ∧ u ∈ N) →
      (∀ x ∈ X, 9 * δ ≤ dist x (pt b)) → Joined (f '' X) a' (pt b) → Joined X (pt a) (pt b) := by
    intro a b a' h1 h2 h3
    obtain ⟨u, h4, h5, h6⟩ := h1 _ h3
    obtain ⟨v, rfl⟩ := M.fin h6
    refine h4.trans (joined_near M.pos M.closed M.ne (M.sub.trans M.fin) ?_ fun x hx => by linarith [h2 x hx, M.pos]).symm
    rw [h5]; exact M.small _ h6
  obtain ⟨a', da, ha'⟩ := M.split ha
  obtain ⟨b', db, hb'⟩ := M.split hb
  refine ⟨a', b', da, db, fun hj => h ?_⟩
  rcases ha' with ⟨a₁, a2, a3, a4⟩ | ⟨a1, rfl, a3⟩ <;> rcases hb' with ⟨b₁, b2, b3, b4⟩ | ⟨b1, rfl, b3⟩
  · exact (a3.trans (M.back a2 b2 (a4.symm.trans (hj.trans b4)))).trans b3.symm
  · exact a3.trans (mix b3 a2 (hj.symm.trans a4)).symm
  · exact (mix a3 b2 (hj.trans b4)).trans b3.symm
  · obtain ⟨u, h1, h2, h3⟩ := a3 _ hj
    rw [M.inj b1 h3 h2]; exact h1

end Motion
end CriticalFK.P2053
