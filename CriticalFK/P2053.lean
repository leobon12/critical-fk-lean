import CriticalFK.P2053Walk

/-! P2053: **`P1856.Gap9`**, equal pictures have equal walks. A walk of S which a test reads is carried to S' (`Pairing.walk_push`); every point moves by at most δ, so the
larger buffer accepts it; and what the trace separates in S, the moved trace separates in S', up to δ (`Motion.carry`). -/
noncomputable section
open Set Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P2053
open I01 P1856 P705

/-- An open set contains, with every point off X, a finite point which X does not separate from it. -/
theorem finite_point {X A : Set ST1.Sphere} (hX : IsClosed X) (hA : IsOpen A) {a : ST1.Sphere} (ha : a ∈ A) (h : a ∉ X) :
    ∃ b : ℂ, pt b ∈ A ∧ Joined X a (pt b) := by
  have h1 : IsOpen (A ∩ connectedComponentIn Xᶜ a) := hA.inter hX.isOpen_compl.connectedComponentIn
  obtain ⟨_, h2, b, rfl⟩ := (OnePoint.denseRange_coe (X := ℂ)).inter_open_nonempty _ h1 ⟨a, ha, mem_connectedComponentIn h⟩
  exact ⟨b, h2.1, joined_of h2.2⟩

theorem Joined.refl_of {X : Set ST1.Sphere} {x y : ST1.Sphere} (h : Joined X x y) : y ∉ X := by
  obtain ⟨C, -, -, h1, h2⟩ := h; exact disjoint_left.1 h2 h1

/-- A winding passage stays one after a small motion. -/
theorem encloses_push {δ : ℝ} {N N' : Set ST1.Sphere} {f g : ST1.Sphere → ST1.Sphere} {p : ℝ → ST1.Sphere} (M : Motion δ (p '' Icc 0 1) N N' f g)
    {A B A' B' : Set ST1.Sphere} (hA : IsOpen A) (hB : IsOpen B) (hA' : ∀ x ∈ A, ∀ y, dist y x ≤ δ → y ∈ A') (hB' : ∀ x ∈ B, ∀ y, dist y x ≤ δ → y ∈ B')
    (h : S12.Encloses p A B) : S12.Encloses (fun t => f (p t)) A' B' := by
  obtain ⟨h0, a, ha, b, hb, hc⟩ := h
  have him : (fun t => f (p t)) '' Icc 0 1 = f '' (p '' Icc 0 1) := by rw [image_image]
  refine ⟨congrArg f h0, ?_⟩
  rw [him]
  by_cases haX : a ∈ p '' Icc 0 1
  · exact ⟨f a, hA' a ha _ (M.small a (M.sub haX)), b, hB' b hb _ (by rw [dist_self]; exact M.pos.le), fun c h1 _ => ⟨0, by rw [h1]; exact ⟨a, haX, rfl⟩⟩⟩
  by_cases hbX : b ∈ p '' Icc 0 1
  · exact ⟨a, hA' a ha _ (by rw [dist_self]; exact M.pos.le), f b, hB' b hb _ (M.small b (M.sub hbX)), fun c _ h1 => ⟨1, by rw [h1]; exact ⟨b, hbX, rfl⟩⟩⟩
  obtain ⟨a₁, a2, a3⟩ := finite_point M.closed hA ha haX
  obtain ⟨b₁, b2, b3⟩ := finite_point M.closed hB hb hbX
  obtain ⟨a', b', h1, h2, h3⟩ := M.carry a3.refl_of b3.refl_of fun hj => by
    obtain ⟨c, c0, c1, c2⟩ := ((a3.trans hj).trans b3.symm).path M.closed
    obtain ⟨s, hs⟩ := hc c c0 c1
    exact c2 s hs
  refine ⟨a', hA' _ a2 _ h1, b', hB' _ b2 _ h2, fun c c0 c1 => ?_⟩
  by_contra hcon
  push Not at hcon
  exact h3 (by rw [← c0, ← c1]; exact joined_path c hcon)

theorem region_step {δ a b : ℝ} (h : a + δ ≤ b) (r : RegionCode) : ∀ x ∈ region r a, ∀ y, dist y x ≤ δ → y ∈ region r b := by
  intro x hx y hy
  obtain ⟨v, hv, hx⟩ := mem_iUnion₂.1 hx
  have hx : dist x (rationalCenter v) < v.2.2 + a := hx
  refine mem_iUnion₂.2 ⟨v, hv, ?_⟩
  change dist y (rationalCenter v) < v.2.2 + b
  linarith [dist_triangle y x (rationalCenter v)]

theorem transfer {S S' : Scene} {δ : ℝ} {Z : Set ℂ} {q k k' : ℕ} (hδ : 0 < δ) (h : S.Agree S' δ Z)
    (hZ : ∀ p, ∀ y ∈ (tests q k').confinement, dist p y ≤ 15 * δ → p ∈ pt '' Z) (hk : slack k + 15 * δ ≤ slack k') :
    S'.cost false q k' ≤ S.cost false q k := by
  have hk1 : slack k + δ ≤ slack k' := by linarith
  rw [cost_walk, cost_walk]
  refine le_iInf fun ⟨w, hw, hr⟩ => ?_
  set p : ℝ → ST1.Sphere := fun t => S.real.placement (walkSpherePoint S.real.sample.2.1 w t) with hp
  have hcp : Continuous p := S.real.placement.continuous.comp (P1314.walk_continuous hw)
  have hsub : ∀ x ∈ p '' Icc 0 1, x ∈ (tests q k').confinement := fun x hx => by
    have h1 : x ∈ (tests q k).confinement := by obtain ⟨-, -, -, h2, -⟩ := hr.1; exact h2 hx
    rw [confinement_eq] at h1 ⊢
    exact region_step hk1 _ x h1 x (by rw [dist_self]; exact hδ.le)
  obtain ⟨τ', H⟩ := pairing (X := p '' Icc 0 1) hδ h fun x hx y hy => hZ y x (hsub x hx) hy
  have M := H.motion hδ (isCompact_Icc.image hcp).isClosed ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨hv, he⟩ := H.walk_push hδ h.fine.1 hw fun t ht => ⟨t, ht, rfl⟩
  have he : (fun t => S'.real.placement (walkSpherePoint S'.real.sample.2.1 (Pairing.walk τ' w) t)) = fun t => Pairing.push τ' (p t) := funext he
  refine iInf_le_of_le ⟨Pairing.walk τ' w, hv, ?_⟩ (by simp [Pairing.walk])
  rw [he]
  -- the motion, extended by the identity
  let N := S.real.placement '' P1315.region S.map.1.val (Subtype.val : Close S δ (p '' Icc 0 1) → _)
  let B : ST1.Sphere → ST1.Sphere := fun y => if y ∈ N then Pairing.push τ' y else y
  have hB : ∀ y, dist (B y) y ≤ slack k' - slack k := fun y => by
    refine le_trans ?_ (show δ ≤ _ by linarith)
    by_cases hy : y ∈ N
    · simp only [B, hy, ite_true]; exact M.small y hy
    · simp only [B, hy, ite_false, dist_self]; exact hδ.le
  have hpX : ∀ t, p t ∈ p '' Icc 0 1 := fun t => by
    by_cases h1 : t ≤ 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, congrArg S.real.placement ?_⟩
      simp only [walkSpherePoint, h1, le_refl, or_true, ite_true]
    · by_cases h2 : 1 ≤ t
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, congrArg S.real.placement ?_⟩
        simp only [walkSpherePoint, h1, h2, le_refl, or_false, ite_true, not_le.2 (zero_lt_one' ℝ)]
      · exact ⟨t, ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩, rfl⟩
  have hBp : (fun t => Pairing.push τ' (p t)) = fun t => B (p t) := funext fun t => by
    have h1 : p t ∈ N := M.sub (hpX t)
    simp only [B, h1, ite_true]
  refine ⟨?_, fun r hr' => ?_⟩
  · rw [hBp]; exact accepts_through (P704.fits_near hB (testCode q)) hr.1
  · obtain ⟨n, hn, A, A', h1, h2, rfl⟩ := mem_loopRegions.1 hr'
    exact encloses_push M (P502.region_open A (slack k)) (P502.region_open A' (slack k)) (region_step hk1 A) (region_step hk1 A')
      (hr.2 _ (mem_loopRegions.2 ⟨n, hn, A, A', h1, h2, rfl⟩))

theorem Gap9_of : CriticalFK.P1856.Gap9 :=
  ⟨15, by norm_num, fun _ _ _ _ _ _ _ hδ h hZ hk => transfer hδ h hZ hk⟩

end CriticalFK.P2053
#print axioms CriticalFK.P2053.Gap9_of
