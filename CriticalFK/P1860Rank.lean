import CriticalFK.P1860Visit
import CriticalFK.P1848
import CriticalFK.P1696Rank

/-! P1860, part 5: the child number k of a node is cut off, on the branch of the visit, at the time of the jump of the tree with this rank. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1860
open K13 I01 P1153 P1374
open S07 (sideJump sidePath sideLeft)

/-- A place in a decreasing list is the number of larger entries. -/
theorem rank_eq {ι : Type*} {S : Set ι} {size : ι → ℝ} {f : ℕ → ℝ} (hf : StrictAnti f) (hr : range f = size '' S) (hi : InjOn size S)
    {j : ι} (hj : j ∈ S) {k : ℕ} (hk : {l | l ∈ S ∧ size j < size l}.encard = k) : size j = f k := by
  obtain ⟨m, hm⟩ : size j ∈ range f := hr ▸ mem_image_of_mem size hj
  have h1 : size '' {l | l ∈ S ∧ size j < size l} = f '' Iio m := by
    ext y
    constructor
    · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
      obtain ⟨n, hn⟩ : size l ∈ range f := hr ▸ mem_image_of_mem size h1
      rw [← hn, ← hm] at h2
      exact ⟨n, hf.lt_iff_gt.1 h2, hn⟩
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨l, h1, h2⟩ : f n ∈ size '' S := hr ▸ mem_range_self n
      exact ⟨l, ⟨h1, by rw [h2, ← hm]; exact hf hn⟩, h2⟩
  have h2 := (hi.mono fun l (hl : l ∈ S ∧ _) => hl.1).encard_image (s := {l | l ∈ S ∧ size j < size l})
  rw [h1, hf.injective.encard_image, hk, encard_eq_coe_toFinset_card] at h2
  have h3 : m = k := by simpa using h2
  rw [← hm, h3]

section visit
variable {σ : Slice} {V : Visit} {a : S12.Address} {v : S12.PrimaryNode}

/-- Jumps of the node and of the branch. -/
theorem jump_split (H : V.Shows σ a v) {τ : ℝ≥0} (h0 : 0 < τ) :
    G (path v) τ = sideJump (V.path σ) .left (V.start + τ) + sideJump (V.path σ) .right (V.start + τ) := by
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have h1 : Tendsto (fun t => V.start + t) (𝓝[<] τ) (𝓝[<] (V.start + τ)) :=
    tendsto_nhdsWithin_iff.2 ⟨((show Continuous fun t : ℝ≥0 => V.start + t by fun_prop).tendsto τ).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t ht using add_lt_add_right (show t < τ from ht) _⟩
  have h2 := ((P183.tendsto_sideLeft (V.path σ) .left _).comp h1).add ((P183.tendsto_sideLeft (V.path σ) .right _).comp h1)
  have e : ∀ t, tot (path v) t = V.len σ .left (V.start + t) + V.len σ .right (V.start + t) := fun t =>
    congrArg₂ (· + ·) (H.sides t).1 (H.sides t).2
  have h3 := tendsto_nhds_unique (tot_left (path v) τ) (h2.congr fun t => (e t).symm)
  unfold G
  rw [h3, e]
  unfold sideJump Visit.len
  ring

theorem size_of (H : V.Shows σ a v) (hN : NiceRun (V.branch σ)) {j : ℝ≥0 × S07.Side} (h0 : V.start < j.1) (hj : sideJump (V.path σ) j.2 j.1 ≠ 0) :
    |G (path v) (j.1 - V.start)| = V.size σ j := by
  have e : V.start + (j.1 - V.start) = j.1 := add_tsub_cancel_of_le h0.le
  have := jump_split H (tsub_pos_of_lt h0)
  rw [e] at this
  rw [this]
  unfold Visit.size
  obtain ⟨t, s⟩ := j
  rcases hN.single t with h | h <;> cases s
  · exact absurd h hj
  · change |sideJump (V.path σ) .left t + _| = _; rw [show sideJump (V.path σ) .left t = 0 from h, zero_add]
  · change |_ + sideJump (V.path σ) .right t| = _; rw [show sideJump (V.path σ) .right t = 0 from h, add_zero]
  · exact absurd h hj

/-- The life of the node is what is left of the branch. -/
theorem life_eq (H : V.Shows σ a v) : life v = (V.branch σ).exploration.lifetime - V.start := H.life

/-- **Rank and time.** -/
theorem cut_time (H : V.Shows σ a v) (hN : NiceRun (V.branch σ)) (hlast : ∀ τ, G (path v) τ ≠ 0 → (τ : ℝ≥0∞) < life v)
    (hties : ∀ σ τ, G (path v) σ ≠ 0 → |G (path v) σ| = |G (path v) τ| → σ = τ) {f : ℕ → ℝ} (hf : StrictAnti f)
    (hr : range f = {y | ∃ τ, G (path v) τ ≠ 0 ∧ y = |G (path v) τ|}) {k : ℕ} {j : ℝ≥0 × S07.Side} (hj : V.Cut σ k j)
    {τ : ℝ≥0} (h0 : G (path v) τ ≠ 0) (hτ : |G (path v) τ| = f k) : j.1 = V.start + τ := by
  obtain ⟨h1, h2, h3⟩ := hj
  have hs : ∀ l, V.Later σ l → |G (path v) (l.1 - V.start)| = V.size σ l := fun l hl => size_of H hN hl.2 hl.1.2.2
  have hne : ∀ l, V.Later σ l → G (path v) (l.1 - V.start) ≠ 0 := fun l hl h => by
    have := hs l hl
    rw [h, abs_zero] at this
    exact hl.1.2.2 (abs_eq_zero.1 this.symm)
  have hr' : range f = V.size σ '' {l | V.Later σ l} := by
    rw [hr]
    ext y
    constructor
    · rintro ⟨τ, h4, rfl⟩
      have hp : 0 < τ := pos_iff_ne_zero.2 fun h => h4 (h ▸ G_zero _)
      have h5 := jump_split H hp
      obtain ⟨s, h6⟩ : ∃ s, sideJump (V.path σ) s (V.start + τ) ≠ 0 := by
        by_contra h
        push Not at h
        rw [h, h, add_zero] at h5
        exact h4 h5
      have h7 : V.Later σ (V.start + τ, s) := by
        refine ⟨⟨by positivity, ?_, h6⟩, lt_add_of_pos_right _ hp⟩
        have := hlast τ h4
        rw [life_eq H, lt_tsub_iff_left] at this
        exact_mod_cast this
      refine ⟨_, h7, ?_⟩
      rw [← hs _ h7, add_tsub_cancel_left]
    · rintro ⟨l, hl, rfl⟩
      exact ⟨_, hne l hl, (hs l hl).symm⟩
  have hinj : InjOn (V.size σ) {l | V.Later σ l} := by
    intro l hl m hm e
    have e1 : l.1 - V.start = m.1 - V.start := hties _ _ (hne l hl) (by rw [hs l hl, hs m hm, e])
    have e2 : l.1 = m.1 := by rw [← add_tsub_cancel_of_le hl.2.le, e1, add_tsub_cancel_of_le hm.2.le]
    refine Prod.ext e2 ?_
    have h4 := hl.1.2.2
    have h5 := hm.1.2.2
    rw [← e2] at h5
    rcases hN.single l.1 with h | h <;> rcases l with ⟨t, _ | _⟩ <;> rcases m with ⟨t', _ | _⟩ <;>
      first | rfl | exact absurd h h4 | exact absurd h h5
  have h4 := rank_eq hf hr' hinj h1 h2
  rw [← hτ, ← hs j h1] at h4
  rw [← hties _ _ (hne j h1) h4, add_tsub_cancel_of_le h1.2.le]

end visit

section tree
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

theorem perim_limit (H : P1587.Fine p ω) (b : S12.Address) :
    Tendsto (fun j => (P594.diskPerimeter b (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 (P594.perimOf ((p.limit ω).tree b))) := by
  obtain ⟨w, hw⟩ := P1160.present_all H.good b
  rw [← P594.perimeter_eq]
  exact P874.length_limit H.base.scale hw (H.base.node _) (.of_forall fun j d hd => by simp [P594.diskPerimeter, hd])

theorem kids_anti (H : P1587.Fine p ω) (ha : ∀ a b, a ≠ b → P594.perimOf ((p.limit ω).tree a) = P594.perimOf ((p.limit ω).tree b) →
    (a = [] ∧ b = [0]) ∨ (a = [0] ∧ b = [])) (a : S12.Address) : StrictAnti fun k => P594.perimOf ((p.limit ω).tree (P873.child a k)) := by
  refine strictAnti_nat_of_succ_lt fun k => lt_of_le_of_ne ?_ fun h => ?_
  · refine le_of_tendsto_of_tendsto (perim_limit H _) (perim_limit H _) ?_
    filter_upwards [H.full (P873.child a k), H.full (P873.child a (k + 1)), H.base.scale.eventually_gt_atTop 0] with j ⟨d, h1, _⟩ ⟨d', h2, _⟩ hP
    simp only [P594.diskPerimeter, h1, h2]
    rw [P873.finiteCaller_child] at h1 h2
    obtain ⟨c, hc, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨c', hc', h2⟩ := Option.bind_eq_some_iff.1 h2
    cases hc.symm.trans hc'
    exact div_le_div_of_nonneg_right (by exact_mod_cast children_sorted _ c (Nat.le_succ k) h2 h1) hP.le
  · have hne : P873.child a (k + 1) ≠ P873.child a k := fun h => by have := P1696.child_inj h; omega
    rcases ha _ _ hne h with h1 | h1
    · exact (P1696.child_ne a _).1 h1.1
    · exact (P1696.child_ne a _).2 h1.1

theorem last_of (H : P1587.Fine p ω) (hv : (p.limit ω).tree a = .inr v) {τ : ℝ≥0} (h : G (path v) τ ≠ 0) : (τ : ℝ) < (life v).toReal :=
  (P1160.node_good H.good hv).last τ h

theorem kids_range (H : P1587.Fine p ω) (hv : (p.limit ω).tree a = .inr v) :
    range (fun k => P594.perimOf ((p.limit ω).tree (P873.child a k))) = {y | ∃ τ, G (path v) τ ≠ 0 ∧ y = |G (path v) τ|} := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨I, τ, h0, hI, hk⟩ := P1483.kid_step H.base H.full hv k
    exact ⟨τ, h0, (P1848.kid_perim H hv hI hk).symm⟩
  · rintro ⟨τ, h0, rfl⟩
    obtain ⟨I, k, hI, hk⟩ := P1374.jump_kid H.base hv (P1848.le_top_of_life (last_of H hv h0).le) h0
    exact ⟨k, (P1848.kid_perim H hv hI hk).symm⟩

end tree
end CriticalFK.P1860
