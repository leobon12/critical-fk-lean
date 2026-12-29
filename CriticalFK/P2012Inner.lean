import CriticalFK.P2012Outer

/-! P2012, the limit sets: the near pieces, the labels of the two inner cuts near the tip, and the arc of the gate lie in ONE connected compact set
which does not meet the far set (`Field.inner`). The near pieces and the arc are joined round the pinches (`Setting.joined`). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2012
open S07 S09

/-- The pieces of the near times. -/
def JN (X : S48.StepData) (s₁ s₂ : ℝ≥0) : Set ℕ := {j | ∃ c a, Pc X j c a ∧ s₁ ≤ c.time ∧ c.time ≤ s₂}

/-- The labels at the position `p` from the height `z - 3 k` to the tip. -/
def band (X : S48.StepData) (z : Side → ℝ) (k : ℝ) (a : Side) (p : ℝ) : Set ℂ :=
  (fun h => S09.B X.branch a p h) '' Icc (z a - 3 * k) (ht X.branch a p)

variable {X : S48.StepData} {t₁ t₂ s₁ s₂ : ℝ≥0} {lo hi n₁ n₂ z : Side → ℝ} {k Δ : ℝ} {P : Option (Side × Bool)} {g₀ g₁ m : ℝ}
  (F : Field X.branch t₁ t₂ s₁ s₂ lo hi n₁ n₂ z k Δ P g₀ g₁) (G : Gates X.branch P g₀ g₁)
include F

theorem Field.near_in (a : Side) {r : ℝ} (h : r ∈ Icc (n₁ a) (n₂ a)) : r ∈ Icc 0 (en X.branch a) := (F.near_vis h).1

theorem Field.near_rim : ∀ j ∈ JN X s₁ s₂, ∃ c a, Pc X j c a ∧ Icc (bef X.branch a c.time) (aft X.branch a c.time) ⊆ Icc (n₁ a) (n₂ a) := by
  rintro j ⟨c, a, hc, h1, h2⟩
  have hl := hc.2.jump.2.1
  have e1 := (F.near_iff (a := a) (t := c.time) (p := bef X.branch a c.time) ⟨hl, .inl rfl⟩).2 ⟨h1, h2⟩
  have e2 := (F.near_iff (a := a) (t := c.time) (p := aft X.branch a c.time) ⟨hl, .inr rfl⟩).2 ⟨h1, h2⟩
  exact ⟨c, a, hc, Icc_subset_Icc e1.1 e2.2⟩

/-- The labels of a band are seen from the near window. -/
theorem Field.band_vis {a : Side} {p h : ℝ} (hp : p ∈ Icc (n₁ a) (n₂ a)) (hh : h ∈ Icc (z a - 3 * k) (ht X.branch a p)) :
    ∃ r, S09.B X.branch a p h = branchPoint X.branch a r ∧ Vis X.branch n₁ n₂ z k a r := by
  have hb := F.lab
  have hpi := F.near_in a hp
  have r1 := F.k_pos
  have r2 := F.room
  have r3 := F.high a
  have r4 := abs_le.1 (F.osc a p hp)
  obtain ⟨r, hr⟩ := P183.choices_nonempty hb a hpi.1 hpi.2 (by linarith [hh.1]) hh.2
  refine ⟨r, (P183.point_eq_B hb a hr).symm, ⟨hr.1, hr.2.1.trans hpi.2⟩, ?_, p, hp, fun x hx => ?_⟩
  · rw [show ht X.branch a r = h from hr.2.2.2.1, abs_le]
    constructor <;> linarith [hh.1, hh.2]
  · rw [min_eq_left hr.2.1, max_eq_right hr.2.1] at hx
    rw [show ht X.branch a r = h from hr.2.2.2.1]
    exact hr.2.2.2.2 x hx

theorem Field.band_ok {a : Side} {p : ℝ} (hp : p ∈ Icc (n₁ a) (n₂ a)) : IsCompact (band X z k a p) ∧ IsPreconnected (band X z k a p) ∧
    branchPoint X.branch a p ∈ band X z k a p := by
  have hb := F.lab
  have hpi := F.near_in a hp
  have r1 := F.k_pos
  have r2 := F.room
  have r3 := F.high a
  have r4 := abs_le.1 (F.osc a p hp)
  have hc : ContinuousOn (fun h => S09.B X.branch a p h) (Icc 0 (ht X.branch a p)) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact (P183.continuous_prefix hb a).comp
      (f := fun x : Icc 0 (ht X.branch a p) => (⟨(p, x.1), hpi.1, hpi.2, x.2.1, x.2.2⟩ : BranchPrefixDomain X.branch a)) (by fun_prop)
  have hs : Icc (z a - 3 * k) (ht X.branch a p) ⊆ Icc 0 (ht X.branch a p) := Icc_subset_Icc (by linarith) le_rfl
  exact ⟨isCompact_Icc.image_of_continuousOn (hc.mono hs), isPreconnected_Icc.image _ (hc.mono hs),
    ⟨ht X.branch a p, ⟨by linarith, le_rfl⟩, (P183.point_eq_B hb a (r := p) ⟨hpi.1, le_rfl, hpi.2, rfl, fun s hs => by rw [le_antisymm hs.2 hs.1]⟩).symm⟩⟩

/-- The near pieces with the four bands: compact, connected, seen from the near window. -/
theorem Field.core (hg : S48.StepGeometry X) (hR : Rims X) : ∃ K, IsCompact K ∧ IsConnected K ∧
    mix X (fun a => Icc (n₁ a) (n₂ a)) (JN X s₁ s₂) ⊆ K ∧ (∀ a, band X z k a (n₁ a) ⊆ K ∧ band X z k a (n₂ a) ⊆ K) ∧
    K ⊆ mix X (fun a => {r | Vis X.branch n₁ n₂ z k a r}) (JN X s₁ s₂) := by
  have hb := F.lab
  set K₀ := mix X (fun a => Icc (n₁ a) (n₂ a)) (JN X s₁ s₂) with hK₀
  have hn : ∀ a, n₁ a ∈ Icc (n₁ a) (n₂ a) ∧ n₂ a ∈ Icc (n₁ a) (n₂ a) := fun a => ⟨⟨le_rfl, F.n_le a⟩, F.n_le a, le_rfl⟩
  have hJ : ∀ j ∈ JN X s₁ s₂, ∃ c a, Pc X j c a ∧ bef X.branch a c.time ∈ Icc (n₁ a) (n₂ a) := fun j hj => by
    obtain ⟨c, a, h1, h2⟩ := F.near_rim j hj
    exact ⟨c, a, h1, h2 ⟨le_rfl, P183.before_le_after _ _ _⟩⟩
  have tp : ∀ a, Tip X.branch s₁ a (n₁ a) := fun a => ⟨lt_of_le_of_lt (by exact_mod_cast F.le) F.live, .inl (F.first a).1⟩
  have c0 : IsCompact K₀ := mix_compact hg (fun a => isClosed_Icc) (fun a r hr => F.near_in a hr) hJ hR
  have seg : ∀ a, IsPreconnected (branchPoint X.branch a '' Icc (n₁ a) (n₂ a)) := fun a =>
    isPreconnected_Icc.image _ ((pt_cont hb a).mono fun r hr => F.near_in a hr)
  have c1 : IsConnected K₀ := by
    refine mix_conn hg hJ hR ⟨⟨_, mem_iUnion.2 ⟨.left, mem_image_of_mem _ (hn .left).1⟩⟩,
      isPreconnected_of_forall (X.branch.exploration.geometry.trunk s₁) ?_⟩
    intro y hy
    obtain ⟨a, hy⟩ := mem_iUnion.1 hy
    exact ⟨_, subset_iUnion (fun a => branchPoint X.branch a '' Icc (n₁ a) (n₂ a)) a, tip_pt hb (tp a) ▸ mem_image_of_mem _ (hn a).1, hy, seg a⟩
  have m0 : ∀ a, ∀ p ∈ Icc (n₁ a) (n₂ a), branchPoint X.branch a p ∈ K₀ := fun a p hp => .inl (mem_iUnion.2 ⟨a, mem_image_of_mem _ hp⟩)
  have hBv : ∀ a, ∀ p ∈ Icc (n₁ a) (n₂ a), band X z k a p ⊆ mix X (fun a => {r | Vis X.branch n₁ n₂ z k a r}) (JN X s₁ s₂) := by
    rintro a p hp _ ⟨h, hh, rfl⟩
    obtain ⟨r, e, hr⟩ := F.band_vis hp hh
    dsimp only
    rw [e]; exact .inl (mem_iUnion.2 ⟨a, mem_image_of_mem _ hr⟩)
  set K := K₀ ∪ ⋃ a, (band X z k a (n₁ a) ∪ band X z k a (n₂ a)) with hK
  refine ⟨K, c0.union (isCompact_iUnion fun a => (F.band_ok (hn a).1).1.union (F.band_ok (hn a).2).1), ?_, subset_union_left,
    fun a => ⟨?_, ?_⟩, union_subset ?_ (iUnion_subset fun a => union_subset (hBv a _ (hn a).1) (hBv a _ (hn a).2))⟩
  · obtain ⟨x₀, hx₀⟩ := c1.nonempty
    refine ⟨⟨x₀, .inl hx₀⟩, isPreconnected_of_forall x₀ ?_⟩
    have one : ∀ a, ∀ p ∈ Icc (n₁ a) (n₂ a), band X z k a p ⊆ K → ∀ y ∈ band X z k a p, ∃ t ⊆ K, x₀ ∈ t ∧ y ∈ t ∧ IsPreconnected t :=
      fun a p hp hs y hy => ⟨K₀ ∪ band X z k a p, union_subset subset_union_left hs, .inl hx₀, .inr hy,
        c1.isPreconnected.union _ (m0 a p hp) (F.band_ok hp).2.2 (F.band_ok hp).2.1⟩
    rintro y (hy | hy)
    · exact ⟨K₀, subset_union_left, hx₀, hy, c1.isPreconnected⟩
    · obtain ⟨a, hy | hy⟩ := mem_iUnion.1 hy
      · exact one a _ (hn a).1 ((subset_union_left.trans (subset_iUnion (fun a => band X z k a (n₁ a) ∪ band X z k a (n₂ a)) a)).trans subset_union_right) y hy
      · exact one a _ (hn a).2 ((subset_union_right.trans (subset_iUnion (fun a => band X z k a (n₁ a) ∪ band X z k a (n₂ a)) a)).trans subset_union_right) y hy
  · exact (subset_union_left.trans (subset_iUnion (fun a => band X z k a (n₁ a) ∪ band X z k a (n₂ a)) a)).trans subset_union_right
  · exact (subset_union_right.trans (subset_iUnion (fun a => band X z k a (n₁ a) ∪ band X z k a (n₂ a)) a)).trans subset_union_right
  · exact union_subset_union_left _ (iUnion_mono fun a => image_mono fun r hr => F.near_vis hr)

include G

/-- The arc of the gate is compact and connected and contains the label. -/
theorem Field.arc_ok {a : Side} {b : Bool} (hP : P = some (a, b)) {l : ℝ} (hl : 0 ≤ l) :
    IsCompact (branchPoint X.branch a '' {r | Arc X.branch z P g₀ g₁ l a r}) ∧ IsPreconnected (branchPoint X.branch a '' {r | Arc X.branch z P g₀ g₁ l a r}) ∧
      ∃ r, Arc X.branch z P g₀ g₁ l a r ∧ ht X.branch a r = z a := by
  have hb := F.lab
  obtain ⟨m0, m1⟩ := F.gate_mem ⟨b, hP⟩
  have hsub : uIcc g₀ g₁ ⊆ Icc 0 (en X.branch a) := uIcc_subset_Icc m0 m1
  have hc := (ht_cont hb a).mono hsub
  have e : {r | Arc X.branch z P g₀ g₁ l a r} = uIcc g₀ g₁ ∩ ht X.branch a ⁻¹' Icc (z a - l) (z a + l) := by
    ext r
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := abs_le.1 h3
      exact ⟨h2.2, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨hsub h1, ⟨⟨b, hP⟩, h1⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hK : IsCompact {r | Arc X.branch z P g₀ g₁ l a r} := by
    rw [e]; exact isCompact_uIcc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isCompact_uIcc.isClosed isClosed_Icc) inter_subset_left
  have hpc := (pt_cont hb a).mono (show {r | Arc X.branch z P g₀ g₁ l a r} ⊆ _ from fun r hr => hr.1)
  refine ⟨hK.image_of_continuousOn hpc, IsPreconnected.image ?_ _ hpc, ?_⟩
  · rw [e]
    refine OrdConnected.isPreconnected ⟨fun x hx y hy w hw => ?_⟩
    have hwm : w ∈ uIcc g₀ g₁ := ⟨hx.1.1.trans hw.1, hw.2.trans hy.1.2⟩
    refine ⟨hwm, ?_⟩
    cases b
    · have hm := G.up a hP
      obtain ⟨-, k2, -⟩ := F.gate_left a hP
      rw [← uIcc_of_le k2.le] at hm
      exact ⟨hx.2.1.trans (hm hx.1 hwm hw.1), (hm hwm hy.1 hw.2).trans hy.2.2⟩
    · have hm := G.down a hP
      obtain ⟨-, k2, -⟩ := F.gate_right a hP
      rw [← uIcc_of_ge k2.le] at hm
      exact ⟨hy.2.1.trans (hm hwm hy.1 hw.2), (hm hx.1 hwm hw.1).trans hx.2.2⟩
  · have hz : z a ∈ uIcc (ht X.branch a g₀) (ht X.branch a g₁) := by
      have r1 := F.k_pos
      have r2 := F.room
      rw [uIcc_of_le]
      all_goals cases b
      · obtain ⟨-, k2, k3, k4, k5, -⟩ := F.gate_left a hP
        exact ⟨by linarith, by linarith [k5 g₁ ⟨le_rfl, k3⟩]⟩
      · obtain ⟨-, k2, k3, k4, k5, -⟩ := F.gate_right a hP
        exact ⟨by linarith, by linarith [k5 g₁ ⟨k3, le_rfl⟩]⟩
      · obtain ⟨-, k2, k3, k4, k5, -⟩ := F.gate_left a hP
        linarith [k5 g₁ ⟨le_rfl, k3⟩]
      · obtain ⟨-, k2, k3, k4, k5, -⟩ := F.gate_right a hP
        linarith [k5 g₁ ⟨k3, le_rfl⟩]
    obtain ⟨r, hr, e'⟩ := intermediate_value_uIcc hc hz
    exact ⟨r, ⟨hsub hr, ⟨⟨b, hP⟩, hr⟩, by rw [e', sub_self, abs_zero]; exact hl⟩, e'⟩

/-- The label of the gate is a place in the window. -/
theorem Field.link_in {a : Side} {b : Bool} (hP : P = some (a, b)) (base : ∃ r ∈ Icc (n₁ a) (n₂ a), ht X.branch a r = z a) {r : ℝ}
    (hr : Arc X.branch z P g₀ g₁ (4 * k) a r) (e : ht X.branch a r = z a) : ∃ s, lo a < s ∧ s < hi a ∧ Lk X.branch a r s := by
  have hb := F.lab
  have r1 := F.k_pos
  have r2 := F.room
  have w := F.win.bounds hb a
  have l1 := F.lo_lt a
  have l2 := F.lt_hi a
  obtain ⟨q, hq, e'⟩ := base
  have hg := hr.2.1.2
  cases b
  · obtain ⟨k1, k2, k3, k4, k5, -⟩ := F.gate_left a hP
    have hmo := G.up a hP
    rw [uIcc_of_le k2.le] at hg
    have h1 := k5 (lo a) ⟨k3, le_rfl⟩
    obtain ⟨s, hs, e1, e2⟩ := P184.exists_first_hit (f := ht X.branch a) (u := lo a) (w := q) (h := z a) (by linarith [hq.1])
      ((ht_cont hb a).mono (Icc_subset_Icc (by linarith) (by linarith [hq.2]))) (by linarith) e'.le
    have hls : lo a < s := lt_of_le_of_ne hs.1 (by rintro rfl; linarith)
    refine ⟨s, hls, by linarith [hs.2, hq.2], hr.1, ⟨by linarith, by linarith [hs.2, hq.2]⟩, e.trans e1.symm, fun x hx => ?_⟩
    rw [min_eq_left (by linarith [hg.2]), max_eq_right (by linarith [hg.2])] at hx
    rw [e]
    rcases le_total x g₁ with h2 | h2
    · rw [← e]; exact hmo hg ⟨hg.1.trans hx.1, h2⟩ hx.1
    · rcases le_total x (lo a) with h3 | h3
      · linarith [k5 x ⟨h2, h3⟩]
      · exact e2 x ⟨h3, hx.2⟩
  · obtain ⟨k1, k2, k3, k4, k5, -⟩ := F.gate_right a hP
    have hmo := G.down a hP
    rw [uIcc_of_ge k2.le] at hg
    have h1 := k5 (hi a) ⟨le_rfl, k3⟩
    obtain ⟨s, hs, e1, e2⟩ := P183.exists_last_hit (f := ht X.branch a) (w := q) (v := hi a) (h := z a) (by linarith [hq.2])
      ((ht_cont hb a).mono (Icc_subset_Icc (by linarith [hq.1]) (by linarith))) e'.le (by linarith)
    have hls : s < hi a := lt_of_le_of_ne hs.2 (by rintro rfl; linarith)
    refine ⟨s, by linarith [hs.1, hq.1], hls, hr.1, ⟨by linarith [hs.1, hq.1], by linarith⟩, e.trans e1.symm, fun x hx => ?_⟩
    rw [min_eq_right (by linarith [hg.1]), max_eq_left (by linarith [hg.1])] at hx
    rw [e]
    rcases le_total g₁ x with h2 | h2
    · rw [← e]; exact hmo ⟨h2, hx.2.trans hg.2⟩ hg hx.2
    · rcases le_total (hi a) x with h3 | h3
      · linarith [k5 x ⟨h3, h2⟩]
      · exact e2 x ⟨hx.1, h3⟩

/-- The far set is avoided in the sense of `P2012Way`. -/
theorem Field.setting (hg : S48.StepGeometry X) (hR : Rims X) (hm : m ≤ 10 * Δ) :
    Setting X t₁ t₂ lo hi (outer X t₁ t₂ lo hi z P g₀ g₁ m) where
  geo := hg
  win := F.win
  inside a r hr := inside hg hR a hr
  rims := hR
  avoid := by
    have hb := F.lab
    constructor
    · intro a r hr hG hx
      rcases mix_cases hg hR (F.far_rim G hm) hx with ⟨a', s, hs, e⟩ | ⟨j, ⟨c, a', hc, -⟩, h⟩
      · exact hG.off F.win hb F.pol hr hs.1 e
      · exact pt_ball hg hc.1 hr h
    · intro t a p h1 h2 hp hA hx
      have hm' := tip_mem hb hp
      rcases mix_cases hg hR (F.far_rim G hm) hx with ⟨a', s, hs, e⟩ | ⟨j, ⟨c, a', hc, -⟩, h⟩
      · exact F.win.tip_off hb F.pol h1 h2 hp hA hs.1 e
      · exact pt_ball hg hc.1 ⟨by linarith, hm'.2.le⟩ h
    · intro j c hc h1 h2
      refine disjoint_left.2 fun x hx hx' => ?_
      rcases mix_cases hg hR (F.far_rim G hm) hx' with ⟨a', s, hs, rfl⟩ | ⟨i, ⟨c', a', hc', ht', -⟩, h⟩
      · exact pt_ball hg hc hs.1.1 hx
      · by_cases hij : j = i
        · subst hij
          obtain rfl := Option.some.inj (hc.symm.trans hc'.1)
          rcases ht' with h3 | h3
          · exact absurd h1 (not_lt.2 h3)
          · exact absurd h2 (not_lt.2 h3)
        · exact (hg.2.2.2.2.2.2.2.2.2.2.1 j i hij (by rw [hc]; rfl) (by rw [hc'.1]; rfl)).le_bot ⟨hx, h⟩

/-- **The near set of the limit.** -/
theorem Field.inner (hg : S48.StepGeometry X) (hR : Rims X) (base : ∀ a, ∃ r ∈ Icc (n₁ a) (n₂ a), ht X.branch a r = z a) :
    ∃ N, IsCompact N ∧ IsConnected N ∧ N ⊆ Metric.closedBall 0 1 ∧ mix X (fun a => Icc (n₁ a) (n₂ a)) (JN X s₁ s₂) ⊆ N ∧
      (∀ a, band X z k a (n₁ a) ⊆ N ∧ band X z k a (n₂ a) ⊆ N) ∧
      (∀ a r, Arc X.branch z P g₀ g₁ (4 * k) a r → branchPoint X.branch a r ∈ N) ∧
      Disjoint N (outer X t₁ t₂ lo hi z P g₀ g₁ (5 * k)) := by
  have hb := F.lab
  have r1 := F.k_pos
  have r2 := F.room
  have hm : 5 * k ≤ 10 * Δ := by linarith
  set Z := outer X t₁ t₂ lo hi z P g₀ g₁ (5 * k) with hZ
  have hJd : Disjoint (JN X s₁ s₂) (JF X t₁ t₂ P g₀) := by
    refine disjoint_left.2 ?_
    rintro j ⟨c, a, hc, h1, h2⟩ ⟨c', a', hc', h3, -⟩
    obtain rfl := Option.some.inj (hc.1.symm.trans hc'.1)
    have tp : Tip X.branch c.time a (bef X.branch a c.time) := ⟨hc.2.jump.2.1, .inl rfl⟩
    have h4 := (F.near_iff tp).2 ⟨h1, h2⟩
    have h5 := (F.win.tip hb tp).1 ⟨(F.lo_lt a).trans_le h4.1, h4.2.trans_lt (F.lt_hi a)⟩
    rcases h3 with h3 | h3
    · exact absurd h5.1 (not_lt.2 h3)
    · exact absurd h5.2 (not_lt.2 h3)
  -- everything seen or in the arc is off the far set
  have hD : Disjoint (mix X (fun a => {r | Vis X.branch n₁ n₂ z k a r ∨ Arc X.branch z P g₀ g₁ (4 * k) a r}) (JN X s₁ s₂)) Z := by
    refine mix_disjoint hg hR (fun a r hr => hr.elim (·.1) (·.1)) (fun a r hr => hr.1.1) (fun j hj => ?_) (F.far_rim G hm) hJd
      fun a a' r hr s hs => F.clear hr hs (by linarith) (by linarith) (by linarith)
    obtain ⟨c, a, h1, h2⟩ := F.near_rim j hj
    exact ⟨c, a, h1, fun r hr => .inl (F.near_vis (h2 hr))⟩
  have hball : ∀ {A : Side → Set ℝ}, (∀ a, A a ⊆ Icc 0 (en X.branch a)) → mix X A (JN X s₁ s₂) ⊆ Metric.closedBall 0 1 := by
    rintro A hA x (hx | hx)
    · obtain ⟨a, r, hr, rfl⟩ := mem_iUnion.1 hx
      exact inside hg hR a (hA a hr)
    · obtain ⟨j, ⟨c, a, hc, -⟩, u, hu, rfl⟩ := mem_iUnion₂.1 hx
      exact P1491.ext_maps (hg.2.2.2.2.2.2.2.2.2.1 j c hc.1).2.1 hu
  obtain ⟨K, c1, c2, c3, c4, c5⟩ := F.core hg hR
  have c6 : K ⊆ mix X (fun a => {r | Vis X.branch n₁ n₂ z k a r ∨ Arc X.branch z P g₀ g₁ (4 * k) a r}) (JN X s₁ s₂) :=
    c5.trans (union_subset_union_left _ (iUnion_mono fun a => image_mono fun r hr => .inl hr))
  have c7 : K ⊆ Metric.closedBall 0 1 := c5.trans (hball fun a r hr => hr.1)
  rcases hPc : P with _ | ⟨a, b⟩
  · refine ⟨K, c1, c2, c7, c3, c4, ?_, hD.mono_left c6⟩
    rintro a r ⟨-, ⟨⟨b, h⟩, -⟩, -⟩
    exact absurd h (by simp)
  rw [← hPc]
  obtain ⟨a1, a2, r, a3, a4⟩ := F.arc_ok G hPc (l := 4 * k) (by linarith)
  have a5 : branchPoint X.branch a '' {r | Arc X.branch z P g₀ g₁ (4 * k) a r} ⊆
      mix X (fun a => {r | Vis X.branch n₁ n₂ z k a r ∨ Arc X.branch z P g₀ g₁ (4 * k) a r}) (JN X s₁ s₂) := by
    rintro _ ⟨r, hr, rfl⟩
    exact .inl (mem_iUnion.2 ⟨a, mem_image_of_mem _ (.inr hr)⟩)
  obtain ⟨s, q1, q2, q3⟩ := F.link_in G hPc (base a) a3 a4
  have hn1 : n₁ a ∈ Icc (n₁ a) (n₂ a) := ⟨le_rfl, F.n_le a⟩
  have p1 : branchPoint X.branch a (n₁ a) ∈ K := c3 (.inl (mem_iUnion.2 ⟨a, mem_image_of_mem _ hn1⟩))
  have p2 : branchPoint X.branch a r ∈ branchPoint X.branch a '' {r | Arc X.branch z P g₀ g₁ (4 * k) a r} := mem_image_of_mem _ a3
  have S := F.setting G hg hR hm
  have hcon := S.joined (F.lo_lt a) (hn1.2.trans_lt (F.lt_hi a)) q1 q2 (disjoint_left.1 hD (c6 p1)) (by
    rw [← q3.pt hb]; exact disjoint_left.1 hD (a5 p2))
  rw [← q3.pt hb] at hcon
  obtain ⟨Q, o1, o2, o3, o4, o5⟩ := compact_join (F.outer_compact G hg hR hm).isClosed hcon
  refine ⟨K ∪ Q ∪ branchPoint X.branch a '' {r | Arc X.branch z P g₀ g₁ (4 * k) a r}, (c1.union o2).union a1, ?_, ?_,
    c3.trans (subset_union_left.trans subset_union_left), fun b => ⟨(c4 b).1.trans (subset_union_left.trans subset_union_left),
      (c4 b).2.trans (subset_union_left.trans subset_union_left)⟩, ?_, ?_⟩
  · exact IsConnected.union ⟨_, .inr o5, p2⟩ (IsConnected.union ⟨_, p1, o4⟩ c2 o3) ⟨⟨_, p2⟩, a2⟩
  · exact union_subset (union_subset c7 fun x hx => (o1 hx).1) (a5.trans (hball fun a r hr => hr.elim (·.1) (·.1)))
  · rintro a' r' h
    obtain ⟨⟨b', h'⟩, -⟩ := h.2.1
    obtain rfl : a' = a := congrArg Prod.fst (Option.some.inj (h'.symm.trans hPc))
    exact .inr (mem_image_of_mem _ h)
  · exact ((hD.mono_left c6).sup_left (disjoint_left.2 fun x hx => (o1 hx).2)).sup_left (hD.mono_left a5)

/-- The arc within `8 k` of the label is off the far set. -/
theorem Field.arc_off (hg : S48.StepGeometry X) (hR : Rims X) {a : Side} {r : ℝ} (hr : Arc X.branch z P g₀ g₁ (8 * k) a r) :
    branchPoint X.branch a r ∉ outer X t₁ t₂ lo hi z P g₀ g₁ (Δ - k) := by
  intro hx
  have r1 := F.k_pos
  have r2 := F.room
  rcases mix_cases hg hR (F.far_rim G (by linarith)) hx with ⟨a', s, hs, e⟩ | ⟨j, ⟨c, a', hc, -⟩, h⟩
  · exact F.clear (.inr hr) hs (by linarith) (by linarith) (by linarith) e
  · exact pt_ball hg hc.1 hr.1 h

end CriticalFK.P2012
