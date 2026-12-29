import CriticalFK.P1995Defs
import CriticalFK.P2036Facts

/-! P2066, part 1: births in the tree of one input in words of the jumps of the limit paths. New fact: at every time before the end at most one side of a limit path jumps (`jump_one`),
since a step changes one side only. Then `Picks` is a rank among jumps (`picks_of`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2066
open S08 I01 P1153 P1374
open P594 (perimOf)
open P2036 (nd jmp TreeFacts)
open P1995 (Picks)

/-- Both sides of a finite path next to a time: before and after one step, or no step. -/
theorem side_pair {x : PalmSample} {c : FanCaller (ST1.representative x.2.1.1.1)} {P : ℝ} (hP : 1 < P) {w : S12.SidePath} {l : ℝ≥0 ≃o ℝ≥0} {K : ℝ≥0} {δ : ℝ}
    (h2 : ∀ t ≤ K, dist (callerPath x.2.1 c P (l t)) (w t) ≤ δ) {τ : ℝ≥0} (hτ : τ ≤ K) (h0 : 0 < τ) :
    ∃ b b' : SideLengths, (b = b' ∨ ∃ e, lengthStep b e = some b') ∧ ∀ s, |(P1311.sd b' s : ℝ) / P - P1311.cd w s τ| ≤ δ ∧
      |(P1311.sd b s : ℝ) / P - Function.leftLim (P1311.cd w s) τ| ≤ δ := by
  have hT := P163.clock_pos hP
  have hval : ∀ (s : Fin 2) {t : ℝ≥0} {n : ℕ}, (n : ℝ) ≤ F05.peelingTime P * t → F05.peelingTime P * t < n + 1 →
      P1311.cd (callerPath x.2.1 c P) s t = (P1311.sd (P661.callerSides x.2.1 c n) s : ℝ) / P := by
    intro s t n h1 h2
    rw [P661.callerPath_eq, P1311.sides_cd hP, P1311.mesh_floor hP, (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, h2⟩]
  have hl : 0 < l τ := by
    have : l 0 < l τ := l.strictMono h0
    exact zero_le.trans_lt this
  have hTl : 0 < F05.peelingTime P * (l τ : ℝ) := mul_pos hT (by exact_mod_cast hl)
  obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, (m : ℝ) < F05.peelingTime P * l τ ∧ F05.peelingTime P * l τ ≤ m + 1 := by
    have h3 := Nat.ceil_pos.2 hTl
    refine ⟨⌈F05.peelingTime P * (l τ : ℝ)⌉₊ - 1, Nat.lt_ceil.1 (by omega), ?_⟩
    have h4 := Nat.le_ceil (F05.peelingTime P * (l τ : ℝ))
    have h5 : ((⌈F05.peelingTime P * (l τ : ℝ)⌉₊ - 1 : ℕ) : ℝ) + 1 = ⌈F05.peelingTime P * (l τ : ℝ)⌉₊ := by
      have : ⌈F05.peelingTime P * (l τ : ℝ)⌉₊ - 1 + 1 = ⌈F05.peelingTime P * (l τ : ℝ)⌉₊ := by omega
      exact_mod_cast this
    linarith
  have left : ∀ s, |(P1311.sd (P661.callerSides x.2.1 c m) s : ℝ) / P - Function.leftLim (P1311.cd w s) τ| ≤ δ := by
    intro s
    have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
    refine le_of_tendsto ((tendsto_const_nhds.sub (P1311.cd_left w s τ)).abs) ?_
    have hc : ContinuousAt (fun u => F05.peelingTime P * (l u : ℝ)) τ :=
      (continuous_const.mul (NNReal.continuous_coe.comp l.continuous)).continuousAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.eventually_const_lt m1), self_mem_nhdsWithin] with u hu hu'
    have hlu : (l u : ℝ) < l τ := by exact_mod_cast l.strictMono hu'
    rw [← hval s (t := l u) (n := m) hu.le ((mul_lt_mul_of_pos_left hlu hT).trans_le m2)]
    exact (P1311.cd_dist _ _ s).trans (h2 u ((le_of_lt hu').trans hτ))
  have right : ∀ {n : ℕ}, (n : ℝ) ≤ F05.peelingTime P * l τ → F05.peelingTime P * l τ < n + 1 → ∀ s,
      |(P1311.sd (P661.callerSides x.2.1 c n) s : ℝ) / P - P1311.cd w s τ| ≤ δ := fun h3 h4 s => by
    rw [← hval s h3 h4]
    exact (P1311.cd_dist _ _ s).trans (h2 τ hτ)
  rcases m2.lt_or_eq with h | h
  · exact ⟨_, _, .inl rfl, fun s => ⟨right m1.le h s, left s⟩⟩
  · refine ⟨P661.callerSides x.2.1 c m, P661.callerSides x.2.1 c (m + 1), ?_, fun s => ⟨right (by push_cast; linarith) (by push_cast; linarith) s, left s⟩⟩
    rcases Nat.lt_or_ge m (callerTrace x.2.1 c).length with h3 | h3
    · exact .inr ⟨_, sides_step x.2.1 c (List.getElem?_eq_getElem h3)⟩
    · exact .inl (sides_end x.2.1 c h3).symm

theorem kid_child (a : S12.Address) (k : ℕ) : P598.kid a k = P873.child a k := P1860.kid_child a k

theorem jmp_zero (w : S12.SidePath) (k : Fin 2) : jmp w k 0 = 0 := by
  unfold jmp
  rw [leftLim_eq_of_isBot (fun _ => zero_le), sub_self]

theorem G_sum (w : S12.SidePath) {τ : ℝ≥0} (h0 : 0 < τ) : G w τ = jmp w 0 τ + jmp w 1 τ := by
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have e := tendsto_nhds_unique (tot_left w τ) ((P1311.cd_left w 0 τ).add (P1311.cd_left w 1 τ))
  have h : tot w τ = P1311.cd w 0 τ + P1311.cd w 1 τ := rfl
  unfold G jmp
  rw [e, h]; ring

section sample
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- **Only one side jumps.** -/
theorem jump_one (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {τ : ℝ≥0} (hτ : τ ≤ top v) :
    jmp (path v) 0 τ = 0 ∨ jmp (path v) 1 τ = 0 := by
  rcases eq_or_ne τ 0 with rfl | h0
  · exact .inl (jmp_zero _ _)
  by_contra hn
  push Not at hn
  obtain ⟨d0, d1⟩ := hn
  have hd : 0 < min |jmp (path v) 0 τ| |jmp (path v) 1 τ| := lt_min (abs_pos.2 d0) (abs_pos.2 d1)
  set d := min |jmp (path v) 0 τ| |jmp (path v) 1 τ|
  obtain ⟨j, ⟨c, l, -, k2, -⟩, hP⟩ := ((P1336.linked g hv (show 0 < d / 4 by positivity)).and (g.scale.eventually_gt_atTop 1)).exists
  obtain ⟨b, b', hb, h⟩ := side_pair hP k2 hτ (pos_iff_ne_zero.2 h0)
  have key : ∀ s, P1311.sd b' s = P1311.sd b s → |jmp (path v) s τ| ≤ d / 4 + d / 4 := fun s e => by
    obtain ⟨h1, h2⟩ := h s
    rw [e, abs_sub_comm] at h1
    exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  have m0 : d ≤ |jmp (path v) 0 τ| := min_le_left _ _
  have m1 : d ≤ |jmp (path v) 1 τ| := min_le_right _ _
  rcases hb with rfl | ⟨e, he⟩
  · linarith [key 0 rfl]
  · obtain ⟨o1, o2⟩ := P1336.other_side he
    cases hs : P1336.sideOf e with
    | left => linarith [key 1 (by simpa [P1311.sd] using o2 hs)]
    | right => linarith [key 0 (by simpa [P1311.sd] using o1 hs)]

/-- The sign of a child is the sign of its jump. -/
theorem sign_of (H : P1587.Fine p ω) (ht : P1159.TreeGood (p.limit ω).tree) {a : S12.Address} {v w : S12.PrimaryNode} {k : ℕ}
    (hv : (p.limit ω).tree a = .inr v) (hw : (p.limit ω).tree (P873.child a k) = .inr w) {τ : ℝ≥0}
    (h0 : G (path v) τ ≠ 0) (hτ : perimOf ((p.limit ω).tree (P873.child a k)) = |G (path v) τ|) : w.2.1 = decide (0 < G (path v) τ) := by
  obtain ⟨I, τ', h1, hI, hk⟩ := P1483.kid_step H.base H.full hv k
  have h2 := P1848.kid_perim H hv hI hk
  obtain rfl : τ' = τ := ht.ties a v hv _ _ h1 (h2.trans hτ)
  obtain ⟨ε₀, h3, h4⟩ := hI
  have hd := abs_pos.2 h0
  obtain ⟨j, ⟨e, c, he, hc, hk⟩, h5, ⟨R, M⟩, hsg⟩ := (hk.and ((h4 _ (min_le_left ε₀ (|G (path v) τ'| / 2))).and
    ((base_ev H.base hv (lt_min h3 (half_pos hd))).and (P1587.signs_ev hw (H.base.node _))))).exists
  have h6 := M.kind (h5 R M) he (by linarith [min_le_right ε₀ (|G (path v) τ'| / 2)])
  rw [← (hsg _ hk).1, ← h6]
  unfold detachedCaller
  cases hs : e.step with
  | bridge s i => dsimp only [isFace]; split_ifs <;> rfl
  | face s runs => rfl

end sample

/-- What is used of one input. -/
structure Facts (v : SurfaceInput) : Prop where
  tree : TreeFacts v
  one : ∀ a (τ : ℝ≥0), (τ : ℝ≥0∞) < life (nd v a) → jmp (path (nd v a)) 0 τ = 0 ∨ jmp (path (nd v a)) 1 τ = 0
  sign : ∀ a k τ, G (path (nd v a)) τ ≠ 0 → perimOf (v.1 (P873.child a k)) = |G (path (nd v a)) τ| → (nd v (P873.child a k)).2.1 = decide (0 < G (path (nd v a)) τ)

theorem top_life {v : S12.PrimaryNode} (hl : life v ≠ ⊤) {τ : ℝ≥0} (h : (τ : ℝ≥0∞) < life v) : τ ≤ top v :=
  P1160.top_of (by rw [← ENNReal.coe_toReal]; exact ENNReal.toReal_mono hl h.le)

theorem facts_of {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} (S : P1860.Fit x ω) : Facts (surfaceInput x ω) := by
  have F := P2036.facts_of S
  exact ⟨F, fun a τ h => jump_one S.sam.fine.base (F.node a) (top_life (F.top a) h),
    fun a k τ h1 h2 => sign_of S.sam.fine S.sam.tree (F.node a) (F.node _) h1 h2⟩

variable {v : SurfaceInput}

namespace Facts
variable (F : Facts v)
include F

theorem node_at (a : S12.Address) : P598.nodeAt v a = some (nd v a) := by
  unfold P598.nodeAt; rw [F.tree.node a]

theorem perim (a : S12.Address) : P598.perimOf (nd v a) = perimOf (v.1 a) := by
  rw [F.tree.node a]; rfl

/-- **Births are jumps**, first half. -/
theorem jump_of {a : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (h : P598.BornAt v a i k τ) :
    G (path (nd v a)) τ ≠ 0 ∧ perimOf (v.1 (P873.child a i)) = |G (path (nd v a)) τ| := by
  obtain ⟨p, c, h1, h2, h3, h4, h5, h6⟩ := h
  rw [kid_child] at h2
  cases Option.some.inj ((F.node_at a).symm.trans h1)
  cases Option.some.inj ((F.node_at _).symm.trans h2)
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h4⟩
  have h7 := tendsto_nhds_unique h6 (P1311.cd_left (path (nd v a)) k τ)
  have hj : jmp (path (nd v a)) k τ = if (nd v (P873.child a i)).2.1 = true then P598.perimOf (nd v (P873.child a i)) else -P598.perimOf (nd v (P873.child a i)) := by
    unfold jmp
    rw [← h7]
    have : P1311.cd (path (nd v a)) k τ = P598.sideOf (nd v a) k τ := rfl
    rw [this]
    split_ifs <;> ring
  have ha : |jmp (path (nd v a)) k τ| = P598.perimOf (nd v (P873.child a i)) := by
    rw [hj]; split_ifs
    · exact abs_of_pos h3
    · rw [abs_neg, abs_of_pos h3]
  have hG : G (path (nd v a)) τ = jmp (path (nd v a)) k τ := by
    have hne : jmp (path (nd v a)) k τ ≠ 0 := abs_pos.1 (ha ▸ h3)
    rw [G_sum _ h4]
    rcases F.one a τ h5 with h | h <;> fin_cases k <;> simp_all
  rw [hG, ha, F.perim]
  exact ⟨abs_pos.1 (ha ▸ h3), rfl⟩

/-- **Births are jumps**, second half. -/
theorem born_of {a : S12.Address} {i : ℕ} {τ : ℝ≥0} (h0 : G (path (nd v a)) τ ≠ 0) (h : perimOf (v.1 (P873.child a i)) = |G (path (nd v a)) τ|) :
    ∃ k, P598.BornAt v a i k τ := by
  have hτ : 0 < τ := pos_iff_ne_zero.2 fun e => h0 (e ▸ G_zero _)
  have hl := F.tree.last a τ h0
  obtain ⟨k, hk⟩ : ∃ k, jmp (path (nd v a)) k τ = G (path (nd v a)) τ := by
    rw [G_sum _ hτ]
    rcases F.one a τ hl with h | h
    · exact ⟨1, by rw [h, zero_add]⟩
    · exact ⟨0, by rw [h, add_zero]⟩
  have hs := F.sign a i τ h0 h
  refine ⟨k, _, _, F.node_at a, by rw [kid_child]; exact F.node_at _, by rw [F.perim, h]; exact abs_pos.2 h0, hτ, hl, ?_⟩
  have e : Function.leftLim (P1311.cd (path (nd v a)) k) τ = P598.sideOf (nd v a) k τ - G (path (nd v a)) τ := by
    rw [← hk]; unfold jmp
    have : P1311.cd (path (nd v a)) k τ = P598.sideOf (nd v a) k τ := rfl
    rw [this]; ring
  suffices e' : P598.sideOf (nd v a) k τ + (if (nd v (P873.child a i)).2.1 = true then -P598.perimOf (nd v (P873.child a i)) else P598.perimOf (nd v (P873.child a i))) =
      Function.leftLim (P1311.cd (path (nd v a)) k) τ by rw [e']; exact P1311.cd_left (path (nd v a)) k τ
  rw [e, F.perim, h, hs]
  by_cases hp : 0 < G (path (nd v a)) τ
  · simp only [hp, decide_true, ite_true, abs_of_pos hp]; ring
  · simp only [hp, decide_false, Bool.false_eq_true, ite_false, abs_of_nonpos (not_lt.1 hp)]; ring

/-- **The rank among the jumps selects the child.** -/
theorem picks_of {a : S12.Address} {τ : ℝ≥0} {n : ℕ} (h0 : G (path (nd v a)) τ ≠ 0) (hn : perimOf (v.1 (P873.child a n)) = |G (path (nd v a)) τ|)
    {cut : ℝ} (h00 : 0 ≤ cut) (hc : cut < |G (path (nd v a)) τ|) {J : Finset ℝ≥0} (hJ : ∀ σ, σ ∈ J ↔ σ ≤ top (nd v a) ∧ cut < |G (path (nd v a)) σ|) :
    Picks v a (decide (0 < G (path (nd v a)) τ)) cut (rk (G (path (nd v a))) J τ) n := by
  set g := G (path (nd v a)) with hg
  have big : ∀ i σ, (∃ k c, P598.BornAt v a i k σ ∧ P598.nodeAt v (P598.kid a i) = some c ∧ c.2.1 = decide (0 < g τ) ∧ cut < P598.perimOf c) ↔
      g σ ≠ 0 ∧ perimOf (v.1 (P873.child a i)) = |g σ| ∧ decide (0 < g σ) = decide (0 < g τ) ∧ cut < |g σ| := by
    intro i σ
    rw [kid_child]
    constructor
    · rintro ⟨k, c, h1, h2, h3, h4⟩
      obtain ⟨h5, h6⟩ := F.jump_of h1
      cases Option.some.inj ((F.node_at _).symm.trans h2)
      exact ⟨h5, h6, (F.sign a i σ h5 h6).symm.trans h3, by rwa [F.perim, h6] at h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨k, hk⟩ := F.born_of h1 h2
      exact ⟨k, _, hk, F.node_at _, (F.sign a i σ h1 h2).trans h3, by rwa [F.perim, h2]⟩
  have hkid : ∀ σ, g σ ≠ 0 → ∃ i, perimOf (v.1 (P873.child a i)) = |g σ| := fun σ h => F.tree.jump a σ h
  refine ⟨τ, (big n τ).2 ⟨h0, hn, rfl, hc⟩, ?_⟩
  simp only [big]
  choose! K hK using hkid
  have hanti : StrictAnti fun k => perimOf (v.1 (P873.child a k)) := strictAnti_nat_of_succ_lt (F.tree.anti a)
  set B := J.filter fun σ => σ < τ ∧ decide (0 < g σ) = decide (0 < g τ) with hB
  have hB' : ∀ σ ∈ B, g σ ≠ 0 ∧ σ < τ ∧ decide (0 < g σ) = decide (0 < g τ) ∧ cut < |g σ| := fun σ hσ => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hσ
    have h4 := ((hJ σ).1 h1).2
    exact ⟨abs_pos.1 (h00.trans_lt h4), h2, h3, h4⟩
  have e : {i' | ∃ τ' < τ, g τ' ≠ 0 ∧ perimOf (v.1 (P873.child a i')) = |g τ'| ∧ decide (0 < g τ') = decide (0 < g τ) ∧ cut < |g τ'|} = K '' (B : Set ℝ≥0) := by
    ext i'
    constructor
    · rintro ⟨σ, h1, h2, h3, h4, h5⟩
      exact ⟨σ, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hJ σ).2 ⟨top_life (F.tree.top a) (F.tree.last a σ h2), h5⟩, h1, h4⟩),
        hanti.injective ((hK σ h2).trans h3.symm)⟩
    · rintro ⟨σ, h1, rfl⟩
      obtain ⟨h2, h3, h4, h5⟩ := hB' σ h1
      exact ⟨σ, h3, h2, hK σ h2, h4, h5⟩
  have inj : InjOn K (B : Set ℝ≥0) := fun σ h1 σ' h2 h => by
    have h3 := (hB' σ h1).1
    exact F.tree.ties a σ σ' h3 (by rw [← hK σ h3, ← hK σ' (hB' σ' h2).1, h])
  rw [e, inj.encard_image, Set.encard_coe_eq_coe_finsetCard]
  rfl

end Facts
end CriticalFK.P2066
