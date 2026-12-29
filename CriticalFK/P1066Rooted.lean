import CriticalFK.P1066Children
import CriticalFK.P1066Baire
import CriticalFK.P801Roots

/-! Small common cells are a deterministic consequence of the ROOTED data:
exhaustion at each root, the trees on root-avoiding sides, and STAR in both
orders with one integer shift. No probability is used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1066
open S10 P801

/-- For generic `z`, every occurring side at `z` which avoids the root starts
a branch. This is a statement about one countable family of open sides. -/
theorem residual_branch {p : Bool} {a : ST3.Sphere} {h : PlaneField}
    {S : WallSystem} (hS : ValidSystem p S) (hr : RootedSphereHierarchy a h S) :
    ∀ᶠ z in residual ST3.Sphere, ∀ W s, Occurs S W → a ∉ W.side s → z ∈ W.side s →
      Nonempty (P1082.Branch h S z) := by
  have key : ∀ n s, ∀ᶠ z in residual ST3.Sphere, ∀ W, S n = some W →
      a ∉ W.side s → z ∈ W.side s → Nonempty (P1082.Branch h S z) := by
    intro n s
    by_cases hW : ∃ W, S n = some W ∧ a ∉ W.side s
    · obtain ⟨W, hn, ha⟩ := hW
      obtain ⟨D, hD, _, hsign⟩ := hr.2 W ⟨n, hn⟩ s ha
      obtain ⟨G, hG, _, hd, hB⟩ := dense_treeBranches D (by
        intro b hb
        obtain ⟨i, hi, he⟩ := (hsign b hb 1 (Or.inl rfl)).nonempty
        exact ⟨i, hi, by simpa only [one_mul] using he⟩)
      have hmem : G ∪ (closure (D.tree.domain []))ᶜ ∈ residual ST3.Sphere :=
        residual_of_dense_Gδ (hG.union isClosed_closure.isOpen_compl.isGδ) (dense_ext hd)
      filter_upwards [hmem] with z hz V hV _ hzV
      obtain rfl : W = V := Option.some.inj (hn.symm.trans hV)
      have hzG : z ∈ G := hz.resolve_right fun h => h (subset_closure (hD.1.symm ▸ hzV))
      obtain ⟨A⟩ := hB z hzG
      exact P1082.physical_branch treeChildren hS ⟨n, hn⟩ hD A
    · exact Eventually.of_forall fun z W hW' ha _ => (hW ⟨W, hW', ha⟩).elim
  have hall := (eventually_countable_forall.2 fun n => key n Side.left).and
    (eventually_countable_forall.2 fun n => key n Side.right)
  filter_upwards [hall] with z hz W s hW ha hzW
  obtain ⟨n, hn⟩ := hW
  cases s
  · exact hz.1 n W hn ha hzW
  · exact hz.2 n W hn ha hzW

/-- Certified side means of a valid system lie in one coset of `2λ ℤ`. -/
theorem sideMean_lattice {p : Bool} {h k : PlaneField} {S T : WallSystem}
    (hS : ValidSystem p S) (hT : ValidSystem p T) {W V : S10.Wall}
    (hW : Occurs S W) (hV : Occurs T V)
    (hh : IsActualLevel h W (actualLevel h W)) (hk : IsActualLevel k V (actualLevel k V))
    (s t : Side) (j : ℤ) :
    ∃ n : ℤ, realSideMean h W s - (realSideMean k V t - (j : ℝ) * commonPeriod) =
      (n : ℝ) * (2 * heightGap) := by
  obtain ⟨e, he⟩ := hh.1
  obtain ⟨f, hf⟩ := hk.1
  have hpar : W.level % 2 = V.level % 2 := (hS.1 W hW).2.1.trans (hT.1 V hV).2.1.symm
  obtain ⟨m, hm⟩ : ∃ m : ℤ, W.level - V.level = 2 * m := ⟨(W.level - V.level) / 2, by omega⟩
  have hm' : (W.level : ℝ) = V.level + 2 * m := by
    have : W.level = V.level + 2 * m := by omega
    exact_mod_cast this
  have hs : ∃ q : ℤ, s.sign - t.sign = 2 * (q : ℝ) := by
    have h1 : ∀ r : Side, r.sign = 1 ∨ r.sign = -1 := by
      intro r
      cases r <;> simp [Side.sign]
    rcases h1 s with hs | hs <;> rcases h1 t with ht | ht <;> rw [hs, ht]
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  obtain ⟨q, hq⟩ := hs
  refine ⟨m + q + 2 * e - 2 * f + 2 * j, ?_⟩
  simp only [realSideMean, sideHeight]
  rw [he, hf]
  simp only [integerHeight, commonPeriod]
  rw [hm']
  push_cast
  linear_combination heightGap * hq

theorem gap_of_ne {q w : ℝ} (hm : ∃ n : ℤ, q - w = (n : ℝ) * (2 * heightGap))
    (hne : q ≠ w) : 2 * heightGap ≤ |q - w| := by
  obtain ⟨n, hn⟩ := hm
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.1 (by simpa using hn))
  have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  rw [hn, abs_mul, abs_of_pos (mul_pos two_pos heightGap_pos)]
  nlinarith [heightGap_pos]

theorem branch_antitone {h : PlaneField} {S : WallSystem} {z : ST3.Sphere}
    (A : P1082.Branch h S z) : Antitone fun n => (A.wall n).side (A.side n) :=
  antitone_nat_of_succ_le A.nested

/-- Two root-avoiding tails at one point have an arbitrarily small common cell. -/
theorem rooted_branch_common {p : Bool} {a b : ST3.Sphere} {h k : PlaneField}
    {S T : WallSystem} {j : ℤ} (hS : ValidSystem p S) (hT : ValidSystem p T)
    (hs : RootedSphereHierarchy a h S) (ht : RootedSphereHierarchy b k T)
    (hc : RootedComparison a b h k S T ((j : ℝ) * commonPeriod))
    (hd : RootedComparison b a k h T S (-((j : ℝ) * commonPeriod)))
    {z : ST3.Sphere} (hza : z ≠ a) (hzb : z ≠ b)
    (A : P1082.Branch h S z) (B : P1082.Branch k T z) {ε : ℝ} (hε : 0 < ε) :
    ∃ W V s t, Occurs S W ∧ Occurs T V ∧ W.side s = V.side t ∧
      z ∈ W.side s ∧ W.side s ⊆ Metric.ball z ε := by
  obtain ⟨m, hm⟩ := A.small (dist z a) (dist_pos.2 hza)
  obtain ⟨n, hn⟩ := B.small (dist z b) (dist_pos.2 hzb)
  let U := fun i => (A.wall (m + i)).side (A.side (m + i))
  let V := fun i => (B.wall (n + i)).side (B.side (n + i))
  let d : ℝ := (j : ℝ) * commonPeriod
  let u := fun i => realSideMean h (A.wall (m + i)) (A.side (m + i))
  let v := fun i => realSideMean k (B.wall (n + i)) (B.side (n + i)) - d
  have hUa : ∀ i, a ∉ U i := fun i ha => by
    have := hm (branch_antitone A (Nat.le_add_right m i) ha)
    rw [Metric.mem_ball, dist_comm] at this
    exact lt_irrefl _ this
  have hVb : ∀ i, b ∉ V i := fun i hb => by
    have := hn (branch_antitone B (Nat.le_add_right n i) hb)
    rw [Metric.mem_ball, dist_comm] at this
    exact lt_irrefl _ this
  have hlat : ∀ i l, ∃ q : ℤ, u i - v l = (q : ℝ) * (2 * heightGap) := fun i l =>
    sideMean_lattice hS hT (A.occurs _) (B.occurs _) (hs.1 _ (A.occurs _))
      (ht.1 _ (B.occurs _)) _ _ j
  have hAB : ∀ i l, U i ⊆ V l → u i ≠ v l → U i ⊆ V (l + 1) := by
    intro i l hsub hne
    obtain ⟨X, t, hX, h1, h2⟩ := hc.1 _ _ _ _ (A.occurs (m + i)) (B.occurs (n + l))
      (hUa i) (hVb l) hsub (gap_of_ne (hlat i l) hne)
    change U i ⊆ (B.wall (n + l + 1)).side (B.side (n + l + 1))
    rw [← B.next (n + l) X t hX (h1 (A.mem _)) h2]
    exact h1
  have hBA : ∀ i l, V l ⊆ U i → v l ≠ u i → V l ⊆ U (i + 1) := by
    intro i l hsub hne
    have hg := gap_of_ne (hlat i l) hne.symm
    have he : realSideMean k (B.wall (n + l)) (B.side (n + l)) -
        (realSideMean h (A.wall (m + i)) (A.side (m + i)) - -d) = -(u i - v l) := by
      simp only [u, v]; ring
    obtain ⟨X, t, hX, h1, h2⟩ := hd.1 _ _ _ _ (B.occurs (n + l)) (A.occurs (m + i))
      (hVb l) (hUa i) hsub (by rw [he, abs_neg]; exact hg)
    change V l ⊆ (A.wall (m + i + 1)).side (A.side (m + i + 1))
    rw [← A.next (m + i) X t hX (h1 (B.mem _)) h2]
    exact h1
  have hUm : Antitone U := fun x y hxy => branch_antitone A (Nat.add_le_add_left hxy m)
  have hVm : Antitone V := fun x y hxy => branch_antitone B (Nat.add_le_add_left hxy n)
  have hUs : ∀ δ > 0, ∃ i, U i ⊆ Metric.ball z δ := fun δ hδ => by
    obtain ⟨i, hi⟩ := A.small δ hδ
    exact ⟨i, (branch_antitone A (Nat.le_add_left i m)).trans hi⟩
  have hVs : ∀ δ > 0, ∃ i, V i ⊆ Metric.ball z δ := fun δ hδ => by
    obtain ⟨i, hi⟩ := B.small δ hδ
    exact ⟨i, (branch_antitone B (Nat.le_add_left i n)).trans hi⟩
  obtain ⟨x, hx⟩ := hUs ε hε
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1
    (P209.sides (hS.1 _ (A.occurs (m + x))).1 (A.side (m + x))).openA z (A.mem _)
  obtain ⟨r, hr⟩ := hVs δ hδ
  obtain ⟨η, hη, hηV⟩ := Metric.isOpen_iff.1
    (P209.sides (hT.1 _ (B.occurs (n + r))).1 (B.side (n + r))).openA z (B.mem _)
  obtain ⟨y, hy⟩ := hUs η hη
  have hUV : U (x + y) ⊆ V r := (hUm (Nat.le_add_left y x)).trans (hy.trans hηV)
  obtain ⟨i, hi, l, _, hil⟩ := P1014.chain_common (W := U) (Q := V) (w := u) (q := v)
    (fun i => A.nested (m + i)) (fun i => B.nested (n + i))
    (fun i => A.step (m + i)) (fun i he => B.step (n + i) (sub_left_injective he))
    hAB hBA (fun g q hq => by
      obtain ⟨i, hi⟩ := A.nonperiodic (m + g) q hq
      refine ⟨i, ?_⟩
      simpa only [u, ← Nat.add_assoc] using hi) y x r hUV (hr.trans hδU)
  exact ⟨A.wall (m + i), B.wall (n + l), A.side (m + i), B.side (n + l),
    A.occurs _, B.occurs _, hil, A.mem _, (hUm hi).trans hx⟩

/-- **Deterministic common cells for two rooted systems.** The roots may differ. -/
theorem smallCommonCells_of_rooted {p : Bool} {a b : ST3.Sphere} {h k : PlaneField}
    {S T : WallSystem} {j : ℤ} (hS : ValidSystem p S) (hT : ValidSystem p T)
    (ea : RootExhaustion a S) (eb : RootExhaustion b T)
    (hs : RootedSphereHierarchy a h S) (ht : RootedSphereHierarchy b k T)
    (hc : RootedComparison a b h k S T ((j : ℝ) * commonPeriod))
    (hd : RootedComparison b a k h T S (-((j : ℝ) * commonPeriod))) :
    SmallCommonCells univ S T := by
  have hoff (c : ST3.Sphere) : ({c}ᶜ : Set ST3.Sphere) ∈ residual ST3.Sphere := by
    have : (𝓝[≠] c).NeBot := by
      induction c using OnePoint.rec with
      | infty => exact OnePoint.nhdsNE_infty_neBot
      | coe c => exact OnePoint.nhdsNE_coe_neBot c
    exact residual_of_dense_Gδ isOpen_compl_singleton.isGδ (dense_compl_singleton c)
  have hgood : {z : ST3.Sphere | z ≠ a ∧ z ≠ b ∧ Nonempty (P1082.Branch h S z) ∧
      Nonempty (P1082.Branch k T z)} ∈ residual ST3.Sphere := by
    filter_upwards [hoff a, hoff b, residual_branch hS hs, residual_branch hT ht]
      with z hza hzb hA hB
    obtain ⟨W, s, hW, haW, hzW⟩ := ea {z} isCompact_singleton (Ne.symm hza)
    obtain ⟨V, t, hV, hbV, hzV⟩ := eb {z} isCompact_singleton (Ne.symm hzb)
    exact ⟨hza, hzb, hA W s hW haW (hzW rfl), hB V t hV hbV (hzV rfl)⟩
  obtain ⟨Z, hZ, hZc, hZd⟩ := (dense_of_mem_residual hgood).exists_countable_dense_subset
  refine ⟨Z, hZc, hZd, fun z hz ε hε => ?_⟩
  obtain ⟨hza, hzb, ⟨A⟩, ⟨B⟩⟩ := hZ hz.1
  obtain ⟨W, V, s, t, hW, hV, he, hzW, hsub⟩ :=
    rooted_branch_common hS hT hs ht hc hd hza hzb A B hε
  exact ⟨W, V, s, t, hW, hV, he, hzW, fun x hx => ⟨hsub hx, mem_univ _⟩⟩

end CriticalFK.P1066
