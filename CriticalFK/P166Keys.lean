import CriticalFK.P166Concat

/-! Requests of positive height which share their real fork share their discrete fork,
and requests of vanishing height never join them. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

/-- Convergence of one request; a request whose limit is the target itself may be any
label of vanishing height. -/
def ReqNear (P : ℕ → ℝ) (b : ℕ → SideLengths) (r : ℕ → DiscreteRequest) : RealRequest → Prop
  | none => ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ o, r n = some o →
      o.height < (b n).get o.side ∧ (o.height : ℝ) / P n < ε
  | some (a, u) => ∃ h : ℕ → ℕ, (∀ᶠ n in atTop, r n = some ⟨a, h n⟩ ∧ h n < (b n).get a) ∧
      Tendsto (fun n => (h n : ℝ) / P n) atTop (𝓝 u)

structure TreeConv {k : ℕ} (P : ℕ → ℝ) (b : ℕ → SideLengths) (z : ℝ × ℝ)
    (r : ℕ → Fin k → DiscreteRequest) (q : Fin k → RealRequest) : Prop where
  starts : ConvergingStarts P b z
  valid : ValidRequests z q
  near : ∀ i, ReqNear P b (fun n => r n i) (q i)

/-- Almost sure properties of a parent route. -/
structure GoodParent {k : ℕ} (q : Fin k → RealRequest) (v : S07.CornerPath) : Prop where
  regular : S07.CornerRegular v
  strict : ∀ i a u, q i = some (a, u) → StrictSwallow v (continuumSide a) u

variable {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → PeelingSequence} {v : S07.CornerPath}

lemma key_real {a : Side} {u : ℝ} (h : StrictSwallow v (continuumSide a) u) :
    realForkKey v (some (a, u)) = some (a, swallowingTime v (continuumSide a) u) := by
  simp [realForkKey, h]

lemma key_discrete {b : SideLengths} {w : PeelingSequence} {a : Side} {h i : ℕ} {c : SideLengths}
    {s : Step} (H : forkData b w a h = some (i, c, s)) :
    discreteForkKey b w (some ⟨a, h⟩) = some (a, i) := by
  simp [discreteForkKey, H]

lemma key_discrete' {b : SideLengths} {w : PeelingSequence} {o : Occurrence} {a : Side} {i : ℕ}
    (H : discreteForkKey b w (some o) = some (a, i)) :
    o.side = a ∧ ∃ c s, forkData b w a o.height = some (i, c, s) := by
  simp only [discreteForkKey, Option.map_eq_some_iff] at H
  obtain ⟨⟨i', c, s⟩, h1, h2⟩ := H
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  exact ⟨rfl, c, s, h1⟩

lemma ForkAt.same {b : SideLengths} {w : PeelingSequence} {a a' : Side} {h h' i j j' : ℕ}
    {d d' c c' : SideLengths} (F : ForkAt b w a h i d j c) (F' : ForkAt b w a' h' i d' j' c') :
    d' = d ∧ a' = a ∧ j' = j := by
  have h1 := F.before.symm.trans F'.before
  have h2 := F.letter.symm.trans F'.letter
  simp only [Option.some.injEq, Step.bridge.injEq] at h1 h2
  exact ⟨h1.symm, h2.1.symm, h2.2.symm⟩

/-- Two requests of positive height. -/
lemma Swallows.key_iff {a a' : Side} {h h' : ℕ → ℕ} {u u' : ℝ} {τ τ' : ℝ≥0}
    (S : Swallows P b w v a h u τ) (S' : Swallows P b w v a' h' u' τ') :
    ∀ᶠ n in atTop, (discreteForkKey (b n) (w n) (some ⟨a', h' n⟩) =
      discreteForkKey (b n) (w n) (some ⟨a, h n⟩) ↔ a' = a ∧ τ' = τ) := by
  obtain ⟨i, d, j, c, hF, ht, -, -, hd, hj⟩ := S.exists_fork
  obtain ⟨i', d', j', c', hF', ht', -, -, hd', hj'⟩ := S'.exists_fork
  by_cases hτ : τ' = τ
  · subst hτ
    obtain ⟨H, hH1, hH2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 S.time_lt
    have hH1' : τ' < H := by exact_mod_cast hH1
    obtain ⟨ε, hε, h1⟩ := S.cut_time (hF.mono fun _ h => h.1) ht hd hj hH1' hH2
    obtain ⟨ε', hε', h1'⟩ := S'.cut_time (hF'.mono fun _ h => h.1) ht' hd' hj' hH1' hH2
    filter_upwards [hF, hF', h1, h1', S.marked.1 H hH2 _ (lt_min hε hε')]
      with n F F' g g' ⟨l, l1, l2⟩
    have e1 := g l (fun t ht => (l1 t ht).trans_le (min_le_left _ _))
      (fun t ht => (l2 t ht).trans_le (min_le_left _ _))
    have e2 := g' l (fun t ht => (l1 t ht).trans_le (min_le_right _ _))
      (fun t ht => (l2 t ht).trans_le (min_le_right _ _))
    have e3 : i' n = i n := by
      have := mul_right_cancel₀ (P164.mesh_pos (S.one n)).ne' (e1.symm.trans e2)
      have : i n + 1 = i' n + 1 := by exact_mod_cast this
      omega
    rw [key_discrete F.2, key_discrete F'.2, e3]
    simp
  · have hne : (τ' : ℝ) ≠ τ := fun h => hτ (NNReal.coe_injective h)
    have := (ht'.sub ht).eventually_ne (sub_ne_zero.2 hne)
    filter_upwards [hF, hF', this] with n F F' g
    rw [key_discrete F.2, key_discrete F'.2]
    simp only [Option.some.injEq, Prod.mk.injEq]
    refine and_congr_right fun _ => ⟨fun e => absurd ?_ g, fun e => absurd e hτ⟩
    rw [e, sub_self]

/-- A request of vanishing height does not join a macroscopic fork. -/
lemma Swallows.key_small {a : Side} {h : ℕ → ℕ} {u : ℝ} {τ : ℝ≥0}
    (S : Swallows P b w v a h u τ) {r : ℕ → DiscreteRequest} (hr : ReqNear P b r none) :
    ∀ᶠ n in atTop, discreteForkKey (b n) (w n) (r n) ≠
      discreteForkKey (b n) (w n) (some ⟨a, h n⟩) := by
  obtain ⟨i, d, j, c, hF, ht, -, -, hd, hj⟩ := S.exists_fork
  have hR := S.pos
  have hlim := hd.sub hj
  rw [sub_sub_cancel] at hlim
  filter_upwards [hF, hr _ (half_pos hR), hlim.eventually_const_lt (half_lt_self hR)]
    with n F g1 g2
  rw [key_discrete F.2]
  intro hk
  cases hrn : r n with
  | none => rw [hrn] at hk; simp [discreteForkKey] at hk
  | some o =>
    rw [hrn] at hk
    obtain ⟨-, c', s, hf⟩ := key_discrete' hk
    obtain ⟨d', j', F', -⟩ := fork_spec hf
    obtain ⟨rfl, -, rfl⟩ := F.1.same F'
    have h1 := (g1 o hrn).2
    have h2 := F'.low
    have hP : 0 < P n := by linarith [S.one n]
    rw [← sub_div] at g2
    have h3 := (div_lt_div_iff_of_pos_right hP).1 (h1.trans g2)
    have h4 : ((d n).get a : ℝ) < o.height + j n := by exact_mod_cast (by omega)
    linarith

variable {k : ℕ} {z : ℝ × ℝ} {r : ℕ → Fin k → DiscreteRequest} {q : Fin k → RealRequest}

/-- The data of a macroscopic request. -/
lemma exists_swallows (hc : TreeConv P b z r q) (hm : MarkedPreterminal P b w v)
    (hv : GoodParent q v) {i : Fin k} {a : Side} {u : ℝ} (hi : q i = some (a, u)) :
    ∃ (h : ℕ → ℕ) (τ : ℝ≥0), (∀ᶠ n in atTop, r n i = some ⟨a, h n⟩) ∧ Swallows P b w v a h u τ := by
  have hn := hc.near i
  rw [hi] at hn
  obtain ⟨h, h1, h2⟩ := hn
  have hS := hv.strict i a u hi
  have ht : swallowingTime v (continuumSide a) u = (swallowingTime v (continuumSide a) u).toNNReal :=
    (ENNReal.coe_toNNReal (hS.1.trans_le le_top).ne).symm
  refine ⟨h, _, h1.mono fun _ h => h.1, hc.starts.1, hc.starts.2.1, hm, h2,
    h1.mono fun _ h => h.2, hS, ht, ?_⟩
  have := hv.regular.2.2.2.1 (swallowingTime v (continuumSide a) u).toNNReal (ht ▸ hS.1)
  cases a
  · exact this.1
  · exact this.2

/-- **Discrete and real keys agree in the end.** -/
theorem keys (hc : TreeConv P b z r q) (hm : MarkedPreterminal P b w v)
    (hv : GoodParent q v) {l : Fin k} (hl : (realForkKey v (q l)).isSome) :
    ∀ᶠ n in atTop, (discreteForkKey (b n) (w n) (r n l)).isSome ∧
      ∀ i, (discreteForkKey (b n) (w n) (r n i) = discreteForkKey (b n) (w n) (r n l) ↔
        realForkKey v (q i) = realForkKey v (q l)) := by
  obtain ⟨a, u, hql⟩ : ∃ a u, q l = some (a, u) := by
    cases hq : q l with
    | none => rw [hq] at hl; simp [realForkKey] at hl
    | some x => exact ⟨x.1, x.2, rfl⟩
  obtain ⟨h, τ, hr, S⟩ := exists_swallows hc hm hv hql
  obtain ⟨i0, d, j, c, hF, -⟩ := S.exists_fork
  have hall : ∀ i, ∀ᶠ n in atTop, (discreteForkKey (b n) (w n) (r n i) =
      discreteForkKey (b n) (w n) (r n l) ↔ realForkKey v (q i) = realForkKey v (q l)) := by
    intro i
    cases hq : q i with
    | none =>
      have hn := hc.near i
      rw [hq] at hn
      filter_upwards [S.key_small hn, hr] with n g1 g2
      rw [g2]
      refine ⟨fun e => absurd e g1, fun e => ?_⟩
      rw [← e] at hl; simp [realForkKey] at hl
    | some x =>
      obtain ⟨a', u'⟩ := x
      obtain ⟨h', τ', hr', S'⟩ := exists_swallows hc hm hv hq
      filter_upwards [S.key_iff S', hr, hr'] with n g1 g2 g3
      rw [g2, g3, g1, hql, key_real S.strict, key_real S'.strict, S.time, S'.time]
      simp
  filter_upwards [hF, hr, eventually_all.2 hall] with n F g1 g2
  refine ⟨?_, g2⟩
  rw [g1, key_discrete F.2]; rfl

/-- Leaders of macroscopic requests agree in the end. -/
theorem leaders (hc : TreeConv P b z r q) (hm : MarkedPreterminal P b w v)
    (hv : GoodParent q v) {l : Fin k} (hl : (realForkKey v (q l)).isSome) :
    ∀ᶠ n in atTop, discreteLeader (b n) (w n) (r n) l = realLeader v q l := by
  filter_upwards [keys hc hm hv hl] with n ⟨_, h⟩
  unfold discreteLeader realLeader
  simp only [h]

lemma leader_key (v : S07.CornerPath) (q : Fin k → RealRequest) (i : Fin k) :
    realForkKey v (q (realLeader v q i)) = realForkKey v (q i) := by
  unfold realLeader
  cases h : (List.finRange k).find? (fun j => realForkKey v (q j) = realForkKey v (q i)) with
  | none => rfl
  | some j => simpa using List.find?_some h

lemma leader_congr (v : S07.CornerPath) (q : Fin k → RealRequest) {i j : Fin k}
    (h : realForkKey v (q i) = realForkKey v (q j)) : realLeader v q i = realLeader v q j := by
  have hs : ((List.finRange k).find? (fun x => realForkKey v (q x) = realForkKey v (q j))).isSome := by
    rw [List.find?_isSome]; exact ⟨j, List.mem_finRange j, by simp⟩
  unfold realLeader
  simp only [h]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  rw [hx]; rfl

lemma leader_idem (v : S07.CornerPath) (q : Fin k → RealRequest) (i : Fin k) :
    realLeader v q (realLeader v q i) = realLeader v q i := leader_congr v q (leader_key v q i)

end CriticalFK.P166
