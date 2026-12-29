import CriticalFK.P873Repair
import CriticalFK.P873Schedule
import CriticalFK.P873Supply
import CriticalFK.P913Disjoint
import CriticalFK.P874Keys

/-! P873: `NodeCuts` from `P872.CutsStabilize`. A wanted child is detached before a time below
the lifetime by a step above a fixed cutoff; if the cuts reach further and hide only
smaller steps, this step is one of the designated jumps. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01
open P872 (Cut CutsGood InteriorSeeds StepChart CutsStabilize)

theorem descendCaller_append {k : ℕ} (x : FiniteSample k) : ∀ (l : List ℕ) (c) (i : ℕ),
    descendCaller x c (l ++ [i]) =
      (descendCaller x c l).bind fun d => (callerChildren x d)[i]?
  | [], c, i => by
    simp only [List.nil_append, descendCaller, Option.bind_some]
    cases (callerChildren x c)[i]? <;> rfl
  | m :: l, c, i => by
    simp only [List.cons_append, descendCaller, Option.bind_assoc]
    exact Option.bind_congr fun d _ => descendCaller_append x l d i

theorem finiteCaller_child (x : PalmSample) (a : S12.Address) (i : ℕ) :
    finiteCaller x (child a i) =
      (finiteCaller x a).bind fun d => (callerChildren x.2.1 d)[i]? := by
  unfold child
  rcases a with - | ⟨m, l⟩
  · simp only [if_true, finiteCaller, Bind.bind, Option.bind_assoc]
    refine Option.bind_congr fun pair _ => ?_
    exact descendCaller_append x.2.1 [] _ i
  · rw [if_neg (List.cons_ne_nil m l)]
    simp only [finiteCaller, Bind.bind, Option.bind_assoc]
    refine Option.bind_congr fun pair _ => ?_
    rcases m with - | m
    · exact descendCaller_append x.2.1 l _ i
    · exact descendCaller_append x.2.1 (m :: l) _ i

/-- Two child numbers of one disk with a boundary are equal. -/
theorem child_unique {x : PalmSample} {a : S12.Address} {i i' : ℕ} {d}
    (h : finiteCaller x (child a i) = some d) (h' : finiteCaller x (child a i') = some d)
    (hd : 0 < d.disk.filling.1) : i = i' := by
  rw [finiteCaller_child] at h h'
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c', hc', h'⟩ := Option.bind_eq_some_iff.mp h'
  cases hc.symm.trans hc'
  by_contra hne
  exact P874.key_ne_of_disjoint hd (P913.children_apart hne h h') rfl

theorem child_eq_append (a : S12.Address) (i : ℕ) : ∃ i', child a i = a ++ [i'] ∧ a ++ [i'] ≠ [0] := by
  unfold child
  split_ifs with h
  · exact ⟨i + 1, by simp [h], by simp [h]⟩
  · refine ⟨i, rfl, fun hh => ?_⟩
    have := congrArg List.length hh
    simp only [List.length_append, List.length_singleton] at this
    exact h (List.length_eq_zero_iff.mp (by omega))

theorem requestJump_some {x : PalmSample} {a : S12.Address} {P : ℝ} {κ : ℚ} {f : Bool} {r s : ℕ} {e}
    (h : requestJump x a P κ f r = some (s, e)) :
    (jumpIndices x a P κ f)[r]? = some s ∧ (requestTrace x a)[s]? = some e := by
  unfold requestJump at h
  obtain ⟨i, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', h2, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨h1, h2⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- What is used about a wanted child number `i` of `a`. -/
def Early (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (i : ℕ) (t ε : ℝ) : Prop :=
  0 < ε ∧ (∀ v, (p.limit ω).tree a = .inr v → ENNReal.ofReal t < v.2.2.2.2.1) ∧
  ∀ᶠ j in atTop, ∃ (s : ℕ) (e : _) (c : _), (requestTrace (p.finite j ω) a)[s]? = some e ∧
    ε * p.scale j < stepSize e.step ∧ (s : ℝ) ≤ t * F05.peelingTime (p.scale j) ∧
    finiteCaller (p.finite j ω) a = some c ∧
    finiteCaller (p.finite j ω) (child a i) = some (detachedCaller (p.finite j ω).2.1 c e)

theorem early_ae {p : PrimaryData Ω} (h : PrimaryRequests p) :
    ∀ᵐ ω ∂p.law, ∀ a i, Present p ω (child a i) → ∃ t ε, Early p ω a i t ε := by
  filter_upwards [h] with ω h a i hi
  obtain ⟨i', h1, h2⟩ := child_eq_append a i
  unfold Present at hi
  rw [h1] at hi
  obtain ⟨f, ε, ε', r, r', t, η, k1, -, -, k2, k3⟩ := h a i' h2 hi
  refine ⟨t, ε, by exact_mod_cast k1, k2, k3.mono ?_⟩
  rintro j ⟨-, s, e, c, k4, -, -, k5, k6, k7⟩
  obtain ⟨q1, q2⟩ := requestJump_some k4
  exact ⟨s, e, c, q2, (jumpIndices_kind q1 q2).1, k5, k6, h1 ▸ k7⟩

/-- A finite set of wanted children: one time and one size for all. -/
theorem early_all {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    (h : ∀ i, Present p ω (child a i) → ∃ t ε, Early p ω a i t ε) (I : Finset ℕ) {t s : ℝ}
    (ht : 0 < t) (htv : ENNReal.ofReal t < v.2.2.2.2.1) (hs : 0 < s) :
    ∃ t' s', t ≤ t' ∧ ENNReal.ofReal t' < v.2.2.2.2.1 ∧ 0 < s' ∧ s' ≤ s ∧
      ∀ i ∈ I, Present p ω (child a i) → ∃ t₁ ε₁, t₁ ≤ t' ∧ s' ≤ ε₁ ∧ Early p ω a i t₁ ε₁ := by
  induction I using Finset.induction_on with
  | empty => exact ⟨t, s, le_rfl, htv, hs, le_rfl, by simp⟩
  | insert i I _ ih =>
    obtain ⟨t', s', h1, h2, h3, h4, h5⟩ := ih
    by_cases hi : Present p ω (child a i)
    · obtain ⟨t₁, ε₁, he⟩ := h i hi
      refine ⟨max t' t₁, min s' ε₁, h1.trans (le_max_left _ _), ?_, lt_min h3 he.1,
        (min_le_left _ _).trans h4, fun k hk hp => ?_⟩
      · rcases le_total t' t₁ with h | h
        · rw [max_eq_right h]; exact he.2.1 v hv
        · rw [max_eq_left h]; exact h2
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · exact ⟨t₁, ε₁, le_max_right _ _, min_le_right _ _, he⟩
        · obtain ⟨t₂, ε₂, g1, g2, g3⟩ := h5 k hk hp
          exact ⟨t₂, ε₂, g1.trans (le_max_left _ _), (min_le_left _ _).trans g2, g3⟩
    · refine ⟨t', s', h1, h2, h3, h4, fun k hk hp => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact absurd hp hi
      · exact h5 k hk hp

/-- **`NodeCuts` from `CutsStabilize`.** -/
theorem nodeCuts_of {p : PrimaryData Ω} {ω : Ω} (H : Sample p ω)
    (hE : ∀ a i, Present p ω (child a i) → ∃ t ε, Early p ω a i t ε)
    (hC : ∀ a v, (p.limit ω).tree a = .inr v → ∀ t s : ℝ, 0 < t →
      ENNReal.ofReal t < v.2.2.2.2.1 → 0 < s → CutsStabilize p ω a t s)
    {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) (I : Finset ℕ) {t s : ℝ} (ht : 0 < t)
    (htv : ENNReal.ofReal t < v.2.2.2.2.1) (hs : 0 < s) :
    ∃ κ κ' cuts kid B, NodeCuts p ω a t s I κ κ' cuts kid B := by
  obtain ⟨t', s', h1, h2, h3, h4, h5⟩ := early_all hv (hE a) I ht htv hs
  obtain ⟨κ, q, cuts, kid, B, hκ, hκs, hq, hB, hlast, htimes, hgood, hev⟩ :=
    hC a v hv t' s' (ht.trans_le h1) h2 h3
  have hT : Tendsto (fun j => F05.peelingTime (p.scale j)) atTop atTop :=
    peelingTime_atTop.comp H.scale
  have hpres : ∀ m f r, cuts[m]? = some (Cut.jump f r) → Present p ω (child a (kid m)) := by
    intro m f r hm
    rcases hx : (p.limit ω).tree (child a (kid m)) with ⟨⟩ | w
    · obtain ⟨j, hj, -, hj'⟩ := ((P872.present_ae (H.node (child a (kid m)))).1 hx |>.and hev).exists
      obtain ⟨i, e, c, -, -, -, h⟩ := hj' m f r hm
      rw [hj] at h
      cases h
    · exact ⟨w, hx⟩
  refine ⟨κ, q, cuts, kid, B, ?_⟩
  refine
    { pos := ⟨hκ, hκs.trans h4, hq, hB⟩
      last := ?_
      times := htimes
      good := fun u hu => ?_
      same := hev.mono fun j hj e he => (hj.1 e he).1
      kids := fun m f r hm => ⟨hpres m f r hm, ?_⟩
      wanted := fun i hi hp => ?_
      rings := hev.mono fun j hj e he => (hj.1 e he).2 }
  · obtain ⟨lo, hi, hl, hlo⟩ := hlast
    exact ⟨lo, hi, hl, h1.trans_lt hlo⟩
  · filter_upwards [hgood u hu, hT.eventually_ge_atTop 0] with j ⟨b, e, g1, g2, g3⟩ hT0
    refine ⟨b, e, g1, g2, fun n c hc => ?_⟩
    obtain ⟨g4, g5, g6, g7⟩ := g3 n c hc
    exact ⟨g4, g5, g6.trans (mul_le_mul_of_nonneg_right h4 hT0), g7⟩
  · filter_upwards [hev, H.alive (hpres m f r hm)] with j ⟨_, hj⟩ ⟨d, hd, hd0⟩
    obtain ⟨i, e, c, g1, g2, g3, g4⟩ := hj m f r hm
    refine ⟨i, e, c, g1, g2, g3, g4, ?_⟩
    rw [g4, Option.some.injEq] at hd
    rw [← hd, P505.detachedCaller_disk] at hd0
    exact hd0
  · -- one late size decides
    obtain ⟨t₁, ε₁, g1, g2, -, -, g3⟩ := h5 i hi hp
    obtain ⟨lo, hi', hl, hlo⟩ := hlast
    have hu : InteriorSeeds (fun _ => 1 / 2) := fun _ => by norm_num
    obtain ⟨j, ⟨b, e, e0, -, hbe⟩, ⟨-, hj⟩, ⟨s₀, ev, c, k1, k2, k3, k4, k5⟩, ⟨d, hd, hd0⟩, hT1, hT2⟩ :=
      ((hgood _ hu).and (hev.and (g3.and ((H.alive hp).and
        ((hT.eventually_ge_atTop (1 / (lo - t'))).and (hT.eventually_gt_atTop 0)))))).exists
    have hne : cuts ≠ [] := by rintro rfl; simp at hl
    have hlen : 0 < cuts.length := List.length_pos_of_ne_nil hne
    have hl' : cuts[cuts.length - 1]? = some (.time lo hi') := by
      rw [← List.getLast?_eq_getElem?]; exact hl
    -- the step comes before the last cut
    have hsN : s₀ < e cuts.length := by
      have hst := (hbe _ _ hl').1
      rw [show cuts.length - 1 + 1 = cuts.length by omega] at hst
      simp only [P872.Cut.steps, Option.some.injEq, Prod.mk.injEq] at hst
      have hlt := (htimes _ (List.mem_of_getElem? hl') lo hi' rfl).2
      have hlt' : (lo:ℝ) < hi' := by exact_mod_cast hlt
      have r1 : (lo:ℝ) ≤ mosaicTime ((fun _ => 1 / 2 : Seeds), []) (.mark lo hi' (cuts.length - 1)) := by
        simp only [mosaicTime]
        linarith
      have r2 := Nat.lt_floor_add_one (F05.peelingTime (p.scale j) *
        mosaicTime ((fun _ => 1 / 2 : Seeds), []) (.mark lo hi' (cuts.length - 1)))
      rw [hst.2] at r2
      have r3 := mul_le_mul_of_nonneg_left r1 hT2.le
      have r4 : 1 ≤ F05.peelingTime (p.scale j) * (lo - t') := by
        rwa [div_le_iff₀ (by linarith)] at hT1
      have r5 := mul_le_mul_of_nonneg_right g1 hT2.le
      rw [mul_sub] at r4
      have : (s₀ : ℝ) < e cuts.length := by linarith
      exact_mod_cast this
    obtain ⟨m, hm, m1, m2⟩ := find_interval (g := e) (by rw [e0]; exact Nat.zero_le s₀) hsN
    have hm' := List.getElem?_eq_getElem hm
    obtain ⟨n1, n2, -, n4⟩ := hbe m _ hm'
    rcases Nat.lt_or_ge s₀ (b (m + 1)) with h | h
    · have := n4 s₀ ev m1 h k1
      have h6 : (κ : ℝ) * p.scale j ≤ ε₁ * p.scale j :=
        mul_le_mul_of_nonneg_right (hκs.trans g2) (H.scale0 j).le
      linarith
    · cases hcm : cuts[m] with
      | time lo hi =>
        simp only [hcm, P872.Cut.steps, Option.some.injEq, Prod.mk.injEq] at n1
        omega
      | jump f r =>
        rw [hcm] at hm'
        refine ⟨m, f, r, hm', ?_⟩
        obtain ⟨i₀, ev', c', q1, q2, q3, q4⟩ := hj m f r hm'
        simp only [hcm, P872.Cut.steps, q1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at n1
        obtain rfl : i₀ = s₀ := by omega
        cases k1.symm.trans q2
        cases k4.symm.trans q3
        exact child_unique (q4.trans (k5.symm.trans hd)) hd hd0

end CriticalFK.P873
