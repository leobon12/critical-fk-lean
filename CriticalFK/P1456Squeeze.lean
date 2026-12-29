import CriticalFK.P1456Order
import CriticalFK.P1456Finite

/-! P1456: the area of the disk which is left at a decided cut converges. Finitely many children carry nearly the whole
limit area; each of them is on a fixed side of the cut. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1456
open S08 I01 P1153 P1311

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem unit_nonneg (P : ℝ) : 0 ≤ pairAreaUnit P := by unfold pairAreaUnit; positivity

/-- Area of a number of flags. -/
def ar (P : ℝ) (N : ℕ) : ℝ := pairAreaUnit P * N / 2

theorem ar_nonneg (P : ℝ) (N : ℕ) : 0 ≤ ar P N :=
  div_nonneg (mul_nonneg (unit_nonneg P) (Nat.cast_nonneg _)) zero_le_two

theorem ar_mono (P : ℝ) {N N' : ℕ} (h : N ≤ N') : ar P N ≤ ar P N' := by
  unfold ar
  have h1 : (N : ℝ) ≤ N' := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_left h1 (unit_nonneg P)
  linarith

theorem ar_add (P : ℝ) (N N' : ℕ) : ar P (N + N') = ar P N + ar P N' := by unfold ar; push_cast; ring

theorem ar_sum {ι : Type} (P : ℝ) (F : Finset ι) (N : ι → ℕ) : ar P (∑ i ∈ F, N i) = ∑ i ∈ F, ar P (N i) := by
  unfold ar; push_cast; rw [Finset.mul_sum, Finset.sum_div]

/-- Flags of a primary caller. -/
def cf (x : PalmSample) (a : S12.Address) : ℕ := ((finiteCaller x a).map fun c => nf (x := x) (range c.disk.dart)).getD 0

theorem cf_some {x : PalmSample} {a : S12.Address} {c} (h : finiteCaller x a = some c) :
    cf x a = nf (x := x) (range c.disk.dart) := by simp [cf, h]

/-- The area of a node is the limit of the finite areas. -/
theorem caller_limit (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    (hx : ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) a = some c → P872.Exact c.disk)
    (hfin : areaAt (p.limit ω).tree a ≠ ⊤) :
    Tendsto (fun j => ar (p.scale j) (cf (p.finite j ω) a)) atTop (𝓝 (areaAt (p.limit ω).tree a).toReal) := by
  obtain ⟨h1, h2⟩ := P873.node_limit hv (g.node a)
  have hc : Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.1 := by fun_prop
  have e : areaAt (p.limit ω).tree a = v.2.2.2.2.2.1 := by simp [areaAt, hv]
  rw [e] at hfin ⊢
  refine ((ENNReal.tendsto_toReal hfin).comp ((hc.tendsto v).comp h1)).congr' ?_
  filter_upwards [h2, hx] with j ⟨c, hc⟩ hx
  rw [cf_some hc, nf_disk (hx c hc) (P505.finiteCaller_injective _ _ hc)]
  simp only [Function.comp, finitePrimary, hc, Sum.elim_inr, id]
  change (ENNReal.ofReal (pairAreaUnit (p.scale j) * (S03.diskVolume c.disk.filling.2 : ℝ))).toReal = _
  rw [ENNReal.toReal_ofReal (mul_nonneg (unit_nonneg _) (Nat.cast_nonneg _))]
  unfold ar; push_cast; ring

/-- One child with a positive area: a designated step. -/
theorem child_step (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {i : ℕ} {w}
    (hi : (p.limit ω).tree (P873.child a i) = .inr w) :
    ∃ (s : ℕ → ℕ) (τ : ℝ≥0), Track p ω a v τ s ∧ ∀ᶠ j in atTop, ∃ e c, (requestTrace (p.finite j ω) a)[s j]? = some e ∧
      finiteCaller (p.finite j ω) a = some c ∧ 0 < e.child.filling.1 ∧
      finiteCaller (p.finite j ω) (P873.child a i) = some (detachedCaller (p.finite j ω).2.1 c e) := by
  obtain ⟨f, κ, r, η, hκ, -, h⟩ := g.req a i (P873.node_limit hi (g.node _)).2.frequently
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  let s : ℕ → ℕ := fun j => ((jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]?).getD 0
  have hs : ∀ᶠ j in atTop, (jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]? = some (s j) :=
    h.mono fun j ⟨_, s', e, c, h1, _⟩ => by simp [s, h1]
  obtain ⟨τ, hτ⟩ := track_of g hv hκ hs
  refine ⟨s, τ, hτ, ?_⟩
  filter_upwards [h, hs, g.ring a κ hκ', g.scale.eventually_gt_atTop 0] with j ⟨_, s', e, c, h1, h2, h3, h4⟩ h5 h6 hP
  cases h1.symm.trans h5
  refine ⟨e, c, h2, h3, ?_, h4⟩
  have htr : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, h3]
  have hem := List.mem_of_getElem? h2
  have q1 := (child_size (x := (p.finite j ω).2.1) (c := c) (htr ▸ hem) (mul_pos hκ' hP).le (h6 e hem)).2
  have q2 := (P873.jumpIndices_kind h1 h2).1
  have q3 : (0 : ℝ) < e.child.filling.1 := by linarith
  exact_mod_cast q3

/-- Two numbers cannot have the same step. -/
theorem steps_ne {x : PalmSample} {a : S12.Address} {i i' s : ℕ} {e c e' c'} (hne : i ≠ i')
    (h1 : (requestTrace x a)[s]? = some e) (h2 : finiteCaller x a = some c) (h3 : 0 < e.child.filling.1)
    (h4 : finiteCaller x (P873.child a i) = some (detachedCaller x.2.1 c e))
    (h1' : (requestTrace x a)[s]? = some e') (h2' : finiteCaller x a = some c')
    (h4' : finiteCaller x (P873.child a i') = some (detachedCaller x.2.1 c' e')) : False := by
  cases h1.symm.trans h1'
  cases h2.symm.trans h2'
  exact hne (P873.child_unique h4 h4' (by rw [P505.detachedCaller_disk]; exact h3))

/-- A sequence with eventual bounds at each distance converges. -/
theorem tendsto_of_bounds {f : ℕ → ℝ} (h : ∀ δ : ℝ, 0 < δ → ∃ lo hi, hi - lo ≤ δ ∧ ∀ᶠ j in atTop, lo ≤ f j ∧ f j ≤ hi) :
    ∃ w, Tendsto f atTop (𝓝 w) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨lo, hi, h1, h2⟩ := h (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  refine ⟨N, fun m hm n hn => ?_⟩
  have h3 := hN m hm
  have h4 := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- **The area which is left at a decided cut converges.** -/
theorem left_limit (g : Good p ω) (hC : Conserves (p.limit ω).tree) {n a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {l : ℕ → ℕ} (hl : Decided p ω a v l) :
    ∃ w, Tendsto (fun j => ar (p.scale j) (nf (P872.St (p.finite j ω) n (l j)))) atTop (𝓝 w) := by
  have hcall : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c := (P873.node_limit hv (g.node a)).2
  have hx : ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) a = some c → P872.Exact c.disk := by
    filter_upwards [hf] with j hj c hc
    exact P872.exact_mosaic (hj.trans hc)
  -- the areas of the children
  set t := (p.limit ω).tree with ht
  obtain ⟨hA, hsum⟩ := hC a
  set α : ℕ → ℝ := fun i => (areaAt t (P873.child a i)).toReal with hα
  have hα0 : ∀ i, 0 ≤ α i := fun i => ENNReal.toReal_nonneg
  have hs : HasSum α (areaAt t a).toReal := by
    rw [hsum, ENNReal.tsum_toReal_eq fun i => (hC _).1]; exact ENNReal.hasSum_toReal (hsum ▸ hA)
  have hpos : ∀ i, 0 < α i → ∃ w, t (P873.child a i) = .inr w := fun i hi => by
    cases hw : t (P873.child a i) with
    | inr w => exact ⟨w, rfl⟩
    | inl u => simp [hα, areaAt, hw] at hi
  -- a fixed step for each child
  have hstep : ∀ i, ∃ s : ℕ → ℕ, 0 < α i → ((∀ᶠ j in atTop, s j < l j) ∨ (∀ᶠ j in atTop, l j ≤ s j)) ∧
      ∀ᶠ j in atTop, ∃ e c, (requestTrace (p.finite j ω) a)[s j]? = some e ∧
      finiteCaller (p.finite j ω) a = some c ∧ 0 < e.child.filling.1 ∧
      finiteCaller (p.finite j ω) (P873.child a i) = some (detachedCaller (p.finite j ω).2.1 c e) := fun i => by
    by_cases hi : 0 < α i
    · obtain ⟨w, hw⟩ := hpos i hi
      obtain ⟨s, τ, h1, h2⟩ := child_step g hv hw
      exact ⟨s, fun _ => ⟨hl τ s h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose s hs' using hstep
  -- limits of the finite areas of the children
  have hkid : ∀ i, 0 < α i → Tendsto (fun j => ar (p.scale j) (cf (p.finite j ω) (P873.child a i))) atTop (𝓝 (α i)) := by
    intro i hi
    obtain ⟨w, hw⟩ := hpos i hi
    refine caller_limit g hw ?_ (hC _).1
    filter_upwards [(hs' i hi).2, hx] with j ⟨e, c, h1, h2, _, h4⟩ hx c' hc'
    cases h4.symm.trans hc'
    rw [P505.detachedCaller_disk]
    refine (P872.exact_after (hx c h2) ?_).1
    have := List.mem_of_getElem? h1
    simpa [requestTrace, h2] using this
  have hroot := caller_limit g hv hx hA
  refine tendsto_of_bounds fun δ hδ => ?_
  obtain ⟨F₀, hF₀⟩ := (hs.eventually_const_lt (show (areaAt t a).toReal - δ / 2 < (areaAt t a).toReal by linarith)).exists
  set F := F₀.filter fun i => 0 < α i with hF
  have hFpos : ∀ i ∈ F, 0 < α i := fun i hi => (Finset.mem_filter.1 hi).2
  have hsF : ∑ i ∈ F, α i = ∑ i ∈ F₀, α i := by
    rw [hF, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact le_antisymm (hα0 i) (not_lt.1 h)
  set F₁ := F.filter fun i => ∀ᶠ j in atTop, s i j < l j with hF₁
  set F₂ := F.filter fun i => ¬ ∀ᶠ j in atTop, s i j < l j with hF₂
  have h12 : ∑ i ∈ F₁, α i + ∑ i ∈ F₂, α i = ∑ i ∈ F, α i := Finset.sum_filter_add_sum_filter_not _ _ _
  have e1 : F₁ ⊆ F := Finset.filter_subset _ _
  have e2 : F₂ ⊆ F := Finset.filter_subset _ _
  have b1 : ∀ᶠ j in atTop, ∀ i ∈ F₁, s i j < l j :=
    (eventually_all_finset F₁).2 fun i hi => (Finset.mem_filter.1 hi).2
  have b2 : ∀ᶠ j in atTop, ∀ i ∈ F₂, l j ≤ s i j := (eventually_all_finset F₂).2 fun i hi =>
    ((hs' i (hFpos i (e2 hi))).1).resolve_left (Finset.mem_filter.1 hi).2
  have b3 : ∀ᶠ j in atTop, ∀ i ∈ F, ∃ e c, (requestTrace (p.finite j ω) a)[s i j]? = some e ∧
      finiteCaller (p.finite j ω) a = some c ∧ 0 < e.child.filling.1 ∧
      finiteCaller (p.finite j ω) (P873.child a i) = some (detachedCaller (p.finite j ω).2.1 c e) :=
    (eventually_all_finset F).2 fun i hi => (hs' i (hFpos i hi)).2
  -- the two bounds at one size
  have key : ∀ᶠ j in atTop,
      ∑ i ∈ F₂, ar (p.scale j) (cf (p.finite j ω) (P873.child a i)) ≤ ar (p.scale j) (nf (P872.St (p.finite j ω) n (l j))) ∧
      ar (p.scale j) (nf (P872.St (p.finite j ω) n (l j))) + ∑ i ∈ F₁, ar (p.scale j) (cf (p.finite j ω) (P873.child a i)) ≤
        ar (p.scale j) (cf (p.finite j ω) a) := by
    filter_upwards [b1, b2, b3, hcall, hf] with j b1 b2 b3 ⟨c, hc⟩ hj
    have hm : mosaicCaller (p.finite j ω) n = some c := hj.trans hc
    let C : ℕ → EmbeddedDisk (ST1.representative (p.finite j ω).2.1.1.1) := fun i =>
      ((finiteCaller (p.finite j ω) (P873.child a i)).map fun d => d.disk).getD c.disk
    have hC : ∀ i ∈ F, ∃ e, (mosaicTrace (p.finite j ω) n)[s i j]? = some e ∧ e.child = C i := fun i hi => by
      obtain ⟨e, c', q1, -, -, q4⟩ := b3 i hi
      exact ⟨e, by rw [trace_same hj]; exact q1, by simp [C, q4, P505.detachedCaller_disk]⟩
    have hne : ∀ i ∈ F, ∀ i' ∈ F, i ≠ i' → s i j ≠ s i' j := fun i hi i' hi' h he => by
      obtain ⟨e, c1, q1, q2, q3, q4⟩ := b3 i hi
      obtain ⟨e', c1', r1, r2, -, r4⟩ := b3 i' hi'
      exact steps_ne h q1 q2 q3 q4 (he ▸ r1) r2 r4
    have hcf : ∀ i ∈ F, cf (p.finite j ω) (P873.child a i) = nf (x := p.finite j ω) (range (C i).dart) := fun i hi => by
      obtain ⟨e, c', -, -, -, q4⟩ := b3 i hi
      have hCi : C i = (detachedCaller (p.finite j ω).2.1 c' e).disk := by simp only [C, q4, Option.map_some, Option.getD_some]
      rw [cf_some q4, hCi]
    constructor
    · rw [← ar_sum, Finset.sum_congr rfl fun i hi => hcf i (e2 hi)]
      exact ar_mono _ ((children_bounds hm F₂ (fun i => s i j) C (fun i hi => hC i (e2 hi))
        (fun i hi i' hi' => hne i (e2 hi) i' (e2 hi')) (l j)).1 b2)
    · rw [← ar_sum, Finset.sum_congr rfl fun i hi => hcf i (e1 hi), ← ar_add, cf_some hc]
      exact ar_mono _ ((children_bounds hm F₁ (fun i => s i j) C (fun i hi => hC i (e1 hi))
        (fun i hi i' hi' => hne i (e1 hi) i' (e1 hi')) (l j)).2 b1)
  have l1 : Tendsto (fun j => ∑ i ∈ F₁, ar (p.scale j) (cf (p.finite j ω) (P873.child a i))) atTop (𝓝 (∑ i ∈ F₁, α i)) :=
    tendsto_finsetSum _ fun i hi => hkid i (hFpos i (e1 hi))
  have l2 : Tendsto (fun j => ∑ i ∈ F₂, ar (p.scale j) (cf (p.finite j ω) (P873.child a i))) atTop (𝓝 (∑ i ∈ F₂, α i)) :=
    tendsto_finsetSum _ fun i hi => hkid i (hFpos i (e2 hi))
  refine ⟨∑ i ∈ F₂, α i - δ / 8, (areaAt t a).toReal - ∑ i ∈ F₁, α i + δ / 8, by linarith, ?_⟩
  filter_upwards [key, l2.eventually_const_lt (show ∑ i ∈ F₂, α i - δ / 8 < ∑ i ∈ F₂, α i by linarith),
    (hroot.sub l1).eventually_lt_const (show (areaAt t a).toReal - ∑ i ∈ F₁, α i <
      (areaAt t a).toReal - ∑ i ∈ F₁, α i + δ / 8 by linarith)] with j ⟨k1, k2⟩ k3 k4
  constructor <;> linarith

end CriticalFK.P1456
