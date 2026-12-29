import CriticalFK.P1691Clean
import CriticalFK.P1159Law

/-! P1691: what the disks and seeds of the two sides show converges to the two sides of the limit tree, at one sample. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1691
open I01 S48 P659 P1159 P1160

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- A sample which converges to a good tree. -/
structure Runs (p : PrimaryData Ω) (ω : Ω) : Prop where
  scale : Tendsto p.scale atTop atTop
  weight : ∀ j, palmWeight (p.scale j) (p.finite j ω) ≠ 0
  node : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a))
  good : TreeGood (p.limit ω).tree

/-- What the side s shows at stage j. -/
def seenAt (p : PrimaryData Ω) (ω : Ω) (s : Bool) (j : ℕ) : FanInput := sideInput s (view (p.finite j ω))

theorem per_pos (h : TreeGood (p.limit ω).tree) (s : Bool) (a : List ℕ) : 0 < per (side (p.limit ω).tree s) a := by
  obtain ⟨v, hv, -, h1, -⟩ := h.node (sideAddress s a)
  unfold per side
  rw [hv]
  exact h1

theorem per_fin (h : Runs p ω) (s : Bool) (a : List ℕ) :
    Tendsto (fun j => per (side (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j))) s) a) atTop (𝓝 (per (side (p.limit ω).tree s) a)) := by
  have h1 := (slim_continuous.tendsto _).comp (h.node (sideAddress s a))
  have hc : Continuous fun q : Slim => q.2.2.2.1 := by fun_prop
  exact (hc.tendsto _).comp h1

/-- From some stage on the disk at the address is there, and the fan of the side shows it. -/
theorem seen_ev (h : Runs p ω) (s : Bool) (a : List ℕ) :
    ∀ᶠ j in atTop, 0 < (codeDisk (readCode (p.finite j ω)) s).1 ∧ ∃ c, finiteCaller (p.finite j ω) (sideAddress s a) = some c ∧
      0 < c.disk.filling.1 ∧ capLook (seenAt p ω s j) a = some (lookOf (p.finite j ω).2.1 c) ∧
      per (side (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j))) s) a ≤ (c.disk.filling.1 : ℝ) / p.scale j ∧
      (c.disk.filling.1 : ℝ) / p.scale j ≤ per (side (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j))) s) a + 2 / p.scale j := by
  obtain ⟨v0, hv0, -, hr, -⟩ := h.good.node []
  have hr : 0 < (p.limit ω).perimeter [] := by
    simp only [PrimaryLimit.perimeter, PrimaryLimit.node, hv0]; exact hr
  have h1 := ((read_tendsto h.scale h.weight h.node hr s []).1 s).eventually (lt_mem_nhds hr)
  obtain ⟨v, hv, -⟩ := h.good.node (sideAddress s a)
  filter_upwards [h1, (P873.node_limit hv (h.node _)).2, h.scale.eventually_gt_atTop 1, (per_fin h s a).eventually (lt_mem_nhds (per_pos h.good s a))]
    with j h2 ⟨c, hc⟩ h3 h4
  have hP0 : 0 < p.scale j := one_pos.trans h3
  have h5 : 0 < (codeDisk (readCode (p.finite j ω)) s).1 := by exact_mod_cast (div_pos_iff_of_pos_right hP0).1 h2
  have h6 := P873.node_length hc h3 (pairAreaUnit (p.scale j)) v
  have e : per (side (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j))) s) a =
      (Sum.elim (fun _ => v) id (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) (sideAddress s a))).2.2.2.2.2.2.1 0 0 +
        (Sum.elim (fun _ => v) id (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) (sideAddress s a))).2.2.2.2.2.2.1 0 1 := by
    unfold per side finitePrimary
    simp only [hc]
    rfl
  dsimp only at h6
  rw [← e] at h6
  have h7 : 0 < c.disk.filling.1 := by exact_mod_cast (div_pos_iff_of_pos_right hP0).1 (h4.trans_le h6.1)
  refine ⟨h5, c, hc, h7, ?_, h6⟩
  have h8 := look_eq (weight_support (h.weight j)).1 s h5 a
  rw [hc] at h8
  exact h8.symm

/-- Whole sides converge. -/
theorem side_tendsto (h : Runs p ω) (s : Bool) :
    Tendsto (fun j => capSlim (p.scale j) (pairAreaUnit (p.scale j)) (seenAt p ω s j)) atTop (𝓝 (side (p.limit ω).tree s)) := by
  refine tendsto_pi_nhds.2 fun a => ?_
  refine ((slim_continuous.tendsto _).comp (h.node (sideAddress s a))).congr' ?_
  filter_upwards [seen_ev h s a] with j ⟨h1, c, hc, h2, _⟩
  exact side_eq (weight_support (h.weight j)).1 s h1 a (fun c' hc' => by rw [hc] at hc'; cases hc'; exact h2) _ _

/-- Perimeters converge. -/
theorem size_tendsto (h : Runs p ω) (s : Bool) (a : List ℕ) :
    Tendsto (fun j => (capSize a (seenAt p ω s j) : ℝ) / p.scale j) atTop (𝓝 (per (side (p.limit ω).tree s) a)) := by
  have h1 := per_fin h s a
  have h2 := h1.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop h.scale)
  rw [add_zero] at h2
  have key : ∀ᶠ j in atTop, per (side (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j))) s) a ≤ (capSize a (seenAt p ω s j) : ℝ) / p.scale j ∧
      (capSize a (seenAt p ω s j) : ℝ) / p.scale j ≤ per (side (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j))) s) a + 2 / p.scale j := by
    filter_upwards [seen_ev h s a] with j ⟨_, c, _, _, hl, h3⟩
    unfold capSize
    rw [hl]
    exact h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)

/-- Every walk is clean from some stage on. -/
theorem clean_ev (h : Runs p ω) (s : Bool) (a : List ℕ) : ∀ᶠ j in atTop, Clean (capLook (seenAt p ω s j)) a := by
  have key : ∀ c ∈ {c : List ℕ | c <+: a}, ∀ᶠ j in atTop, ∀ b i, c = b ++ [i] → ∃ q d, capLook (seenAt p ω s j) b = some q ∧
      capLook (seenAt p ω s j) (b ++ [i]) = some d ∧ P910.rest q.1 q.2.1 < d.2.2 := by
    intro c _
    rcases List.eq_nil_or_concat c with rfl | ⟨b, i, rfl⟩
    · exact .of_forall fun j b i h => by simp at h
    have hp := per_pos h.good s (b ++ [i])
    obtain ⟨v, hv, -⟩ := h.good.node (sideAddress s b)
    filter_upwards [seen_ev h s b, seen_ev h s (b ++ [i]), rest_small h.scale h.good hv (h.node _) (half_pos hp),
      (size_tendsto h s (b ++ [i])).eventually (lt_mem_nhds (half_lt_self hp)), h.scale.eventually_gt_atTop 0] with j ⟨_, q, q1, _, q2, _⟩ ⟨_, d, d1, _, d2, _⟩ h3 h4 h5
    intro b' i' he
    obtain ⟨rfl, h6⟩ := List.append_inj' (by simpa using he : b ++ [i] = b' ++ [i']) rfl
    obtain rfl : i = i' := by simpa using h6
    refine ⟨_, _, q2, d2, ?_⟩
    have h7 := h3 q q1
    unfold capSize at h4
    rw [d2, lt_div_iff₀ h5] at h4
    exact_mod_cast h7.trans h4
  have hf : {c : List ℕ | c <+: a}.Finite := (List.finite_toSet a.inits).subset fun c hc => (List.mem_inits _ _).2 hc
  filter_upwards [(eventually_all_finite hf).2 key] with j hj b i hb
  exact hj _ hb b i rfl

/-- The end of a clean walk can be asked to lie anywhere. -/
theorem walks_change {x : FanInput} {A : Set ℕ} {a : List ℕ} (h : x ∈ Walks none univ a) (hA : capSize a x ∈ A) : x ∈ Walks none A a := by
  obtain ⟨J, hJ, h⟩ := h
  have key : ∀ (a : List ℕ) (c : FanCaller (ST1.representative J.sample.1)), Way (seeded J x.2) univ a c →
      ∃ e, descendCaller (seeded J x.2) c a = some e ∧ ∀ A : Set ℕ, e.disk.filling.1 ∈ A → Way (seeded J x.2) A a c := by
    intro a
    induction a with
    | nil => exact fun c _ => ⟨c, rfl, fun A h => h⟩
    | cons i a ih =>
      rintro c ⟨d, h1, h0, h2⟩
      obtain ⟨e, h3, h4⟩ := ih d h2
      exact ⟨e, by simp only [descendCaller, h1]; exact h3, fun A hA => ⟨d, h1, h0, h4 A hA⟩⟩
  obtain ⟨e, h1, h2⟩ := key a _ h
  have h1 : capFan J x.2 a = some e := h1
  refine ⟨J, hJ, h2 A ?_⟩
  unfold capSize capLook at hA
  rw [hJ] at hA
  simpa [h1, lookOf] using hA

/-- The two events of the bound hold from some stage on. -/
theorem sib_ev (h : Runs p ω) {m : ℝ} {n : ℕ → ℕ} (hs : ∀ᶠ j in atTop, p.scale j = S03.B (n j + 1)) (s : Bool) {i i' : ℕ} (a : List ℕ)
    (h1 : per (side (p.limit ω).tree s) [i] ≠ per (side (p.limit ω).tree s) [i']) (h2 : m⁻¹ < per (side (p.limit ω).tree s) [i'])
    (h3 : per (side (p.limit ω).tree s) [i'] < m) :
    ∀ᶠ j in atTop, view (p.finite j ω) ∈ SibSet m (n j + 1) s i i' ∧ seenAt p ω s j ∈ Walks none univ (i :: a) := by
  have t := size_tendsto h s [i']
  have t0 := size_tendsto h s []
  have hp0 := per_pos h.good s []
  have h5 : ∀ᶠ j in atTop, 2 / p.scale j < per (side (p.limit ω).tree s) [] / 2 :=
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop h.scale).eventually_lt_const (half_pos hp0)
  filter_upwards [hs, clean_ev h s [i], clean_ev h s [i'], clean_ev h s (i :: a), t.eventually (lt_mem_nhds h2), t.eventually (gt_mem_nhds h3),
    ((size_tendsto h s [i]).prodMk_nhds t).eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds h1),
    seen_ev h s [], h.scale.eventually_gt_atTop 0, h5, t0.eventually (lt_mem_nhds (half_lt_self hp0))] with j q0 q1 q2 q3 q4 q5 q6 ⟨_, c, c1, c2, c3, _⟩ q7 q8 q9
  refine ⟨⟨?_, pair_of_clean q1 q2 (fun he => q6 (congrArg (fun k : ℕ => (k : ℝ) / p.scale j) he)) ?_⟩,
    walks_of_clean q3 (by rw [c3]; rfl) (mem_univ _)⟩
  · have h6 : capSize [] (seenAt p ω s j) = (codeDisk (readCode (p.finite j ω)) s).1 := by
      unfold capSize capLook
      cases hJ : joinedDisk (seenAt p ω s j).1.2 with
      | none => unfold capLook at c3; rw [hJ] at c3; cases c3
      | some J => exact congrArg Sigma.fst (P910.root_filling (J := J) (u := (seenAt p ω s j).2) (w := none) rfl)
    have h7 := q8.trans q9
    rw [h6, div_lt_div_iff_of_pos_right q7] at h7
    exact_mod_cast h7.le
  · constructor
    · rw [← q0]; exact q4.le
    · rw [← q0]; exact q5.le

end CriticalFK.P1691
