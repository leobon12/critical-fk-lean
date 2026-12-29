import CriticalFK.P1160Step
import CriticalFK.P1158Volume

/-! P1160: a disk of the fan contains disks of the fan which are as small as we want. The children of a disk are
apart, so their areas have a finite sum. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1160
open S07 S08 I01 P1153 P594

/-! ## Volumes of children -/

/-- The triangles (as flags) of the disk at an address. -/
def flags (x : PalmSample) (a : S12.Address) : Finset (ST1.Flag (ST4.size x.1)) :=
  Finset.univ.filter fun t => ∃ d, finiteCaller x a = some d ∧ Sum.inl t ∈ range d.disk.dart

theorem flags_card (x : PalmSample) (a : S12.Address) : (flags x a).card = 2 * diskSize a x := by
  unfold flags diskSize
  cases h : finiteCaller x a with
  | none => simp
  | some c =>
    have h1 := P1158.crosses_card (P1158.finiteCaller_crosses h) (P505.finiteCaller_injective x a h)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    simpa using h1

theorem child_get {x : PalmSample} {b : S12.Address} (hb : b ≠ []) {n : ℕ} {d} (h : finiteCaller x (b ++ [n]) = some d) :
    ∃ c, finiteCaller x b = some c ∧ (callerChildren x.2.1 c)[n]? = some d := by
  have key : ∀ {r c' : FanCaller (ST1.representative x.2.1.1.1)} (a : List ℕ), descendCaller x.2.1 r (a ++ [n]) = some c' →
      ∃ c, descendCaller x.2.1 r a = some c ∧ (callerChildren x.2.1 c)[n]? = some c' := by
    intro r c' a h
    rw [P1158.descend_append, Option.bind_eq_some_iff] at h
    obtain ⟨c, h1, h2⟩ := h
    simp only [descendCaller, Option.bind_eq_some_iff] at h2
    obtain ⟨e, h2, h3⟩ := h2
    cases h3
    exact ⟨c, h1, h2⟩
  unfold finiteCaller at h ⊢
  simp only [Bind.bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨pair, hp, h⟩ := h
  rcases b with _ | ⟨_ | i, a⟩
  · exact absurd rfl hb
  · obtain ⟨c, h1, h2⟩ := key a h
    exact ⟨c, ⟨pair, hp, h1⟩, h2⟩
  · obtain ⟨c, h1, h2⟩ := key (i :: a) h
    exact ⟨c, ⟨pair, hp, h1⟩, h2⟩

theorem sum_children {x : PalmSample} {b : S12.Address} (hb : b ≠ []) (s : Finset ℕ) :
    ∑ n ∈ s, diskSize (b ++ [n]) x ≤ diskSize b x := by
  have h1 : (s : Set ℕ).PairwiseDisjoint fun n => flags x (b ++ [n]) := by
    intro i _ k _ hik
    refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    simp only [flags, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨d, hd, hd'⟩ := h1
    obtain ⟨e, he, he'⟩ := h2
    obtain ⟨c, hc, h3⟩ := child_get hb hd
    obtain ⟨c', hc', h4⟩ := child_get hb he
    rw [hc] at hc'; cases hc'
    exact Set.disjoint_left.1 (P913.children_apart hik h3 h4) hd' he'
  have h2 : s.biUnion (fun n => flags x (b ++ [n])) ⊆ flags x b := by
    intro t ht
    simp only [flags, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    obtain ⟨n, -, d, hd, hd'⟩ := ht
    obtain ⟨c, hc, h3⟩ := child_get hb hd
    exact ⟨c, hc, (P913.children_split c).2 d (List.mem_of_getElem? h3) hd'⟩
  have h3 := Finset.card_le_card h2
  rw [Finset.card_biUnion h1, flags_card] at h3
  simp only [flags_card, ← Finset.mul_sum] at h3
  omega

/-! ## Areas in the limit -/

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

def area (L : PrimaryLimit) (a : S12.Address) : ℝ≥0∞ := (val L a).2.2.1

theorem present_all (hG : ∀ A, Good (val (p.limit ω) A)) (a : S12.Address) : ∃ v, (p.limit ω).tree a = .inr v := by
  rcases ht : (p.limit ω).tree a with ⟨⟩ | v
  · have h := (hG a).life_pos
    unfold val at h
    rw [ht] at h
    exact absurd h (lt_irrefl _)
  · exact ⟨v, rfl⟩

theorem perimeter_pos (hG : ∀ A, Good (val (p.limit ω) A)) (a : S12.Address) : 0 < (p.limit ω).perimeter a := by
  obtain ⟨v, hv⟩ := present_all hG a
  have h := (node_good hG hv).start
  unfold PrimaryLimit.perimeter PrimaryLimit.node
  rw [hv]
  exact h

theorem area_tendsto (g : P1374.Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (a : S12.Address) :
    Tendsto (fun j => ENNReal.ofReal (pairAreaUnit (p.scale j) * (diskSize a (p.finite j ω) : ℝ))) atTop
      (𝓝 (area (p.limit ω) a)) := by
  obtain ⟨v, hv⟩ := present_all hG a
  obtain ⟨h1, h2⟩ := P873.node_limit hv (g.node a)
  have hc : Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.1 := by fun_prop
  have e : area (p.limit ω) a = v.2.2.2.2.2.1 := by unfold area val; rw [hv]; rfl
  rw [e]
  refine ((hc.tendsto _).comp h1).congr' ?_
  filter_upwards [h2] with j ⟨c, hc⟩
  simp only [Function.comp, finitePrimary, diskSize, hc]
  rfl

theorem size_lt (g : P1374.Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) {a b : S12.Address}
    (h : area (p.limit ω) a < area (p.limit ω) b) :
    ∀ᶠ j in atTop, diskSize a (p.finite j ω) < diskSize b (p.finite j ω) := by
  filter_upwards [(area_tendsto g hG a).eventually_lt (area_tendsto g hG b) h] with j hj
  by_contra hn
  refine absurd hj (not_lt.2 (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast not_lt.1 hn) (pairAreaUnit_nonneg _)

theorem sum_areas (g : P1374.Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) {b : S12.Address} (hb : b ≠ []) (s : Finset ℕ) :
    ∑ n ∈ s, area (p.limit ω) (b ++ [n]) ≤ area (p.limit ω) b := by
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum s fun n _ => area_tendsto g hG (b ++ [n])) (area_tendsto g hG b)
    (Eventually.of_forall fun j => ?_)
  have h0 := pairAreaUnit_nonneg (p.scale j)
  dsimp only
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity, ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by exact_mod_cast sum_children hb s) h0)

/-- **Small children**, away from finitely many addresses. -/
theorem small_child (g : P1374.Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) {b : S12.Address} (hb : b ≠ []) (E : Finset S12.Address)
    {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ n, (∀ e ∈ E, ¬ (b ++ [n]) <+: e) ∧ area (p.limit ω) (b ++ [n]) < δ := by
  by_contra! hn
  obtain ⟨N, hN⟩ : ∃ N, ∀ e ∈ E, ∀ n, (b ++ [n]) <+: e → n < N := by
    refine ⟨E.sup (fun e => e.sum) + 1, fun e he n h => ?_⟩
    obtain ⟨t, rfl⟩ := h
    have := Finset.le_sup (f := fun e : S12.Address => e.sum) he
    simp only [List.sum_append, List.sum_cons, List.sum_nil] at this
    omega
  have top : area (p.limit ω) b ≠ ⊤ := (hG b).area_top
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hδ.ne' top
  have h1 := sum_areas g hG hb (Finset.Ico N (N + k))
  have h2 : (k : ℝ≥0∞) * δ ≤ ∑ n ∈ Finset.Ico N (N + k), area (p.limit ω) (b ++ [n]) := by
    have := Finset.card_nsmul_le_sum (Finset.Ico N (N + k)) (fun n => area (p.limit ω) (b ++ [n])) δ fun n hn' =>
      hn n fun e he h => absurd (hN e he n h) (not_lt.2 (Finset.mem_Ico.1 hn').1)
    simpa [nsmul_eq_mul] using this
  exact absurd (hk.trans_le (h2.trans h1)) (lt_irrefl _)

end CriticalFK.P1160
