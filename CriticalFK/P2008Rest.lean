import CriticalFK.P2008Spot
import CriticalFK.P2043Tied

/-! P2008, part 2: **what is left determines the address** (`rest_one`): if two addresses of one exploration, at two times, have the same remaining cell, they are the same address (cells are nested as the
addresses, and a remaining cell contains the cells of two different children). So two branches with the same remaining cell belong to one caller (`branch_one`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2008
open CriticalFK.I01
open P1552 P1553
open P598 (core kid)
open P1855 (Nest cell Over)

variable {w : Full} {V : Visits}

theorem remnant_mono (D : K13.Data) (n j : ℕ) {u v : ℝ≥0} (h : u ≤ v) : remnant D n j v ⊆ remnant D n j u :=
  closure_mono (biUnion_subset_biUnion_left fun _ he => ⟨h.trans_lt he.1, he.2⟩)

/-- A child which is cut off after a time. -/
theorem kid_after (h : Good w V) (hF : Finish w V) (a : S12.Address) {u : ℝ≥0} (ha : (V a).start ≤ u) (hu : (u : ℝ≥0∞) < life w.2 (V a).caller (V a).goal) :
    ∃ i e, (V a).Cut w.2.1 i e ∧ u < e.1 ∧ core .marks w.1.1 (kid a i) ⊆ remnant w.2 (V a).caller (V a).goal u := by
  have h1 := hF.around _ ⟨a, rfl⟩ (V a).goal u u le_rfl hu
  have h2 : (⋃ i ∈ {i : ℝ≥0 × S07.Side | u < i.1 ∧ (i.1 : ℝ≥0∞) < life w.2 (V a).caller (V a).goal ∧ jump w.2 (V a).caller (V a).goal i.2 i.1 ≠ 0},
      piece w.2 (V a).caller (V a).goal i.2 i.1).Nonempty := closure_nonempty_iff.1 ⟨_, h1⟩
  obtain ⟨_, hz⟩ := h2
  obtain ⟨⟨x, σ⟩, ⟨e1, e2, e3⟩, -⟩ := mem_iUnion₂.1 hz
  obtain ⟨i, hi⟩ := h.births.all a x σ ⟨⟨pos_of_gt e1, e2, e3⟩, ha.trans_lt e1⟩
  exact ⟨i, _, hi, e1, by rw [h.births.core _ _ _ _ hi]; exact piece_in e1 e2 e3⟩

/-- A child after a time which is not a given one. -/
theorem kid_other (h : Good w V) (hF : Finish w V) (a : S12.Address) {u : ℝ≥0} (ha : (V a).start ≤ u) (hu : (u : ℝ≥0∞) < life w.2 (V a).caller (V a).goal) (i₀ : ℕ) :
    ∃ i ≠ i₀, core .marks w.1.1 (kid a i) ⊆ remnant w.2 (V a).caller (V a).goal u := by
  obtain ⟨i, e, h1, h2, h3⟩ := kid_after h hF a ha hu
  by_cases hi : i = i₀
  · obtain ⟨l, e', k1, k2, k3⟩ := kid_after h hF a (ha.trans h2.le) h1.1.1.2.1
    refine ⟨l, fun hl => ?_, k3.trans (remnant_mono _ _ _ h2.le)⟩
    rw [hl, ← hi] at k1
    exact k2.ne (congrArg Prod.fst (K13.cut_unique h1 k1))
  · exact ⟨i, hi, h3⟩

variable (h : Good w V) (hF : Finish w V) (hN : Nest (w.1.1,w.2) V)
include h hF hN

/-- **What is left determines the address.** -/
theorem rest_one {a b : S12.Address} {u v : ℝ≥0} (ha : (V a).start ≤ u) (hu : (u : ℝ≥0∞) < life w.2 (V a).caller (V a).goal)
    (hb : (V b).start ≤ v) (hv : (v : ℝ≥0∞) < life w.2 (V b).caller (V b).goal)
    (e : remnant w.2 (V a).caller (V a).goal u = remnant w.2 (V b).caller (V b).goal v) : a = b := by
  have hc : ∀ a, core .marks w.1.1 a = closure (cell (w.1.1,w.2) (V a)) := fun a => (h.tour.2 a).2.1
  have inn : ∀ {a : S12.Address} {u : ℝ≥0}, (V a).start ≤ u → remnant w.2 (V a).caller (V a).goal u ⊆ closure (cell (w.1.1,w.2) (V a)) := fun {a u} ha => by
    rw [← hc, P2043.core_remnant h hF]; exact remnant_mono _ _ _ ha
  -- b is not above a, for any two
  have above : ∀ {a b : S12.Address} {u v : ℝ≥0}, (V a).start ≤ u → (V b).start ≤ v → (v : ℝ≥0∞) < life w.2 (V b).caller (V b).goal →
      remnant w.2 (V a).caller (V a).goal u = remnant w.2 (V b).caller (V b).goal v → ¬Over b a := by
    rintro _ b u v ha hb hv e ⟨j, t, rfl⟩
    obtain ⟨i, hi, hs⟩ := kid_other h hF b hb hv j
    rw [hc, ← e] at hs
    have h1 := (hs.trans (inn ha)).trans (closure_minimal (P1855.cell_below hN (P1855.kid_ne b j).1 t) isClosed_closure)
    obtain ⟨z, hz⟩ := P1855.cell_ne (r := (w.1.1,w.2)) h.tour.1 (kid b i)
    exact disjoint_left.1 ((hN.apart b i j hi).closure_right (hN.opens _)) hz (h1 (subset_closure hz))
  have apart : ¬Disjoint (cell (w.1.1,w.2) (V a)) (cell (w.1.1,w.2) (V b)) := fun hd => by
    obtain ⟨i, -, hs⟩ := kid_other h hF a ha hu 0
    rw [hc] at hs
    obtain ⟨z, hz⟩ := P1855.cell_ne (r := (w.1.1,w.2)) h.tour.1 (kid a i)
    -- a child of a would meet the cell of b
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (inn hb (e ▸ hs (subset_closure hz))) _ (hN.opens (kid a i)) hz
    exact disjoint_left.1 (hd.symm.closure_right (hN.opens _)) hy2 (hN.sub a i hy1)
  have key : ∀ {a b : S12.Address} {u v : ℝ≥0}, (V a).start ≤ u → (u : ℝ≥0∞) < life w.2 (V a).caller (V a).goal → (V b).start ≤ v →
      (v : ℝ≥0∞) < life w.2 (V b).caller (V b).goal → remnant w.2 (V a).caller (V a).goal u = remnant w.2 (V b).caller (V b).goal v →
      ¬Disjoint (cell (w.1.1,w.2) (V a)) (cell (w.1.1,w.2) (V b)) → a ≠ [] → a ≠ [0] → a = b := fun {a b u v} ha hu hb hv e hd h0 h1 => by
    rcases P1855.position hN h0 h1 b with ⟨t, rfl⟩ | k | k
    · cases t with
      | nil => rw [List.append_nil]
      | cons i t => exact absurd ⟨i, t, by rw [P1855.kid_of h0]; simp⟩ (above hb ha hu e.symm)
    · exact absurd k (above ha hb hv e)
    · exact absurd k.symm hd
  by_cases h0 : a ≠ [] ∧ a ≠ [0]
  · exact key ha hu hb hv e apart h0.1 h0.2
  by_cases h1 : b ≠ [] ∧ b ≠ [0]
  · exact (key hb hv ha hu e.symm (fun d => apart d.symm) h1.1 h1.2).symm
  have ha' : a = [] ∨ a = [0] := by tauto
  have hb' : b = [] ∨ b = [0] := by tauto
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · rfl
  · exact absurd hN.roots apart
  · exact absurd hN.roots.symm apart
  · rfl

/-- What is used of one typical exploration. -/
structure Typ (w : Full) (V : Visits) : Prop where
  nest : Nest (w.1.1,w.2) V
  spots : ∀ n, Visited V n → Spots w.2 n
  agree : ∀ n, Visited V n → ∀ (j i : ℕ) (u v : ℝ≥0), u < v → (v : ℝ≥0∞) < life w.2 n j → Agree w.2 n j i v → rimSpot w.2 n j u i ≠ none

omit hN in
/-- **Two branches with the same remaining cell and the same way on**: one caller, one time, and the one goal is on the rim of the other branch. -/
theorem branch_one (T : Typ w V) {n m j k : ℕ} {u v : ℝ≥0} (hn : Visited V n) (hm : Visited V m) (hu : (u : ℝ≥0∞) < life w.2 n j) (hv : (v : ℝ≥0∞) < life w.2 m k)
    (e : remnant w.2 n j u = remnant w.2 m k v) {H : ℝ≥0} (hH : 0 < H) (ht : ∀ x < H, track w.2 n j (u + x) = track w.2 m k (v + x)) :
    n = m ∧ u = v ∧ rimSpot w.2 n j u k ≠ none := by
  obtain ⟨a, a1, a2, r, a3, a4, a5, a6⟩ := h.coverings.covered n hn j u hu
  obtain ⟨b, b1, b2, s, b3, b4, b5, b6⟩ := h.coverings.covered m hm k v hv
  subst a1 b1
  have ga : (u : ℝ≥0∞) < life w.2 (V a).caller (V a).goal := lt_trans (by exact_mod_cast a3) a4
  have gb : (v : ℝ≥0∞) < life w.2 (V b).caller (V b).goal := lt_trans (by exact_mod_cast b3) b4
  have sa := (T.spots _ hn).rest _ _ u ga (T.agree _ hn _ _ _ _ a3 a4 a6)
  have sb := (T.spots _ hm).rest _ _ v gb (T.agree _ hm _ _ _ _ b3 b4 b6)
  obtain rfl := rest_one h hF T.nest a2 ga b2 gb (sa.symm.trans (e.trans sb))
  refine ⟨rfl, ?_, ?_⟩
  · have t0 := ht 0 hH
    rw [add_zero, add_zero, ← (a6 u a3.le).1, ← (b6 v b3.le).1] at t0
    exact h.level.inj _ hn _ ga gb t0
  · refine (T.spots _ hn).conv _ _ u hu ?_
    rw [e]
    -- the goal of a branch lies on what is left
    have ha := hF.arrives _ hm k
    have hne : (𝓝[<] (life w.2 (V a).caller k).toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨v, by rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (hF.finite _ hm k).ne]; exact hv⟩
    refine isClosed_closure.mem_of_tendsto ha ?_
    have hv' : v < (life w.2 (V a).caller k).toNNReal := by rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (hF.finite _ hm k).ne]; exact hv
    filter_upwards [Ioo_mem_nhdsLT hv'] with x hx
    exact hF.around _ hm k v x hx.1.le (by rw [← ENNReal.coe_toNNReal (hF.finite _ hm k).ne]; exact_mod_cast hx.2)

end CriticalFK.P2008
#print axioms CriticalFK.P2008.branch_one
