import CriticalFK.P1685Rows
import CriticalFK.P1685Taboo
import CriticalFK.P1685Slices
import CriticalFK.P1630Plan

/-! P1685: `P1630.Gap4`. An even weight is a combination of single slots on no slice and of pairs of neighbours on one
slice; the row counts of each of these are small and live in one block. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1685
open CriticalFK.F07 I01 S03 ST1 S08 P872 P1312 P875 P1630

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem total_of_nodup {l : List ℕ} (h : l.Nodup) (w : Weight) : total l w = ∑ n ∈ l.toFinset, w n := by
  rw [total_apply, List.sum_toFinset _ h]

/-- The side of a slot of a slice. -/
def sign (p : MosaicPiece x) (n : ℕ) : ℤ := if n ∈ sliceLabels p true then 1 else -1

theorem sign_sq (p : MosaicPiece x) (n : ℕ) : sign p n * sign p n = 1 := by unfold sign; split_ifs <;> rfl

theorem sides_apart {p : MosaicPiece x} (hf : Fine p.panel) {v : ℕ} (h : v ∈ sliceLabels p true) (h' : v ∈ sliceLabels p false) : False := by
  obtain ⟨k, -, -, h1, h2⟩ := slice_mem.1 h
  obtain ⟨k', -, -, h1', h2'⟩ := slice_mem.1 h'
  obtain rfl := hf.same h2 h2'
  rw [h1] at h1'; cases h1'

/-- The signed sum over the free slots is the difference of the two ring counts. -/
theorem signed_sum {p : MosaicPiece x} (hf : Fine p.panel) (w : Weight) (hw : ∀ n, Taboo c x P m n → w n = 0) :
    ((free c P m p).map fun n => sign p n * w n).sum = total (sliceLabels p true) w - total (sliceLabels p false) w := by
  have hd : Disjoint (sliceLabels p true).toFinset (sliceLabels p false).toFinset :=
    Finset.disjoint_left.2 fun v h h' => sides_apart hf (List.mem_toFinset.1 h) (List.mem_toFinset.1 h')
  rw [← List.sum_toFinset _ (free_nodup hf), total_of_nodup (slice_nodup hf true), total_of_nodup (slice_nodup hf false)]
  have e : ∑ n ∈ (free c P m p).toFinset, sign p n * w n =
      ∑ n ∈ (sliceLabels p true).toFinset ∪ (sliceLabels p false).toFinset, sign p n * w n := by
    refine Finset.sum_subset (fun v hv => ?_) fun v hv hv' => ?_
    · obtain ⟨⟨o, ho⟩, -⟩ := free_mem.1 (List.mem_toFinset.1 hv)
      cases o
      · exact Finset.mem_union_right _ (List.mem_toFinset.2 ho)
      · exact Finset.mem_union_left _ (List.mem_toFinset.2 ho)
    · have h1 : ∃ o, v ∈ sliceLabels p o := by
        rcases Finset.mem_union.1 hv with h | h
        · exact ⟨_, List.mem_toFinset.1 h⟩
        · exact ⟨_, List.mem_toFinset.1 h⟩
      have h2 : Taboo c x P m v := by
        by_contra h3; exact hv' (List.mem_toFinset.2 (free_mem.2 ⟨h1, h3⟩))
      rw [hw v h2, mul_zero]
  rw [e, Finset.sum_union hd, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [sign, ite_eq_left (List.mem_toFinset.1 hv), one_mul]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [sign, ite_eq_right fun h => sides_apart hf h (List.mem_toFinset.1 hv), neg_one_mul]

theorem ring_eq (o : Bool) (j : ℕ) (w : Weight) : ringCount c.key.requests x P m o j w =
    (((Slices c x P m)[j]?).map fun p => total (sliceLabels p o) w).getD 0 := by
  unfold ringCount pieceWithChunk
  cases (Slices c x P m)[j]? <;> rfl

section main
variable (hx : c.Realized x P m) (hA : P878.Apart c x P m)
include hx

theorem slice_fine {p : MosaicPiece x} (h : p ∈ Slices c x P m) : Fine p.panel ∧ ∀ lo hi k v, lo ≤ p.panel.baseIndex k →
    p.panel.baseIndex k < hi → p.panel.label k = some v → Lies (representative x.2.1.1.1) (p.panel.slice lo hi) v := by
  obtain ⟨⟨i, hi⟩, hq⟩ := slices_get h
  obtain ⟨h1, -, h3⟩ := chunk_data hi (hx.1.2.1 p (List.mem_of_getElem? hi)) hq
  exact ⟨h1, h3⟩

omit hx in
/-- Two places of slots which share a point. -/
theorem on_point {q : MosaicPiece x} {v : ℕ} (h : On q v) {A : Set (FlagSphere (representative x.2.1.1.1).1.val)}
    (hA : Lies (representative x.2.1.1.1) A v) : ∃ y, y ∈ q.cell ∧ y ∈ A := by
  obtain ⟨⟨d, hd⟩, h⟩ := h
  exact ⟨_, h d hd (P506.sideOrigin_mem_trace _ d), hA d hd (P506.sideOrigin_mem_trace _ d)⟩

include hA in
/-- **A single slot** on no slice and without a role. -/
theorem single_piece {n : ℕ} (hn : ¬ Taboo c x P m n) (hs : ∀ p ∈ Slices c x P m, ∀ o, n ∉ sliceLabels p o) :
    Finsupp.single n (1 : ℤ) ∈ Pieces c x P m := by
  refine ⟨⟨fun t ht => ?_, fun j _ => ?_⟩, fun b b' hbb => ?_, fun b k => ?_⟩
  · exact Finsupp.single_eq_of_ne fun h => hn (h ▸ ht)
  · rw [ring_eq, ring_eq]
    cases hp : (Slices c x P m)[j]? with
    | none => rfl
    | some p =>
      have h1 := hs p (List.mem_of_getElem? hp)
      simp only [Option.map_some, Option.getD_some, total_one]
      rw [List.count_eq_zero_of_not_mem (h1 _), List.count_eq_zero_of_not_mem (h1 _)]
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨k, hk⟩ := Function.ne_iff.1 h1
    obtain ⟨k', hk'⟩ := Function.ne_iff.1 h2
    obtain ⟨i, hi, q, hq, h3⟩ := (row_good hx b k hn).2 hk
    obtain ⟨i', hi', q', hq', h4⟩ := (row_good hx b' k' hn).2 hk'
    obtain ⟨y, h5, h6⟩ := on_point h3 h4.2
    exact hbb (Fin.ext (hA _ _ i i' q q' hi hi' hq hq' ⟨y, .inl h5, .inl h6⟩))
  · obtain ⟨h1, h2⟩ := (row_good hx b k hn).1
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- **Two neighbours** on one slice. -/
theorem pair_piece {K : ℕ} (hS : Short K c x P m) (T : Finset ℕ) (hT : ∀ n, Taboo c x P m n → n ∈ T) (hK : T.card + 2 ≤ K)
    {p : MosaicPiece x} (hp : p ∈ Slices c x P m) {v v' : ℕ} (h : Next (free c P m p) v v') :
    (Finsupp.single v (sign p v) - Finsupp.single v' (sign p v') : Weight) ∈ Pieces c x P m := by
  obtain ⟨hf, hL⟩ := slice_fine hx hp
  have m1 : v ∈ free c P m p := by obtain ⟨l₁, l₂, e⟩ := h; rw [e]; simp
  have m2 : v' ∈ free c P m p := by obtain ⟨l₁, l₂, e⟩ := h; rw [e]; simp
  obtain ⟨o1, n1⟩ := free_mem.1 m1
  obtain ⟨o2, n2⟩ := free_mem.1 m2
  have sg : ∀ (n : ℕ) (w : Weight →ₗ[ℤ] ℤ), w (Finsupp.single n (sign p n)) = sign p n * w (Finsupp.single n 1) := by
    intro n w
    rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have s1 : ∀ n, sign p n = 1 ∨ sign p n = -1 := fun n => by unfold sign; split_ifs <;> simp
  have rows : ∀ (b : Fin c.blocks) (k : Fin (c.dim b)), rowsCount c x P m (Finsupp.single v (sign p v) - Finsupp.single v' (sign p v')) b k =
      sign p v * rowsCount c x P m (Finsupp.single v 1) b k - sign p v' * rowsCount c x P m (Finsupp.single v' 1) b k := by
    intro b k
    have := fun n => sg n ((LinearMap.proj k).comp ((LinearMap.proj b).comp (rowsCount c x P m)))
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at this
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, this, this]
  refine ⟨⟨fun t ht => ?_, fun j _ => ?_⟩, fun b b' hbb => ?_, fun b k => ?_⟩
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne fun h : t = v => n1 (h ▸ ht), Finsupp.single_eq_of_ne fun h : t = v' => n2 (h ▸ ht), sub_zero]
  · rw [ring_eq, ring_eq]
    cases hq : (Slices c x P m)[j]? with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.getD_some, map_sub, sg, total_one]
      obtain ⟨j₀, hj₀⟩ := List.mem_iff_getElem?.1 hp
      by_cases hj : j = j₀
      · subst hj
        obtain rfl := Option.some.inj (hq.symm.trans hj₀)
        have one : ∀ n, (∃ o, n ∈ sliceLabels q o) →
            sign q n * ((sliceLabels q true).count n : ℤ) - sign q n * ((sliceLabels q false).count n : ℤ) = 1 := by
          rintro n ⟨o, ho⟩
          by_cases h1 : n ∈ sliceLabels q true
          · rw [sign, ite_eq_left h1, List.count_eq_one_of_mem (slice_nodup hf _) h1,
              List.count_eq_zero_of_not_mem fun h2 => sides_apart hf h1 h2]; rfl
          · have h2 : n ∈ sliceLabels q false := by cases o; exacts [ho, absurd ho h1]
            rw [sign, ite_eq_right h1, List.count_eq_one_of_mem (slice_nodup hf _) h2, List.count_eq_zero_of_not_mem h1]; rfl
        have := one v o1
        have := one v' o2
        linarith
      · have zero : ∀ n, (∃ o, n ∈ sliceLabels p o) → ∀ o, (sliceLabels q o).count n = 0 := by
          rintro n ⟨o, ho⟩ o'
          exact List.count_eq_zero_of_not_mem fun h2 => slices_apart hx hj hq hj₀ h2 ho
        simp only [zero v o1, zero v' o2]
  · by_contra h0
    push Not at h0
    obtain ⟨h1, h2⟩ := h0
    obtain ⟨a, b₀, h3, h4⟩ := free_near hf T hT h
    have touch : ∀ b : Fin c.blocks, rowsCount c x P m (Finsupp.single v (sign p v) - Finsupp.single v' (sign p v')) b ≠ 0 →
        ∃ i ∈ c.groups[b.val]?.getD [], ∃ q, mosaicPieceAt x P c.key.requests m i = some q ∧ Touches (p.panel.slice a b₀) q := by
      intro b hb
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hb
      have fin : ∀ n, (n = v ∨ n = v') → ¬ Taboo c x P m n → rowsCount c x P m (Finsupp.single n 1) b k ≠ 0 →
          ∃ i ∈ c.groups[b.val]?.getD [], ∃ q, mosaicPieceAt x P c.key.requests m i = some q ∧ Touches (p.panel.slice a b₀) q := by
        intro n hn hnT hne
        obtain ⟨i, hi, q, hq, h5⟩ := (row_good hx b k hnT).2 hne
        obtain ⟨r, r1, r2, r3⟩ := h4 n hn
        obtain ⟨y, y1, y2⟩ := on_point h5 (hL a b₀ r n r1 r2 r3)
        exact ⟨i, hi, q, hq, y, y2, .inl y1⟩
      by_cases h5 : rowsCount c x P m (Finsupp.single v 1) b k = 0
      · refine fin v' (.inr rfl) n2 fun h6 => hk ?_
        rw [rows, h5, h6]; simp
      · exact fin v (.inl rfl) n1 h5
    obtain ⟨i, hi, q, hq, t1⟩ := touch b h1
    obtain ⟨i', hi', q', hq', t2⟩ := touch b' h2
    obtain ⟨⟨k₀, hk₀⟩, hch⟩ := slices_get hp
    exact hbb (Fin.ext (hS k₀ p hk₀ hch a b₀ (by omega) _ _ i i' q q' hi hi' hq hq' t1 t2))
  · rw [rows]
    obtain ⟨h1, h2⟩ := (row_good hx b k n1).1
    obtain ⟨h3, h4⟩ := (row_good hx b k n2).1
    push_cast
    rcases s1 v with e | e <;> rcases s1 v' with e' | e' <;> rw [e, e'] <;> constructor <;> linarith

include hA in
theorem local4 {K : ℕ} (hS : Short K c x P m) (T : Finset ℕ) (hT : ∀ n, Taboo c x P m n → n ∈ T) (hK : T.card + 2 ≤ K) :
    Local4 c x P m := by
  intro w hw
  set W : Submodule ℤ Weight := (Submodule.span ℤ (rowsCount c x P m '' Pieces c x P m)).comap (rowsCount c x P m) with hW
  have inW : ∀ u ∈ Pieces c x P m, u ∈ W := fun u hu => Submodule.subset_span ⟨u, hu, rfl⟩
  change w ∈ W
  refine peel W ((Slices c x P m).map (free c P m)) ?_ w ?_ ?_
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro j j' hj hj' hlt n h1 h2
    obtain ⟨⟨o, h1⟩, -⟩ := free_mem.1 h1
    obtain ⟨⟨o', h2⟩, -⟩ := free_mem.1 h2
    exact slices_apart hx hlt.ne (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hj') h1 h2
  · intro S hS'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hS'
    obtain ⟨hf, -⟩ := slice_fine hx hp
    have h0 : ((free c P m p).map fun n => sign p n * w n).sum = 0 := by
      rw [signed_sum hf w hw.1]
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hp
      have hlt : j < c.key.schema.chunks := by
        rw [← slices_length (x := x) (P := P) (m := m)]
        exact (List.getElem?_eq_some_iff.1 hj).1
      have h1 := hw.2 j hlt
      rw [ring_eq, ring_eq, hj] at h1
      simp only [Option.map_some, Option.getD_some] at h1
      rw [h1, sub_self]
    have h1 := chain_span (sign_sq p) (free c P m p) (free_nodup hf) (w.filter (· ∈ free c P m p))
      (fun n hn => by simp [hn]) (by
        rw [← h0]
        congr 1
        refine List.map_congr_left fun n hn => ?_
        rw [Finsupp.filter_apply_pos (· ∈ free c P m p) w hn])
    refine (Submodule.span_le.2 ?_ : _ ≤ W) h1
    rintro u ⟨v, v', h, rfl⟩
    exact inW _ (pair_piece hx hS T hT hK hp h)
  · intro w' h1 h2
    rw [← Finsupp.sum_single w']
    refine Submodule.sum_mem _ fun n hn => ?_
    have h3 : w' n ≠ 0 := Finsupp.mem_support_iff.1 hn
    have h4 : ¬ Taboo c x P m n := fun h => h3 (h2 n (hw.1 n h))
    have h5 : ∀ p ∈ Slices c x P m, ∀ o, n ∉ sliceLabels p o := fun p hp o h =>
      h3 (h1 _ (List.mem_map_of_mem hp) n (free_mem.2 ⟨⟨o, h⟩, h4⟩))
    have h6 : (Finsupp.single n (w' n) : Weight) = w' n • Finsupp.single n 1 := by simp
    rw [h6]
    exact W.smul_mem _ (inW _ (single_piece hx hA h4 h5))

end main

/-- **The gap.** -/
theorem Gap4_of : CriticalFK.P1630.Gap4 := by
  refine ⟨fun c => bound c + 2, fun c x P m hx hA _ hS => ?_⟩
  obtain ⟨T, h1, h2⟩ := taboo_bound c x P m hx
  exact local4 hx hA hS T h2 (Nat.add_le_add_right h1 2)

end CriticalFK.P1685
#print axioms CriticalFK.P1685.Gap4_of
