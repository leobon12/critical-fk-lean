import CriticalFK.S42Statements

/-! # P457, part 1. The beads of a nested family as intervals

Each chain fills the trunk side of its bead: the intervals of the children are disjoint and cover almost all of the interval of the
parent; the bases go up by at least the outer length. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P457
open S42

/-! ## Weights with labels -/

section Weights
variable {w : ℕ → ℝ≥0∞} {L : ℕ → ℝ}

/-- Sum of the weights with a smaller label. -/
def bef (w : ℕ → ℝ≥0∞) (L : ℕ → ℝ) (k : ℕ) : ℝ≥0∞ := ∑' j, if L j < L k then w j else 0

lemma bef_add_le (k : ℕ) : bef w L k + w k ≤ ∑' j, w j := by
  have h : w k = ∑' j, if j = k then w j else 0 := by rw [tsum_ite_eq]
  rw [bef, h, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : j = k
  · subst hj; simp
  · simp only [hj, ite_false, add_zero]; split_ifs <;> simp

lemma bef_add_le_bef {j k : ℕ} (h : L j < L k) : bef w L j + w j ≤ bef w L k := by
  have h' : w j = ∑' i, if i = j then w i else 0 := by rw [tsum_ite_eq]
  rw [bef, h', ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hj : i = j
  · subst hj; simp [h]
  · simp only [hj, ite_false, add_zero]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | exact absurd (h1.trans h) h2

lemma bef_ne_top (hf : ∑' j, w j ≠ ⊤) (k : ℕ) : bef w L k ≠ ⊤ :=
  ne_top_of_le_ne_top hf (le_self_add.trans (bef_add_le k))

lemma w_ne_top (hf : ∑' j, w j ≠ ⊤) (k : ℕ) : w k ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hf k

lemma bef_real_le (hf : ∑' j, w j ≠ ⊤) (k : ℕ) :
    (bef w L k).toReal + (w k).toReal ≤ (∑' j, w j).toReal := by
  rw [← ENNReal.toReal_add (bef_ne_top hf k) (w_ne_top hf k)]
  exact ENNReal.toReal_mono hf (bef_add_le k)

lemma bef_real_le_bef (hf : ∑' j, w j ≠ ⊤) {j k : ℕ} (h : L j < L k) :
    (bef w L j).toReal + (w j).toReal ≤ (bef w L k).toReal := by
  rw [← ENNReal.toReal_add (bef_ne_top hf j) (w_ne_top hf j)]
  exact ENNReal.toReal_mono (bef_ne_top hf k) (bef_add_le_bef h)

/-- The intervals of the weights cover almost everything. -/
lemma ae_cover (hf : ∑' j, w j ≠ ⊤) (hL : ∀ j k, w j ≠ 0 → w k ≠ 0 → L j = L k → j = k) (c : ℝ) :
    ∀ᵐ u : ℝ, u ∈ Ico c (c + (∑' j, w j).toReal) →
      ∃ k, w k ≠ 0 ∧ u ∈ Ico (c + (bef w L k).toReal) (c + (bef w L k).toReal + (w k).toReal) := by
  set I : ℕ → Set ℝ := fun k => Ico (c + (bef w L k).toReal) (c + (bef w L k).toReal + (w k).toReal) with hI
  have h0 : ∀ k, (I k).Nonempty → w k ≠ 0 := by
    rintro k ⟨u, hu⟩ h
    simp only [hI, h, ENNReal.toReal_zero, add_zero, Ico_self] at hu
    exact hu
  have hd : Pairwise (Function.onFun Disjoint I) := by
    intro j k hjk
    refine Set.disjoint_left.2 fun u hj hk => ?_
    have h1 := h0 j ⟨u, hj⟩
    have h2 := h0 k ⟨u, hk⟩
    rcases lt_trichotomy (L j) (L k) with h | h | h
    · have := bef_real_le_bef hf h; linarith [hj.2, hk.1]
    · exact hjk (hL j k h1 h2 h)
    · have := bef_real_le_bef hf h; linarith [hk.2, hj.1]
  have hsub : (⋃ k, I k) ⊆ Ico c (c + (∑' j, w j).toReal) := by
    refine iUnion_subset fun k u hu => ⟨?_, ?_⟩
    · exact le_trans (by linarith [ENNReal.toReal_nonneg (a := bef w L k)]) hu.1
    · exact lt_of_lt_of_le hu.2 (by linarith [bef_real_le (L := L) hf k])
  have hv : volume (⋃ k, I k) = ∑' k, w k := by
    rw [measure_iUnion hd fun k => measurableSet_Ico]
    refine tsum_congr fun k => ?_
    rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_toReal (w_ne_top hf k)]
  have he : (⋃ k, I k) =ᵐ[volume] Ico c (c + (∑' j, w j).toReal) := by
    refine ae_eq_of_subset_of_measure_ge hsub ?_ (MeasurableSet.iUnion fun k => measurableSet_Ico).nullMeasurableSet ?_
    · rw [hv, Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_toReal hf]
    · rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  filter_upwards [he.mem_iff] with u hu hu'
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hu.2 hu')
  exact ⟨k, h0 k ⟨u, hk⟩, hk⟩

end Weights

/-! ## The weights of a chain -/

def wO (r : LChain) (n : ℕ) : ℝ≥0∞ := (r n).elim 0 fun p => ENNReal.ofReal p.2.1
def wT (r : LChain) (n : ℕ) : ℝ≥0∞ := (r n).elim 0 fun p => ENNReal.ofReal p.2.2

lemma outerBefore_eq (r : LChain) (k : ℕ) : outerBefore r k = (bef (wO r) (lab r) k).toReal := by
  unfold outerBefore outer bef wO
  congr 1
  refine tsum_congr fun j => ?_
  by_cases h : lab r j < lab r k <;> simp [h]

lemma trunkBefore_eq (r : LChain) (k : ℕ) : trunkBefore r k = (bef (wT r) (lab r) k).toReal := by
  unfold trunkBefore trunk bef wT
  congr 1
  refine tsum_congr fun j => ?_
  by_cases h : lab r j < lab r k <;> simp [h]

lemma wO_some {r : LChain} {k : ℕ} {p : ℝ × (ℝ × ℝ)} (h : r k = some p) : wO r k = ENNReal.ofReal p.2.1 := by
  simp [wO, h]
lemma wT_some {r : LChain} {k : ℕ} {p : ℝ × (ℝ × ℝ)} (h : r k = some p) : wT r k = ENNReal.ofReal p.2.2 := by
  simp [wT, h]

/-! ## The tree -/

variable {N : Nest}

lemma parent (hF : Fills N) {k : ℕ} {σ : List ℕ} {q : ℝ × (ℝ × ℝ)} (h : N (k :: σ) = some q) : ∃ p, N σ = some p := by
  rcases h' : N σ with _ | p
  · rw [hF.closed σ k h'] at h; cases h
  · exact ⟨p, rfl⟩

lemma ancestor (hF : Fills N) {τ σ : List ℕ} {q : ℝ × (ℝ × ℝ)} (h : N (τ ++ σ) = some q) : ∃ p, N σ = some p := by
  induction τ generalizing q with
  | nil => exact ⟨q, h⟩
  | cons k τ ih => obtain ⟨p, hp⟩ := parent hF h; exact ih hp

lemma trunk_ne_top (hF : Fills N) {σ : List ℕ} {p : ℝ × (ℝ × ℝ)} (h : N σ = some p) : ∑' j, wT (N.row σ) j ≠ ⊤ := by
  have h1 : ∑' j, wT (N.row σ) j = ENNReal.ofReal p.2.2 := hF.trunk σ p h
  rw [h1]; exact ENNReal.ofReal_ne_top

/-- The interval of a child lies in that of the parent. -/
lemma child_start (hF : Fills N) {k : ℕ} {σ : List ℕ} {p q : ℝ × (ℝ × ℝ)} (h : N (k :: σ) = some q) (hp : N σ = some p) :
    N.start σ ≤ N.start (k :: σ) ∧ N.start (k :: σ) + q.2.2 ≤ N.start σ + p.2.2 := by
  have h1 : ∑' j, wT (N.row σ) j = ENNReal.ofReal p.2.2 := hF.trunk σ p hp
  have h2 := bef_real_le (L := lab (N.row σ)) (trunk_ne_top hF hp) k
  rw [wT_some (r := N.row σ) h, h1, ENNReal.toReal_ofReal (hF.pos _ _ hp).2.le,
    ENNReal.toReal_ofReal (hF.pos _ _ h).2.le] at h2
  have h3 : N.start (k :: σ) = N.start σ + trunkBefore (N.row σ) k := rfl
  rw [h3, trunkBefore_eq]
  constructor
  · linarith [ENNReal.toReal_nonneg (a := bef (wT (N.row σ)) (lab (N.row σ)) k)]
  · linarith

/-- The base goes up by at least the outer length. -/
lemma child_base (hF : Fills N) {k : ℕ} {σ : List ℕ} {q : ℝ × (ℝ × ℝ)} (h : N (k :: σ) = some q) :
    N.base σ + q.2.1 ≤ N.base (k :: σ) := by
  obtain ⟨p, hp⟩ := parent hF h
  have hf : ∑' j, wO (N.row σ) j ≠ ⊤ := (hF.outer σ p hp).ne
  have h2 := bef_real_le (L := lab (N.row σ)) hf k
  rw [wO_some (r := N.row σ) h, ENNReal.toReal_ofReal (hF.pos _ _ h).1.le] at h2
  have h3 : (outer (N.row σ)).toReal = (∑' j, wO (N.row σ) j).toReal := rfl
  rw [Nest.base]
  split_ifs with he
  · rw [h3, outerBefore_eq]; linarith
  · rw [outerBefore_eq, h]
    simp only [Option.map_some, Option.getD_some]
    linarith [ENNReal.toReal_nonneg (a := bef (wO (N.row σ)) (lab (N.row σ)) k)]

lemma desc_start (hF : Fills N) (τ : List ℕ) {σ : List ℕ} {p q : ℝ × (ℝ × ℝ)} (h : N (τ ++ σ) = some q) (hp : N σ = some p) :
    N.start σ ≤ N.start (τ ++ σ) ∧ N.start (τ ++ σ) + q.2.2 ≤ N.start σ + p.2.2 := by
  induction τ generalizing q with
  | nil => rw [List.nil_append, hp] at h; cases h; exact ⟨le_rfl, le_rfl⟩
  | cons k τ ih =>
    obtain ⟨r, hr⟩ := parent hF h
    have h1 := ih hr
    have h2 := child_start hF h hr
    exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

lemma desc_base (hF : Fills N) (τ : List ℕ) {σ : List ℕ} {q : ℝ × (ℝ × ℝ)} (h : N (τ ++ σ) = some q) :
    N.base σ ≤ N.base (τ ++ σ) := by
  induction τ generalizing q with
  | nil => exact le_rfl
  | cons k τ ih =>
    obtain ⟨r, hr⟩ := parent (σ := τ ++ σ) hF h
    have h2 := child_base (σ := τ ++ σ) hF h
    have := (hF.pos _ _ h).1
    exact (ih hr).trans (by rw [List.cons_append]; linarith)

/-- The interval of a bead. -/
def seg (N : Nest) (σ : List ℕ) (p : ℝ × (ℝ × ℝ)) : Set ℝ := Ico (N.start σ) (N.start σ + p.2.2)

/-- Two beads of one chain have disjoint intervals. -/
lemma sibling (hF : Fills N) {j k : ℕ} {σ : List ℕ} {p q : ℝ × (ℝ × ℝ)} (hp : N (j :: σ) = some p) (hq : N (k :: σ) = some q)
    {u : ℝ} (h1 : u ∈ seg N (j :: σ) p) (h2 : u ∈ seg N (k :: σ) q) : j = k := by
  obtain ⟨r, hr⟩ := parent hF hp
  have hf := trunk_ne_top hF hr
  have e1 : N.start (j :: σ) = N.start σ + (bef (wT (N.row σ)) (lab (N.row σ)) j).toReal := by rw [← trunkBefore_eq]; rfl
  have e2 : N.start (k :: σ) = N.start σ + (bef (wT (N.row σ)) (lab (N.row σ)) k).toReal := by rw [← trunkBefore_eq]; rfl
  simp only [seg, e1, e2, mem_Ico] at h1 h2
  rcases lt_trichotomy (lab (N.row σ) j) (lab (N.row σ) k) with h | h | h
  · have h3 := bef_real_le_bef hf h
    rw [wT_some (r := N.row σ) hp, ENNReal.toReal_ofReal (hF.pos _ _ hp).2.le] at h3
    linarith
  · exact hF.labels σ j k (by simp [hp]) (by simp [hq]) h
  · have h3 := bef_real_le_bef hf h
    rw [wT_some (r := N.row σ) hq, ENNReal.toReal_ofReal (hF.pos _ _ hq).2.le] at h3
    linarith

/-- Beads of one level have disjoint intervals. -/
lemma same_level (hF : Fills N) : ∀ {σ σ' : List ℕ} {p p' : ℝ × (ℝ × ℝ)}, σ.length = σ'.length → N σ = some p → N σ' = some p' →
    ∀ {u : ℝ}, u ∈ seg N σ p → u ∈ seg N σ' p' → σ = σ'
  | [], [], _, _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _, _, _, _ => by simp at h
  | j :: σ, k :: σ', p, p', h, hp, hp', u, hu, hu' => by
    obtain ⟨q, hq⟩ := parent hF hp
    obtain ⟨q', hq'⟩ := parent hF hp'
    have a := child_start hF hp hq
    have b := child_start hF hp' hq'
    have e : σ = σ' := same_level hF (by simpa using h) hq hq' (u := u) ⟨a.1.trans hu.1, hu.2.trans_le a.2⟩
      ⟨b.1.trans hu'.1, hu'.2.trans_le b.2⟩
    subst e
    rw [sibling hF hp hp' hu hu']

/-- If the intervals of two beads meet, the one of the higher level lies inside the other. -/
lemma nested (hF : Fills N) {σ σ' : List ℕ} {p p' : ℝ × (ℝ × ℝ)} (h : σ.length ≤ σ'.length) (hp : N σ = some p)
    (hp' : N σ' = some p') {u : ℝ} (hu : u ∈ seg N σ p) (hu' : u ∈ seg N σ' p') : ∃ τ, σ' = τ ++ σ := by
  have e := (List.take_append_drop (σ'.length - σ.length) σ').symm
  refine ⟨σ'.take (σ'.length - σ.length), ?_⟩
  have h1 : N (σ'.take (σ'.length - σ.length) ++ σ'.drop (σ'.length - σ.length)) = some p' := by rw [← e]; exact hp'
  obtain ⟨q, hq⟩ := ancestor hF h1
  have h2 := desc_start hF _ h1 hq
  rw [← e] at h2
  have : σ = σ'.drop (σ'.length - σ.length) :=
    same_level hF (by simp; omega) hp hq hu ⟨h2.1.trans hu'.1, hu'.2.trans_le h2.2⟩
  rw [← this] at e; exact e

/-! ## Almost every point lies in beads of all levels -/

lemma ae_child (hF : Fills N) : ∀ᵐ u : ℝ, ∀ σ p, N σ = some p → u ∈ seg N σ p → ∃ k q, N (k :: σ) = some q ∧ u ∈ seg N (k :: σ) q := by
  refine ae_all_iff.2 fun σ => ?_
  rcases hσ : N σ with _ | p
  · exact .of_forall fun u p h => by cases h
  have h1 : ∑' j, wT (N.row σ) j = ENNReal.ofReal p.2.2 := hF.trunk σ p hσ
  have hne : ∀ j, wT (N.row σ) j ≠ 0 → (N (j :: σ)).isSome := by
    intro j hj
    rcases h : N (j :: σ) with _ | q
    · exact absurd (by simp [wT, Nest.row, h]) hj
    · rfl
  have h2 := ae_cover (L := lab (N.row σ)) (trunk_ne_top hF hσ)
    (fun j k hj hk h => hF.labels σ j k (hne j hj) (hne k hk) h) (N.start σ)
  filter_upwards [h2] with u hu p' hp' hup
  cases hp'
  rw [h1, ENNReal.toReal_ofReal (hF.pos _ _ hσ).2.le] at hu
  obtain ⟨k, hk, hk'⟩ := hu hup
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (hne k hk)
  refine ⟨k, q, hq, ?_⟩
  rw [wT_some (r := N.row σ) hq, ENNReal.toReal_ofReal (hF.pos _ _ hq).2.le, ← trunkBefore_eq] at hk'
  exact hk'

lemma ae_level (hF : Fills N) {p : ℝ × (ℝ × ℝ)} (hp : N [] = some p) : ∀ᵐ u : ℝ, u ∈ Ico 0 p.2.2 →
    ∀ n : ℕ, ∃ σ q, σ.length = n ∧ N σ = some q ∧ u ∈ seg N σ q := by
  filter_upwards [ae_child hF] with u hu h0 n
  induction n with
  | zero => exact ⟨[], p, rfl, hp, by simpa [seg, Nest.start] using h0⟩
  | succ n ih =>
    obtain ⟨σ, q, h1, h2, h3⟩ := ih
    obtain ⟨k, q', h4, h5⟩ := hu σ q h2 h3
    exact ⟨k :: σ, q', by simp [h1], h4, h5⟩

/-- If the beads shrink, their starts are dense. -/
lemma dense_start (hF : Fills N) (hS : Shrinks N) {p : ℝ × (ℝ × ℝ)} (hp : N [] = some p) {u ε : ℝ} (hu : u ∈ Ico 0 p.2.2) (hε : 0 < ε) :
    ∃ k σ q, N (k :: σ) = some q ∧ N.start (k :: σ) ∈ Ioo u (u + ε) := by
  set d := min ε (p.2.2 - u) with hd
  have hd0 : 0 < d := lt_min hε (by linarith [hu.2])
  have hv : volume (Ioo (u + d / 2) (u + d)) ≠ 0 := by
    rw [Real.volume_Ioo]; simp; linarith
  obtain ⟨v, hv1, hv2⟩ : ∃ v ∈ Ioo (u + d / 2) (u + d), v ∈ Ico 0 p.2.2 →
      ∀ n : ℕ, ∃ σ q, σ.length = n ∧ N σ = some q ∧ v ∈ seg N σ q := by
    by_contra hcon
    push Not at hcon
    refine hv (measure_mono_null (fun v hv => ?_) (ae_level hF hp))
    obtain ⟨a, n, b⟩ := hcon v hv
    intro h
    obtain ⟨σ, q, h1, h2, h3⟩ := h a n
    exact b σ q h1 h2 h3
  have hle : d ≤ p.2.2 - u := min_le_right _ _
  have hle' : d ≤ ε := min_le_left _ _
  obtain ⟨n, hn⟩ := hS (d / 2) (by linarith)
  obtain ⟨σ, q, h1, h2, h3⟩ := hv2 ⟨by linarith [hu.1, hv1.1], by linarith [hv1.2]⟩ (n + 1)
  obtain ⟨k, σ, rfl⟩ : ∃ k σ', σ = k :: σ' := by
    cases σ with
    | nil => simp at h1
    | cons k σ => exact ⟨k, σ, rfl⟩
  have h4 := (hn _ (by omega) q h2).2
  refine ⟨k, σ, q, h2, ?_, ?_⟩
  · linarith [h3.2, hv1.1]
  · linarith [h3.1, hv1.2]

/-! ## Reading the path -/

lemma start_value {x : ℝ → ℝ} (hT : Traces N x) {k : ℕ} {σ : List ℕ} {q : ℝ × (ℝ × ℝ)} (h : N (k :: σ) = some q) :
    x (N.start (k :: σ)) = N.base (k :: σ) + if Even σ.length then 0 else (outer (N.row (k :: σ))).toReal := by
  have h1 := hT k σ q.1 q.2.1 q.2.2 h
  dsimp only at h1
  split_ifs at h1 ⊢ with he
  · rw [add_zero]; exact h1.1
  · exact h1.2.1

theorem read_one (a T : ℝ) (x y : ℝ → ℝ) (h0 : N [] = some (0, (a, T))) (hF : Fills N) (hS : Shrinks N)
    (hx : ∀ u, ContinuousWithinAt x (Ici u) u) (hy : ∀ u, ContinuousWithinAt y (Ici u) u) (hTx : Traces N x) (hTy : Traces N y) :
    EqOn x y (Ico 0 T) := by
  intro u hu
  have hfr : ∃ᶠ v in 𝓝[>] u, x v = y v := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨c, hc, hU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
    obtain ⟨k, σ, q, h1, h2⟩ := dense_start hF hS h0 (ε := c - u) hu (by linarith [show u < c from hc])
    refine ⟨_, hU (by simpa using h2), ?_⟩
    rw [start_value hTx h1, start_value hTy h1]
  have hlim : Tendsto (fun v => x v - y v) (𝓝[>] u) (𝓝 (x u - y u)) :=
    ((hx u).tendsto.sub (hy u).tendsto).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have : x u - y u = 0 := by
    by_contra hne
    obtain ⟨v, h1, h2⟩ := (hfr.and_eventually (hlim.eventually_ne hne)).exists
    exact h2 (by rw [h1, sub_self])
  linarith

end CriticalFK.P457
