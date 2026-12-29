import CriticalFK.P582Items

/-! The amplitudes of the items dominate the oscillation of every core, and the
tests of the plan imply the enlarged tests on the shell words. -/
noncomputable section
open scoped Classical BigOperators
namespace CriticalFK.P582
open S22

theorem cover_bound {I : Type*} [Fintype I] {H : ℕ} (A : I → Finset (Fin H))
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (S : Finset (Fin H))
    (hS : ∀ m ∈ S, ∃ i, m ∈ A i) (g : Fin H → ℤ) :
    |((∑ m ∈ S, g m : ℤ) : ℝ)| ≤ ∑ i, |((∑ m ∈ S.filter (· ∈ A i), g m : ℤ) : ℝ)| := by
  have h : S = Finset.univ.biUnion fun i => S.filter (· ∈ A i) := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun hm => (hS m hm).imp fun i hi => ⟨hm, hi⟩, fun ⟨i, hi⟩ => hi.1⟩
  conv_lhs => rw [h]
  rw [Finset.sum_biUnion, Int.cast_sum]
  · exact Finset.abs_sum_le_sum_abs _ _
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun m h1 h2 => ?_
    exact Finset.disjoint_left.mp (hd i j hij) (Finset.mem_filter.mp h1).2
      (Finset.mem_filter.mp h2).2

theorem coord_le_osc {n : ℕ} (v : P419.Word n) (a : Fin 2) :
    F10.oscillation (S22.shellCoordinate v a 1) ≤ P419.osc v :=
  Finset.single_le_sum (f := fun a => F10.oscillation (S22.shellCoordinate v a 1))
    (fun _ _ => P419.oscillation_nonneg _) (Finset.mem_univ a)

variable {n e k w f H : ℕ} {p : IntegrationPlan n e k w f H}

namespace Layout
variable (L : Layout p)

/-- The bin bound of both coordinates of one chunk. -/
def amount (bin : Fin k × Fin 2 → ℕ) (l : Fin k) : ℝ :=
  ((2 : ℝ) ^ bin (l, 0) + (2 : ℝ) ^ bin (l, 1)) * F10.chunkScale (L.chunk l).card

/-- What a core reads directly: its rest, its own chunks (through bins) and moves. -/
def direct (bin : Fin k × Fin 2 → ℕ) (i : Fin w) (x : P419.Word H) : ℝ :=
  P419.osc (word (L.rest i) x) + (∑ l, if L.ownsChunk i l then L.amount bin l else 0) +
    ∑ t, if L.ownsForced i t then |((x (p.forcedTime t)).2 : ℝ)| else 0

def shell (i : Fin w) (x : P419.Word H) : ℝ :=
  P419.osc (word (L.right i) x) + P419.osc (word (L.left i) x)

def InBins (bin : Fin k × Fin 2 → ℕ) (x : P419.Word H) : Prop :=
  ∀ l a, F10.InRangeBin (F10.chunkScale (L.chunk l).card)
    (F10.oscillation (S22.shellCoordinate (word (L.chunk l) x) a 1)) (bin (l, a))

abbrev bound (bin : Fin k × Fin 2 → ℕ) (i : Fin w) (x : P419.Word H) : ℝ :=
  coreSum L.below (L.direct bin) L.shell Finset.univ i x

variable {L}

theorem chunk_card (l : Fin k) : (L.chunk l).card = L.xr l - L.xl l :=
  card_moves (L.chunkH l)

theorem chunkScale_ge (l : Fin k) : 1 ≤ F10.chunkScale (L.chunk l).card := by
  have h4 : 4 ≤ (L.chunk l).card := by
    rw [chunk_card]; have := L.chunkLen l; omega
  have h4' : (4 : ℝ) ≤ (L.chunk l).card := by exact_mod_cast h4
  have hlog : 2 * Real.log 2 ≤ Real.log (L.chunk l).card := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← h]; exact Real.log_le_log (by norm_num) h4'
  have h2 := Real.log_two_gt_d9
  have hpi : Real.pi ^ 2 ≤ 10 := by
    have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
  have hpi0 : 0 < Real.pi ^ 2 := by positivity
  unfold F10.chunkScale
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hpi0]
  nlinarith

theorem amount_nonneg (bin) (l : Fin k) : 0 ≤ L.amount bin l :=
  mul_nonneg (by positivity) (zero_le_one.trans (chunkScale_ge l))

theorem direct_nonneg (bin) (i : Fin w) (x) : 0 ≤ L.direct bin i x := by
  refine add_nonneg (add_nonneg (P419.osc_nonneg _) (Finset.sum_nonneg fun l _ => ?_))
    (Finset.sum_nonneg fun t _ => ?_)
  · split_ifs
    · exact amount_nonneg _ _
    · exact le_rfl
  · split_ifs <;> positivity

theorem shell_nonneg (i : Fin w) (x) : 0 ≤ L.shell i x :=
  add_nonneg (P419.osc_nonneg _) (P419.osc_nonneg _)

variable {r₀ κ : ℝ}

theorem segment_bound (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) {bin} {x : P419.Word H}
    (hx : L.InBins bin x) (i : Fin w) {t u : ℕ} (ht : L.cl i ≤ t) (htu : t ≤ u)
    (hu : u ≤ L.cr i) (a : Fin 2) :
    |((P419.pos x a u - P419.pos x a t : ℤ) : ℝ)| ≤ L.bound bin i x := by
  have hinj : Function.Injective p.forcedTime := hv.2.2.2.2.2.2.2.2.1
  rw [pos_diff x a htu]
  have hcore (m : Fin H) (hm : m ∈ moves H t u) : m ∈ moves H (L.cl i) (L.cr i) := by
    rw [mem_moves] at hm ⊢; omega
  refine (cover_bound L.item (fun _ _ => item_disjoint hinj) _
    (fun m hm => item_cover hv h0 (hcore m hm)) _).trans ?_
  have hseg (A : Finset (Fin H)) : |((∑ m ∈ (moves H t u).filter (· ∈ A), letter x a m : ℤ) : ℝ)| ≤
      F10.oscillation (S22.shellCoordinate (word A x) a 1) := by
    refine le_of_eq_of_le ?_ (segment_le A x a htu)
    congr 3
    ext m
    simp only [Finset.mem_filter, mem_moves, and_comm]
  have hzero (A : Finset (Fin H)) (h : ∀ m ∈ moves H t u, m ∉ A) :
      |((∑ m ∈ (moves H t u).filter (· ∈ A), letter x a m : ℤ) : ℝ)| = 0 := by
    rw [Finset.filter_eq_empty_iff.mpr fun m hm => h m hm]; simp
  have hW (i) : L.wl i ≤ L.cl i ∧ L.cl i ≤ L.cr i ∧ L.cr i ≤ L.wr i :=
    ⟨(L.isWin i).h1, (L.isWin i).h2, (L.isWin i).h3⟩
  simp only [Fintype.sum_sum_type, item]
  have hR : ∑ j, |((∑ m ∈ (moves H t u).filter (· ∈ L.right j), letter x a m : ℤ) : ℝ)| ≤
      ∑ j ∈ Finset.univ.filter (L.below · i), P419.osc (word (L.right j) x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · exact (hseg _).trans (coord_le_osc _ a)
    · refine (hzero _ fun m hm hm' => h ?_).le
      have h1 := hcore m hm
      simp only [right, mem_moves] at h1 hm'
      have := hW i; have := hW j
      rcases nest (L := L) (i := j) (j := i) (m := m.val) (by omega) (by omega) with h | h | h
      · subst h; omega
      · exact h
      · have := h.2; omega
  have hLe : ∑ j, |((∑ m ∈ (moves H t u).filter (· ∈ L.left j), letter x a m : ℤ) : ℝ)| ≤
      ∑ j ∈ Finset.univ.filter (L.below · i), P419.osc (word (L.left j) x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · exact (hseg _).trans (coord_le_osc _ a)
    · refine (hzero _ fun m hm hm' => h ?_).le
      have h1 := hcore m hm
      simp only [left, mem_moves] at h1 hm'
      have := hW i; have := hW j
      rcases nest (L := L) (i := j) (j := i) (m := m.val) (by omega) (by omega) with h | h | h
      · subst h; omega
      · exact h
      · have := h.2; omega
  have hE : ∑ j, |((∑ m ∈ (moves H t u).filter (· ∈ L.rest j), letter x a m : ℤ) : ℝ)| ≤
      ∑ j ∈ L.under i, P419.osc (word (L.rest j) x) := by
    rw [under, Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · exact (hseg _).trans (coord_le_osc _ a)
    · refine (hzero _ fun m hm hm' => h ?_).le
      have h1 := hcore m hm
      simp only [rest, Finset.mem_filter, mem_moves] at h1 hm'
      have := hW i; have := hW j
      rcases nest (L := L) (i := j) (j := i) (m := m.val) (by omega) (by omega) with h | h | h
      · exact .inl h
      · exact .inr h
      · exact absurd (by omega) (hm'.2.2.2 i h)
  have hC : ∑ l, |((∑ m ∈ (moves H t u).filter (· ∈ L.chunk l), letter x a m : ℤ) : ℝ)| ≤
      ∑ j ∈ L.under i, ∑ l, if L.ownsChunk j l then L.amount bin l else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l _ => ?_
    have hnn : ∀ j ∈ L.under i, 0 ≤ if L.ownsChunk j l then L.amount bin l else 0 := by
      intro j _; split_ifs
      · exact amount_nonneg _ _
      · exact le_rfl
    by_cases h : ∃ m ∈ moves H t u, m ∈ L.chunk l
    · obtain ⟨m, hm, hm'⟩ := h
      have h1 := hcore m hm
      simp only [chunk, mem_moves] at h1 hm'
      have := hW i
      have hin : L.cl i ≤ L.xl l ∧ L.xr l ≤ L.cr i := by
        rcases L.chunkWin l i with h | h | h
        · omega
        · omega
        · exact h
      obtain ⟨j, hj, hj1, hj2⟩ := finest hv h0 (i := i)
        (fun j => L.cl j ≤ L.xl l ∧ L.xr l ≤ L.cr j) hin
      refine le_trans ?_ (Finset.single_le_sum hnn hj)
      rw [ite_eq_left ⟨hj1, hj2⟩]
      refine (hseg _).trans ((hx l a).1.trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (chunkScale_ge l))
      have h2 (b : Fin 2) : (0 : ℝ) ≤ 2 ^ bin (l, b) := by positivity
      fin_cases a
      · exact le_add_of_nonneg_right (h2 1)
      · exact le_add_of_nonneg_left (h2 0)
    · rw [hzero _ fun m hm hm' => h ⟨m, hm, hm'⟩]
      exact Finset.sum_nonneg hnn
  have hF : ∑ q, |((∑ m ∈ (moves H t u).filter (· ∈ ({p.forcedTime q} : Finset (Fin H))),
      letter x a m : ℤ) : ℝ)| ≤
      ∑ j ∈ L.under i, ∑ q, if L.ownsForced j q then |((x (p.forcedTime q)).2 : ℝ)| else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q _ => ?_
    have hnn : ∀ j ∈ L.under i, 0 ≤ if L.ownsForced j q
        then |((x (p.forcedTime q)).2 : ℝ)| else 0 := by
      intro j _; split_ifs <;> positivity
    by_cases h : p.forcedTime q ∈ moves H t u
    · have h1 := hcore _ h
      obtain ⟨j, hj, hj1, hj2⟩ := finest hv h0 (i := i)
        (fun j => L.cl j ≤ (p.forcedTime q).val ∧ (p.forcedTime q).val < L.cr j)
        (mem_moves.mp h1)
      refine le_trans ?_ (Finset.single_le_sum hnn hj)
      rw [ite_eq_left ⟨hj1, hj2⟩]
      have h2 : (moves H t u).filter (· ∈ ({p.forcedTime q} : Finset (Fin H))) =
          {p.forcedTime q} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun hm => ⟨hm ▸ h, hm⟩⟩
      rw [h2, Finset.sum_singleton]
      unfold letter S22.shellCoordinate
      split_ifs <;> simp
    · rw [hzero _ fun m hm hm' => h (by
        rw [Finset.mem_singleton] at hm'; subst hm'; exact hm)]
      exact Finset.sum_nonneg hnn
  have hunder : L.under i = insert i (Finset.univ.filter (L.below · i)) := by
    ext j; simp [under]
  have hnot : i ∉ Finset.univ.filter (L.below · i) :=
    fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hsum : L.bound bin i x = ∑ j ∈ L.under i, L.direct bin j x +
      ∑ j ∈ Finset.univ.filter (L.below · i), L.shell j x := by
    unfold bound coreSum
    rw [hunder, Finset.sum_insert hnot, Finset.sum_add_distrib, add_assoc]
  rw [hsum]
  unfold direct shell
  simp only [Finset.sum_add_distrib]
  refine (add_le_add hR (add_le_add hLe (add_le_add hE (add_le_add hC hF)))).trans (le_of_eq ?_)
  ring

/-- The heights of the paper's raw word, read in the encoded word. -/
theorem wordHeight_eq (X : Fin H → S08.RawMove) (t : ℤ) (a : Fin 2) :
    wordHeight X t a = (P419.pos (shellEncoding X) a t.toNat : ℝ) := by
  have h : shellEncoding X = P421.wordCode H X := by
    funext m
    rcases h : X m with ⟨s, z⟩
    cases s <;> simp [shellEncoding, P421.wordCode, P421.moveCode, P421.sideCode, h]
  rw [h]
  exact (P421.shellCoordinate_sum X a t.toNat).symm

theorem windowOscillation_le (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) {bin}
    {X : Fin H → S08.RawMove} (hx : L.InBins bin (shellEncoding X)) (i : Fin w) :
    windowOscillation X (p.core i) ≤ L.bound bin i (shellEncoding X) := by
  have hn : 0 ≤ L.bound bin i (shellEncoding X) :=
    coreSum_nonneg (direct_nonneg bin) shell_nonneg _ _ _
  refine csSup_le ⟨0, by simp⟩ ?_
  rintro z (hz | ⟨a, t, ht, u, hu, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hz]; exact hn
  · rw [(L.isWin i).core] at ht hu
    rw [wordHeight_eq, wordHeight_eq]
    rcases le_total t u with h | h
    · rw [abs_sub_comm]
      have := segment_bound hv h0 hx i (t := t.toNat) (u := u.toNat) (by omega) (by omega)
        (by omega) a
      rwa [Int.cast_sub] at this
    · have := segment_bound hv h0 hx i (t := u.toNat) (u := t.toNat) (by omega) (by omega)
        (by omega) a
      rwa [Int.cast_sub] at this

variable (L) in
/-- The enlarged test of one window, read in its two shell words. -/
def Test (A c : ℝ) (i : Fin w) (d : ℝ) (x : P419.Word H) : Prop :=
  if (p.tests i).singular then c * p.scales.P (p.tests i).level ≤ d
  else Surv (p.tests i).bits (d + A * p.scales.P ((p.tests i).level + 1))
    (word (L.right i) x) (word (L.left i) x)

theorem partialSum_neg {m : ℕ} (v : P419.Word m) (a : Fin 2) (t : ℕ) :
    F10.partialSum (S22.shellCoordinate v a (-1)) t = -P419.pos v a t := by
  unfold P419.pos F10.partialSum S22.shellCoordinate
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem test_of_passes (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) {bin} {A c : ℝ}
    {X : Fin H → S08.RawMove} (hx : L.InBins bin (shellEncoding X)) (i : Fin w)
    (hp : p.passes A c X i) :
    L.Test A c i (L.bound bin i (shellEncoding X)) (shellEncoding X) := by
  have hD := windowOscillation_le hv h0 hx i
  have hw := L.isWin i
  have := hw.h1; have := hw.h2; have := hw.h3; have := hw.h4
  unfold IntegrationPlan.passes at hp
  unfold Test
  by_cases hs : (p.tests i).singular = true
  · simp only [hs, ite_true] at hp ⊢
    exact hp.trans hD
  simp only [hs, ite_false, Bool.false_eq_true] at hp ⊢
  intro b hb
  have hp := hp b hb
  split_ifs with hb0
  · simp only [hb0, ite_true] at hp
    rw [hw.anchor0] at hp
    intro t ht
    rw [right, card_moves hw.h4] at ht
    have h1 := hp (L.cr i + t : ℕ) ((hw.win _).mpr (by omega)) (by omega)
    rw [wordHeight_eq, wordHeight_eq, Int.toNat_natCast, Int.toNat_natCast] at h1
    have h2 := pos_moves (shellEncoding X) b.2 (p := L.cr i) (t := L.cr i + t) (by omega)
      (show _ ≤ L.wr i by omega) hw.h4
    rw [Nat.add_sub_cancel_left] at h2
    change _ ≤ (P419.pos (word (L.right i) (shellEncoding X)) b.2 t : ℝ)
    rw [right, h2, Int.cast_sub]
    linarith
  · have hb1 : b.1 = 1 := by
      rcases b with ⟨d, a⟩; fin_cases d <;> simp_all
    simp only [hb0, ite_false] at hp
    rw [hb1, hw.anchor1 b hb hb0] at hp
    intro t ht
    rw [left, card_moves (by omega)] at ht
    have h1 := hp (L.cl i - t : ℕ) ((hw.win _).mpr (by omega)) (by omega)
    rw [wordHeight_eq, wordHeight_eq, Int.toNat_natCast, Int.toNat_natCast] at h1
    have hc : (moves H (L.wl i) (L.cl i)).card = L.cl i - L.wl i := card_moves (by omega)
    have h2 := pos_moves (shellEncoding X) b.2 (p := L.wl i) (t := L.cl i - t) (by omega)
      (show _ ≤ L.cl i by omega) (by omega)
    have h3 := pos_moves (shellEncoding X) b.2 (p := L.wl i) (t := L.cl i) (by omega)
      (show _ ≤ L.cl i by omega) (by omega)
    rw [← hc] at h3
    rw [show L.cl i - t - L.wl i = (moves H (L.wl i) (L.cl i)).card - t by omega] at h2
    rw [partialSum_neg, pos_reverse _ _ (by rw [left, hc]; exact ht), left, h3, h2]
    push_cast
    linarith

end Layout
end CriticalFK.P582
