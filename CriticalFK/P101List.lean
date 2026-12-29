import CriticalFK.P101Window
import CriticalFK.S05Statements5

/-! P101: `S05.ThresholdListRegularity`. The chronological list of the large jumps is the limit of the lists read on
finer and finer grids, and these are functions of finitely many events of `P101Window`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P101
open CriticalFK.S05

variable {M : ℝ≥0} {ε : ℝ}

theorem ord {a b : ℝ≥0 × Bool} : jumpOrder a b = true ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2 = false ∨ b.2 = true)) := by
  unfold jumpOrder
  split_ifs with h <;> simp [h]

theorem ord_trans (a b c : ℝ≥0 × Bool) (h : jumpOrder a b = true) (h' : jumpOrder b c = true) : jumpOrder a c = true := by
  obtain ⟨a, i⟩ := a; obtain ⟨b, j⟩ := b; obtain ⟨c, k⟩ := c
  rw [ord] at *
  dsimp only at *
  rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl h
  · exact Or.inl h'
  · refine Or.inr ⟨rfl, ?_⟩
    cases i <;> cases j <;> cases k <;> simp_all

theorem ord_total (a b : ℝ≥0 × Bool) : (jumpOrder a b || jumpOrder b a) = true := by
  obtain ⟨a, i⟩ := a; obtain ⟨b, j⟩ := b
  rw [Bool.or_eq_true, ord, ord]
  dsimp only
  rcases lt_trichotomy a b with h | rfl | h
  · exact Or.inl (Or.inl h)
  · cases i <;> cases j <;> simp
  · exact Or.inr (Or.inl h)

theorem ord_antisymm {a b : ℝ≥0 × Bool} (h : jumpOrder a b = true) (h' : jumpOrder b a = true) : a = b := by
  obtain ⟨a, i⟩ := a; obtain ⟨b, j⟩ := b
  rw [ord] at *
  dsimp only at *
  rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨h1, h'⟩
  · exact absurd h h'.not_gt
  · exact absurd h1 h.ne'
  · exact absurd h' (lt_irrefl _)
  · cases i <;> cases j <;> simp_all

theorem mem_list (z : LengthPath) (M : ℝ≥0) (hε : 0 < ε) (p : ℝ≥0 × Bool) : p ∈ thresholdList z M ε ↔ p ∈ jumpWindow z M ε := by
  rw [thresholdList, dite_eq_left (window_finite z M hε), List.mem_mergeSort, Finset.mem_toList, Finite.mem_toFinset]

theorem nodup_list (z : LengthPath) (M : ℝ≥0) (hε : 0 < ε) : (thresholdList z M ε).Nodup := by
  rw [thresholdList, dite_eq_left (window_finite z M hε), List.nodup_mergeSort]
  exact Finset.nodup_toList _

theorem sorted_list (z : LengthPath) (M : ℝ≥0) (hε : 0 < ε) :
    (thresholdList z M ε).Pairwise fun a b => jumpOrder a b = true := by
  rw [thresholdList, dite_eq_left (window_finite z M hε)]
  exact List.pairwise_mergeSort ord_trans ord_total _

/-! ## Lists read on a grid -/

def base (n : ℕ) : List (ℕ × Bool) := (List.range (n + 1)).flatMap fun j => [(j, false), (j, true)]

def Cell (h : ℝ≥0) (ε : ℝ) (c : ℕ × Bool) (z : LengthPath) : Prop :=
  ∃ u ∈ Ioc ((c.1 : ℝ≥0) * h) (((c.1 + 1 : ℕ) : ℝ≥0) * h), ε < |sideValue (jump z u) c.2|

def pt (h : ℝ≥0) (c : ℕ × Bool) : ℝ≥0 × Bool := (((c.1 + 1 : ℕ) : ℝ≥0) * h, c.2)

def rd (h : ℝ≥0) (p : ℝ≥0 × Bool) : ℝ≥0 × Bool := ((⌈p.1 / h⌉₊ : ℝ≥0) * h, p.2)

def gridList (M : ℝ≥0) (ε : ℝ) (n : ℕ) (z : LengthPath) : List (ℝ≥0 × Bool) :=
  ((base n).filter fun c => decide (Cell (grid M n) ε c z)).map (pt (grid M n))

theorem mem_base {n : ℕ} {c : ℕ × Bool} : c ∈ base n ↔ c.1 ≤ n := by
  obtain ⟨j, i⟩ := c
  simp only [base, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> omega
  · intro h
    refine ⟨j, by omega, ?_⟩
    cases i <;> simp

theorem base_strict (n : ℕ) : (base n).Pairwise fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 = false ∧ b.2 = true) := by
  rw [base, List.pairwise_flatMap]
  refine ⟨fun j _ => by simp, List.pairwise_lt_range.imp fun {a b} hab => ?_⟩
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  left
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact hab

theorem grid_pos (hM : 0 < M) (n : ℕ) : 0 < grid M n := by unfold grid; positivity

theorem grid_mul (M : ℝ≥0) (n : ℕ) : ((n + 1 : ℕ) : ℝ≥0) * grid M n = M := by
  unfold grid; push_cast; field_simp

theorem tendsto_grid (M : ℝ≥0) : Tendsto (fun n => (grid M n : ℝ)) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M : ℝ)
  rw [mul_zero] at this
  exact this.congr fun n => by simp [grid, div_eq_mul_inv]

theorem gridList_sorted (hM : 0 < M) (n : ℕ) (z : LengthPath) :
    (gridList M ε n z).Pairwise fun a b => jumpOrder a b = true ∧ a ≠ b := by
  rw [gridList, List.pairwise_map]
  refine ((base_strict n).filter _).imp fun {a b} hab => ?_
  have h0 := grid_pos hM n
  rcases hab with h | ⟨h1, h2, h3⟩
  · have : ((a.1 + 1 : ℕ) : ℝ≥0) * grid M n < ((b.1 + 1 : ℕ) : ℝ≥0) * grid M n :=
      mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ h) h0
    exact ⟨ord.2 (Or.inl this), fun e => this.ne (congrArg Prod.fst e)⟩
  · refine ⟨ord.2 (Or.inr ⟨?_, Or.inl h2⟩), fun e => ?_⟩
    · simp only [pt, h1]
    · have := congrArg Prod.snd e
      simp [pt, h2, h3] at this

theorem ceil_iff {h : ℝ≥0} (h0 : 0 < h) (u : ℝ≥0) (j : ℕ) :
    u ∈ Ioc ((j : ℝ≥0) * h) (((j + 1 : ℕ) : ℝ≥0) * h) ↔ ⌈u / h⌉₊ = j + 1 := by
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero j), mem_Ioc, lt_div_iff₀ h0, div_le_iff₀ h0, Nat.succ_eq_add_one, Nat.add_sub_cancel]

theorem mem_gridList (hM : 0 < M) (n : ℕ) (z : LengthPath) (q : ℝ≥0 × Bool) :
    q ∈ gridList M ε n z ↔ ∃ p ∈ jumpWindow z M ε, rd (grid M n) p = q := by
  have h0 := grid_pos hM n
  simp only [gridList, List.mem_map, List.mem_filter, mem_base, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j, i⟩, ⟨hj, u, hu, hz⟩, rfl⟩
    refine ⟨(u, i), ⟨⟨zero_le.trans_lt hu.1, hu.2.trans ?_⟩, hz⟩, ?_⟩
    · conv_rhs => rw [← grid_mul M n]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hj) zero_le
    · simp only [rd, pt, (ceil_iff h0 u j).1 hu]
  · rintro ⟨⟨u, i⟩, ⟨⟨hu0, huM⟩, hz⟩, rfl⟩
    dsimp only at hu0 huM hz
    have h1 : 0 < ⌈u / grid M n⌉₊ := Nat.ceil_pos.2 (div_pos hu0 h0)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
    refine ⟨(j, i), ⟨?_, u, (ceil_iff h0 u j).2 hj, hz⟩, ?_⟩
    · have h2 : ⌈u / grid M n⌉₊ ≤ n + 1 := by
        rw [Nat.ceil_le, div_le_iff₀ h0, grid_mul]; exact huM
      show j ≤ n
      omega
    · simp only [rd, pt, hj, Nat.succ_eq_add_one]

theorem gridList_eq (hM : 0 < M) (hε : 0 < ε) (z : LengthPath) :
    ∀ᶠ n in atTop, gridList M ε n z = (thresholdList z M ε).map (rd (grid M n)) := by
  have hfin := window_finite z M hε
  have h1 : ∀ᶠ n in atTop, ∀ p ∈ jumpWindow z M ε, ∀ q ∈ jumpWindow z M ε, p.1 < q.1 → (grid M n : ℝ) < (q.1 : ℝ) - p.1 := by
    refine (eventually_all_finite hfin).2 fun p _ => (eventually_all_finite hfin).2 fun q _ => ?_
    by_cases h : p.1 < q.1
    · have : (0 : ℝ) < (q.1 : ℝ) - p.1 := sub_pos.2 (by exact_mod_cast h)
      filter_upwards [(tendsto_grid M).eventually (gt_mem_nhds this)] with n hn _ using hn
    · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [h1] with n hn
  have h0 := grid_pos hM n
  have hlt : ∀ p ∈ jumpWindow z M ε, ∀ q ∈ jumpWindow z M ε, p.1 < q.1 → (rd (grid M n) p).1 < (rd (grid M n) q).1 := by
    intro p hp q hq h
    refine mul_lt_mul_of_pos_right (Nat.cast_lt.2 ?_) h0
    have h2 : p.1 + grid M n < q.1 := by
      have := hn p hp q hq h
      have h3 : (p.1 : ℝ) + grid M n < q.1 := by linarith
      exact_mod_cast h3
    have h4 : (⌈p.1 / grid M n⌉₊ : ℝ≥0) < q.1 / grid M n := by
      refine (Nat.ceil_lt_add_one zero_le).trans ?_
      rw [lt_div_iff₀ h0, add_mul, div_mul_cancel₀ _ h0.ne', one_mul]
      exact h2
    exact_mod_cast h4.trans_le (Nat.le_ceil _)
  have hinj : ∀ p ∈ thresholdList z M ε, ∀ q ∈ thresholdList z M ε, rd (grid M n) p = rd (grid M n) q → p = q := by
    intro p hp q hq e
    rw [mem_list z M hε] at hp hq
    have e1 : (rd (grid M n) p).1 = (rd (grid M n) q).1 := congrArg Prod.fst e
    have e2 : (rd (grid M n) p).2 = (rd (grid M n) q).2 := congrArg Prod.snd e
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact absurd e1 (hlt p hp q hq h).ne
    · exact Prod.ext h e2
    · exact absurd e1 (hlt q hq p hp h).ne'
  refine List.Perm.eq_of_pairwise (le := fun a b => jumpOrder a b = true) (fun a b _ _ => ord_antisymm)
    ((gridList_sorted hM n z).imp And.left) ?_ ?_
  · rw [List.pairwise_map]
    refine (sorted_list z M hε).imp_of_mem fun {p q} hp hq h => ?_
    rw [mem_list z M hε] at hp hq
    rcases ord.1 h with h | ⟨h2, h3⟩
    · exact ord.2 (Or.inl (hlt p hp q hq h))
    · exact ord.2 (Or.inr ⟨by simp only [rd, h2], h3⟩)
  · refine (List.perm_ext_iff_of_nodup ((gridList_sorted hM n z).imp And.right) ((nodup_list z M hε).map_on ?_)).2 fun q => ?_
    · exact hinj
    · rw [mem_gridList hM, List.mem_map]
      simp only [mem_list z M hε]

/-! ## Measurability -/

theorem measurable_filter {Ω ι : Type*} [MeasurableSpace Ω] (E : ι → Ω → Prop) (B : List ι)
    (hE : ∀ c ∈ B, MeasurableSet {z | E c z}) :
    Measurable[_, ⊤] fun z => B.filter fun c => decide (E c z) := by
  let _ : MeasurableSpace (List ι) := ⊤
  induction B with
  | nil => exact measurable_const
  | cons c B ih =>
    have h1 := ih fun c' hc' => hE c' (List.mem_cons_of_mem _ hc')
    have h2 : (fun z => (c :: B).filter fun c => decide (E c z)) =
        fun z => if E c z then c :: B.filter (fun c => decide (E c z)) else B.filter fun c => decide (E c z) := by
      funext z
      rw [List.filter_cons]
      simp only [decide_eq_true_eq]
    rw [h2]
    exact Measurable.ite (hE c List.mem_cons_self) ((measurable_from_top (f := fun l => c :: l)).comp h1) h1

theorem measurable_gridList (hε : 0 < ε) (n : ℕ) : Measurable[prefixSigma M, ⊤] (gridList M ε n) := by
  let _ : MeasurableSpace LengthPath := prefixSigma M
  refine @Measurable.comp LengthPath (List (ℕ × Bool)) (List (ℝ≥0 × Bool)) _ ⊤ ⊤ (fun l => l.map (pt (grid M n))) _ (@measurable_from_top _ _ ⊤ _)
    (measurable_filter (fun c z => Cell (grid M n) ε c z) (base n) fun c hc => ?_)
  refine measurableSet_jump _ ?_ hε c.2
  conv_rhs => rw [← grid_mul M n]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (mem_base.1 hc)) zero_le

theorem tendsto_rd (hM : 0 < M) (p : ℝ≥0 × Bool) : Tendsto (fun n => rd (grid M n) p) atTop (𝓝 p) := by
  suffices h : Tendsto (fun n => (⌈p.1 / grid M n⌉₊ : ℝ≥0) * grid M n) atTop (𝓝 p.1) from h.prodMk_nhds tendsto_const_nhds
  rw [← NNReal.tendsto_coe]
  have h1 := (tendsto_grid M).const_add (p.1 : ℝ)
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => ?_) fun n => ?_
  · have := (div_le_iff₀ (grid_pos hM n)).1 (Nat.le_ceil (p.1 / grid M n))
    exact_mod_cast this
  · have h2 := (Nat.ceil_lt_add_one (zero_le : 0 ≤ p.1 / grid M n)).le
    have h3 := mul_le_mul_of_nonneg_right h2 (zero_le : 0 ≤ grid M n)
    rw [add_mul, div_mul_cancel₀ _ (grid_pos hM n).ne', one_mul] at h3
    exact_mod_cast h3

theorem measurable_list (hε : 0 < ε) : Measurable[prefixSigma M] fun z => thresholdList z M ε := by
  let _ : MeasurableSpace LengthPath := prefixSigma M
  rcases eq_or_ne M 0 with rfl | hM0
  · have : (fun z => thresholdList z 0 ε) = fun _ => [] := by
      funext z
      refine List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_
      have := ((mem_list z 0 hε p).1 hp).1
      exact absurd this.2 (not_le.2 this.1)
    rw [this]; exact measurable_const
  have hM : 0 < M := pos_iff_ne_zero.2 hM0
  refine measurable_comap_iff.2 (measurable_pi_iff.2 fun i => ?_)
  show Measurable fun z => (thresholdList z M ε)[i]?
  have hg : ∀ {Y : Type} [MeasurableSpace Y] (n : ℕ) (f : List (ℝ≥0 × Bool) → Y), Measurable fun z => f (gridList M ε n z) :=
    fun n f => (measurable_from_top (f := f)).comp (measurable_gridList hε n)
  have hnone : MeasurableSet {z : LengthPath | (thresholdList z M ε)[i]? = none} := by
    have e : {z : LengthPath | (thresholdList z M ε)[i]? = none} =
        ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {z : LengthPath | decide ((gridList M ε n z)[i]? = none) = true} := by
      ext z
      simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, decide_eq_true_eq]
      have h := gridList_eq hM hε z
      constructor
      · intro hz
        obtain ⟨N, hN⟩ := eventually_atTop.1 h
        exact ⟨N, fun n hn => by rw [hN n hn, List.getElem?_map, hz]; rfl⟩
      · rintro ⟨N, hN⟩
        obtain ⟨n, h1, h2⟩ := (h.and (eventually_ge_atTop N)).exists
        have := hN n h2
        rw [h1, List.getElem?_map, Option.map_eq_none_iff] at this
        exact this
    rw [e]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      hg n (fun l => decide (l[i]? = none)) (measurableSet_singleton true)
  have hval : Measurable fun z : LengthPath => ((thresholdList z M ε)[i]?).getD (0, false) := by
    refine measurable_of_tendsto_metrizable (f := fun n z => ((gridList M ε n z)[i]?).getD (0, false))
      (fun n => hg n fun l => (l[i]?).getD (0, false)) (tendsto_pi_nhds.2 fun z => ?_)
    refine Tendsto.congr' (f₁ := fun n => (((thresholdList z M ε).map (rd (grid M n)))[i]?).getD (0, false))
      ((gridList_eq hM hε z).mono fun n hn => by
        show _ = ((gridList M ε n z)[i]?).getD (0, false)
        rw [hn]) ?_
    simp only [List.getElem?_map]
    cases (thresholdList z M ε)[i]? with
    | none => exact tendsto_const_nhds
    | some p => exact tendsto_rd hM p
  refine measurable_generateFrom fun B hB => ?_
  rcases hB with rfl | ⟨A, hA, rfl⟩
  · exact hnone
  · have e : (fun z : LengthPath => (thresholdList z M ε)[i]?) ⁻¹' (some '' A) =
        {z : LengthPath | (thresholdList z M ε)[i]? = none}ᶜ ∩ (fun z => ((thresholdList z M ε)[i]?).getD (0, false)) ⁻¹' A := by
      ext z
      simp only [mem_preimage, mem_image, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
      cases (thresholdList z M ε)[i]? with
      | none => simp
      | some p => simp
    rw [e]
    exact hnone.compl.inter (hval hA)

theorem ThresholdListRegularity_of : CriticalFK.S05.ThresholdListRegularity := fun M _ hε =>
  ⟨fun z => window_finite z M hε, measurable_list hε, fun z => ⟨nodup_list z M hε, mem_list z M hε⟩⟩

end CriticalFK.P101
#print axioms CriticalFK.P101.ThresholdListRegularity_of
