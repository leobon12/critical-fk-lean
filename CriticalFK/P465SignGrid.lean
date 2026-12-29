import CriticalFK.P465SignLoop
import CriticalFK.P465Sign
import CriticalFK.P465Record

/-! P465: **the first separation on a grid of stages** (deterministic). `Tog`: the points are in one cell. If the mesh is small then no stage
separates the points and has all of them in completed loops: the loops are finished one at a time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S44 S10
open S07 (SignedRecord geometricMarks)
open S05 (parentTrace)

/-- The points are in one cell. -/
def Tog (z : ℕ → ℂ) (S : Finset ℕ) (A : Layer) : Prop :=
  (∀ k ∈ S, z k ∈ P201.off dWin A) ∧ ∀ k ∈ S, ∀ l ∈ S, P201.ix (P201.off dWin A) (z k) = P201.ix (P201.off dWin A) (z l)

/-- One of the points is in a cell of value `c`. -/
def Nc (c : ℝ) (z : ℕ → ℂ) (S : Finset ℕ) (A : Layer) : Prop :=
  ∃ k ∈ S, z k ∈ P201.off dWin A ∧ A.label (P201.ix (P201.off dWin A) (z k)) = c

variable {c : ℝ} {z : ℕ → ℂ} {S : Finset ℕ} {x y : ℂ}

theorem off_meas (w : ℂ) : MeasurableSet {A : Layer | w ∈ P201.off dWin A} := P201.meas_mem3 P201.meas_offU measurable_const

theorem ixo_meas (w : ℂ) : Measurable fun A : Layer => P201.ix (P201.off dWin A) w := P201.meas_ix2 P201.meas_offU measurable_const

theorem tog_meas (z : ℕ → ℂ) (S : Finset ℕ) : MeasurableSet {A | Tog z S A} := by
  have e : {A | Tog z S A} = (⋂ k ∈ S, {A | z k ∈ P201.off dWin A}) ∩
      ⋂ k ∈ S, ⋂ l ∈ S, {A | P201.ix (P201.off dWin A) (z k) = P201.ix (P201.off dWin A) (z l)} := by
    ext A; simp only [Tog, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact (S.measurableSet_biInter fun k _ => off_meas _).inter
    (S.measurableSet_biInter fun k _ => S.measurableSet_biInter fun l _ => measurableSet_eq_fun (ixo_meas _) (ixo_meas _))

theorem lab_meas (w : ℂ) : Measurable fun A : Layer => A.label (P201.ix (P201.off dWin A) w) :=
  P201.meas_diag (i := fun A : Layer => P201.ix (P201.off dWin A) w) (f := fun n A => A.label n) (ixo_meas w) P201.meas_lab

theorem nc_meas (c : ℝ) (z : ℕ → ℂ) (S : Finset ℕ) : MeasurableSet {A | Nc c z S A} := by
  have e : {A | Nc c z S A} = ⋃ k ∈ S, ({A | z k ∈ P201.off dWin A} ∩ {A | A.label (P201.ix (P201.off dWin A) (z k)) = c}) := by
    ext A; simp only [Nc, mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
  rw [e]
  exact S.measurableSet_biUnion fun k _ => (off_meas _).inter (measurableSet_eq_fun (lab_meas _) measurable_const)

theorem off_anti {A A' : Layer} (h : A.trace ⊆ A'.trace) : P201.off dWin A' ≤ P201.off dWin A := fun _ hw => ⟨hw.1, fun k => hw.2 (h k)⟩

/-- Together at a later stage, together before. -/
theorem Tog.anti {A A' : Layer} (h : A.trace ⊆ A'.trace) (H : Tog z S A') : Tog z S A :=
  ⟨fun k hk => off_anti h (H.1 k hk), fun k hk l hl =>
    ix_map (F := id) continuousOn_id (fun _ hw => off_anti h hw) (H.1 k hk) (H.1 l hl) (H.2 k hk l hl)⟩

theorem tog_congr {A A' : Layer} (h : A.trace = A'.trace) : Tog z S A ↔ Tog z S A' := ⟨Tog.anti h.symm.subset, Tog.anti h.subset⟩

/-- The time of the stage `k` at mesh `1/(N+1)`. -/
def tm (ς : ℝ≥0 → SignedRecord → ℝ≥0) (F : SignedRecord) (N k : ℕ) : ℝ≥0 := ς ((k : ℝ≥0) / ((N : ℝ≥0) + 1)) F

/-- What is used of one sample. -/
structure Smp (c : ℝ) (x y : ℂ) (ς : ℝ≥0 → SignedRecord → ℝ≥0) (J : Fld dWin) : Prop where
  good : Good (chordField c x y J) (signedExploration c x y J).geometry
  tr : ∀ N k, ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N k)).trace =
    closure (frontier IGBlueprint.D ∪ parentTrace (geometricMarks x y) (signedExploration c x y J).geometry ''
      Icc 0 (tm ς (signedExploration c x y J) N k))
  lab : ∀ N k n, CellIndex dWin ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N k)) n →
    LabelRule c x y (signedExploration c x y J).geometry (tm ς (signedExploration c x y J) N k)
      ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N k)) n
  mono : StrictMono fun s => ς s (signedExploration c x y J)
  cont : ∀ s, ContinuousWithinAt (fun s => ς s (signedExploration c x y J)) (Ici s) s
  dense : ∀ t, Free (signedExploration c x y J) t → ∀ ε > 0, ∃ s, t < ς s (signedExploration c x y J) ∧ ς s (signedExploration c x y J) < t + ε

variable {ς : ℝ≥0 → SignedRecord → ℝ≥0} {J : Fld dWin}

theorem Smp.tm_mono (H : Smp c x y ς J) (N : ℕ) : StrictMono (tm ς (signedExploration c x y J) N) := fun k l hkl => by
  refine H.mono ?_
  have h1 : (0 : ℝ≥0) < (N : ℝ≥0) + 1 := by positivity
  exact (div_lt_div_iff_of_pos_right h1).2 (Nat.cast_lt.2 hkl)

theorem Smp.tr_mono (H : Smp c x y ς J) (N : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N k)).trace ⊆
      ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N l)).trace := by
  rw [H.tr, H.tr]
  exact closure_mono (union_subset_union_right _ (image_mono (Icc_subset_Icc_right ((H.tm_mono N).monotone hkl))))

/-- A stage which separates the points and has all of them in completed loops. -/
def BadAt (c : ℝ) (x y : ℂ) (ς : ℝ≥0 → SignedRecord → ℝ≥0) (z : ℕ → ℂ) (S : Finset ℕ) (J : Fld dWin) (N k : ℕ) : Prop :=
  let F := signedExploration c x y J
  (∀ l, l + 1 = k → Tog z S (F.revealed (tm ς F N l))) ∧ ¬ Tog z S (F.revealed (tm ς F N k)) ∧
    ∀ i ∈ S, z i ∈ P201.off dWin (F.revealed (tm ς F N k)) ∧
      (F.revealed (tm ς F N k)).label (P201.ix (P201.off dWin (F.revealed (tm ς F N k))) (z i)) ≠ c

/-- **At a small mesh there is no such stage.** -/
theorem Smp.no_bad (H : Smp c x y ς J) (hd : GoodMarks x y) (z : ℕ → ℂ) (S : Finset ℕ) :
    ∃ N₀, ∀ N ≥ N₀, ∀ k, ¬ BadAt c x y ς z S J N k := by
  set F := signedExploration c x y J with hF
  have G := H.good
  by_cases hb : ∀ i ∈ S, ∃ b, Lo x y F.geometry (z i) b
  swap
  · push Not at hb
    obtain ⟨i, hi, hb⟩ := hb
    refine ⟨0, fun N _ k B => ?_⟩
    obtain ⟨h1, h2⟩ := B.2.2 i hi
    obtain ⟨b, -, h3⟩ := loop_of_label G hd (H.lab N k) h1 h2
    exact hb b h3
  choose! b hb using hb
  -- at a bad stage all loops are complete
  have hle : ∀ {N k}, BadAt c x y ς z S J N k → ∀ i ∈ S, b i ≤ tm ς F N k := fun {N k} B i hi => by
    obtain ⟨h1, h2⟩ := B.2.2 i hi
    obtain ⟨b', h3, h4⟩ := loop_of_label G hd (H.lab N k) h1 h2
    rwa [← h4.time G hd (hb i hi)]
  by_cases hall : ∀ i ∈ S, ∀ l ∈ S, b i = b l
  · refine ⟨0, fun N _ k B => B.2.1 ⟨fun i hi => (B.2.2 i hi).1, fun i hi l hl => ?_⟩⟩
    obtain ⟨j, a, V, hj, L, hz⟩ := hb i hi
    obtain ⟨j', a', V', hj', L', hz'⟩ := hb l hl
    rw [← hall i hi l hl] at L'
    obtain rfl := L.set_eq L'
    obtain ⟨h1, h2⟩ := L.cell G hd (H.tr N k) (hle B i hi) hz
    have h3 : z l ∈ (P201.cel (P201.off dWin (F.revealed (tm ς F N k))) (P201.ix (P201.off dWin (F.revealed (tm ς F N k))) (z i)) : Set ℂ) := by
      rw [h2]; exact hz'
    exact (P201.mem_cel.1 h3).2.1.symm
  · push Not at hall
    obtain ⟨i, hi, l, hl, hlt⟩ : ∃ i ∈ S, ∃ l ∈ S, b i < b l := by
      obtain ⟨i, hi, l, hl, hne⟩ := hall
      rcases lt_or_gt_of_ne hne with k | k
      · exact ⟨i, hi, l, hl, k⟩
      · exact ⟨l, hl, i, hi, k⟩
    obtain ⟨j, a, V, hj, L, hz⟩ := hb i hi
    obtain ⟨s, hs1, hs2⟩ := H.dense (b i) (free_end G hj) (b l - b i) (tsub_pos_of_lt hlt)
    rw [add_tsub_cancel_of_le hlt.le] at hs2
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 ((H.cont s).eventually (gt_mem_nhds hs2))
    have hu' : (0 : ℝ) < u - s := sub_pos.2 (NNReal.coe_lt_coe.2 hu)
    obtain ⟨N₀, hN⟩ := exists_nat_one_div_lt hu'
    refine ⟨N₀, fun N hNN k B => ?_⟩
    -- a stage between the two times
    set n := ⌈(s : ℝ) * (N + 1)⌉₊ with hn
    have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : s ≤ (n : ℝ≥0) / ((N : ℝ≥0) + 1) := by
      rw [← NNReal.coe_le_coe]; push_cast
      rw [le_div_iff₀ hN0]; exact Nat.le_ceil _
    have h2 : (n : ℝ≥0) / ((N : ℝ≥0) + 1) < u := by
      rw [← NNReal.coe_lt_coe]; push_cast
      rw [div_lt_iff₀ hN0]
      have h3 : (n : ℝ) < s * (N + 1) + 1 := Nat.ceil_lt_add_one (mul_nonneg s.2 hN0.le)
      have h4 : 1 / ((N : ℝ) + 1) < u - s := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr)) hN
      rw [div_lt_iff₀ hN0] at h4
      linarith
    have h3 : tm ς F N n < b l := hsub ⟨h1, h2⟩
    have h4 : b i < tm ς F N n := hs1.trans_le (H.mono.monotone h1)
    have h5 : n < k := (H.tm_mono N).lt_iff_lt.1 (h3.trans_le (hle B l hl))
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h6 := B.1 m rfl
    have h7 : b i ≤ tm ς F N m := h4.le.trans ((H.tm_mono N).monotone (by omega))
    obtain ⟨h8, h9⟩ := L.cell G hd (H.tr N m) h7 hz
    have h10 : z l ∈ V := by
      rw [← h9, h6.2 i hi l hl]; exact P201.mem_cel_ix (h6.1 l hl)
    exact hlt.ne (Lo.time G hd ⟨j, a, V, hj, L, h10⟩ (hb l hl))

end CriticalFK.P465
