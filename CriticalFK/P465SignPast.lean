import CriticalFK.P465SignGrid
import CriticalFK.P465SignStage
import CriticalFK.P465Fresh

/-! P465: **the stages with the record whether the points were separated one stage before**, and what a stage says about the two-valued layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S44 S10
open S07 (SignedRecord geometricMarks)
open S05 (parentTrace)

variable {c : ℝ} {z : ℕ → ℂ} {S : Finset ℕ} {x y : ℂ} {ς : ℝ≥0 → SignedRecord → ℝ≥0}

/-- The closed set of a path given at rational times. -/
def Lr (x y : ℂ) (p : (ℕ → ℂ) × ℝ≥0) : Layer :=
  ⟨⟨closure (frontier IGBlueprint.D ∪ ⋃ q, {w | S05.rationalTime q ≤ p.2 ∧ w = P110.Mo x (P101.mid x y) (p.1 q)}), isClosed_closure⟩, fun _ => 0⟩

theorem mo_meas (x m : ℂ) : Measurable (P110.Mo x m) := by
  unfold P110.Mo; fun_prop

theorem lr_meas (x y : ℂ) : Measurable (Lr x y) := by
  refine P201.meas_layer (fun n => ?_) fun _ => measurable_const
  have e : {p | ((Lr x y p).trace ∩ P201.bl n).Nonempty} = {_p | (frontier IGBlueprint.D ∩ P201.bl n).Nonempty} ∪
      ⋃ q, ({p : (ℕ → ℂ) × ℝ≥0 | S05.rationalTime q ≤ p.2} ∩ {p | P110.Mo x (P101.mid x y) (p.1 q) ∈ (P201.bl n : Set ℂ)}) := by
    ext p
    show (closure _ ∩ _).Nonempty ↔ _
    rw [closure_inter_open_nonempty_iff (P201.bl n).isOpen]
    constructor
    · rintro ⟨w, hw | hw, hO⟩
      · exact Or.inl ⟨w, hw, hO⟩
      · obtain ⟨q, h1, rfl⟩ := mem_iUnion.1 hw
        exact Or.inr (mem_iUnion.2 ⟨q, h1, hO⟩)
    · rintro (⟨w, hw, hO⟩ | h)
      · exact ⟨w, Or.inl hw, hO⟩
      · obtain ⟨q, h1, h2⟩ := mem_iUnion.1 h
        exact ⟨_, Or.inr (mem_iUnion.2 ⟨q, h1, rfl⟩), h2⟩
  rw [e]
  have h1 : ∀ q, MeasurableSet {p : (ℕ → ℂ) × ℝ≥0 | S05.rationalTime q ≤ p.2} := fun q => measurableSet_le measurable_const measurable_snd
  have h2 : ∀ q, MeasurableSet {p : (ℕ → ℂ) × ℝ≥0 | P110.Mo x (P101.mid x y) (p.1 q) ∈ (P201.bl n : Set ℂ)} := fun q => by
    have h3 : Measurable fun p : (ℕ → ℂ) × ℝ≥0 => p.1 q := (measurable_pi_apply q).comp measurable_fst
    have h4 : Measurable fun p : (ℕ → ℂ) × ℝ≥0 => P110.Mo x (P101.mid x y) (p.1 q) :=
      Measurable.comp (g := P110.Mo x (P101.mid x y)) (f := fun p : (ℕ → ℂ) × ℝ≥0 => p.1 q) (mo_meas x _) h3
    exact h4 (P201.bl n).isOpen.measurableSet
  exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun q => (h1 q).inter (h2 q))

theorem lr_trace {h : HField} {F : SignedRecord} (hd : GoodMarks x y) (G : Good h F.geometry) (t : ℝ≥0) :
    (Lr x y (pathTo F t)).trace = closure (frontier IGBlueprint.D ∪ parentTrace (geometricMarks x y) F.geometry '' Icc 0 t) := by
  have e : ∀ q, S05.rationalTime q ≤ t → P110.Mo x (P101.mid x y) ((pathTo F t).1 q) =
      parentTrace (geometricMarks x y) F.geometry (S05.rationalTime q) := fun q hq => by
    have h0 : (pathTo F t).1 q = F.geometry.full (S05.rationalTime q) := by unfold pathTo; exact ite_eq_left hq
    rw [h0]; exact (trace_mo hd G.tame _).symm
  refine Subset.antisymm (closure_mono (union_subset_union_right _ ?_)) (closure_minimal (union_subset ?_ ?_) isClosed_closure)
  · refine iUnion_subset fun q => ?_
    rintro w ⟨h1, rfl⟩
    exact ⟨S05.rationalTime q, ⟨zero_le, h1⟩, (e q h1).symm⟩
  · exact subset_union_left.trans subset_closure
  · rintro _ ⟨s, hs, rfl⟩
    refine mem_closure_iff.2 fun O hO hsO => ?_
    have hc := P103.parentTrace_continuous (geometricMarks x y) G.tame
    obtain ⟨q, hq, hqO⟩ : ∃ q, S05.rationalTime q ≤ t ∧ parentTrace (geometricMarks x y) F.geometry (S05.rationalTime q) ∈ O := by
      rcases eq_or_ne t 0 with rfl | ht
      · have hs0 : s = 0 := le_antisymm hs.2 zero_le
        have h0 : S05.rationalTime (Encodable.encode (0 : ℚ)) = 0 := by unfold S05.rationalTime; rw [Encodable.encodek]; simp
        exact ⟨_, h0.le, by rw [h0, ← hs0]; exact hsO⟩
      · have h1 : IsOpen (parentTrace (geometricMarks x y) F.geometry ⁻¹' O) := hO.preimage hc
        have h2 : s ∈ closure (Iio t) := by rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 ht⟩]; exact hs.2
        obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 h2 _ h1 hsO
        obtain ⟨q, hq⟩ := rational_dense.exists_mem_open (h1.inter isOpen_Iio) ⟨u, hu1, hu2⟩
        exact ⟨q, hq.2.le, hq.1⟩
    exact ⟨_, hqO, Or.inr (mem_iUnion.2 ⟨q, hq, (e q hq).symm⟩)⟩

/-- Were the points together at the stage before `k`? 0 if they were. -/
def was (x y : ℂ) (z : ℕ → ℂ) (S : Finset ℕ) (k : ℕ) (W : ℕ → (ℕ → ℂ) × ℝ≥0) : ℝ :=
  if k = 0 ∨ Tog z S (Lr x y (W (k - 1))) then 0 else 1

theorem was_meas (x y : ℂ) (z : ℕ → ℂ) (S : Finset ℕ) (k : ℕ) : Measurable (was x y z S k) := by
  have h1 : MeasurableSet {W : ℕ → (ℕ → ℂ) × ℝ≥0 | Tog z S (Lr x y (W (k - 1)))} :=
    ((lr_meas x y).comp (measurable_pi_apply (k - 1))) (tog_meas z S)
  exact Measurable.ite ((MeasurableSet.const (k = 0)).union h1) measurable_const measurable_const

/-- **Almost every sample is good.** -/
theorem ae_smp (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops) (hd : GoodMarks x y)
    (k1 : ∀ s, AEStop c x y (ς s) ∧ LocalAt c x y (ς s))
    (k2 : ∀ᵐ h ∂levelLaw c, let F := signedExploration c x y h
      StrictMono (fun s => ς s F) ∧ (∀ s, ContinuousWithinAt (fun s => ς s F) (Ici s) s) ∧
      (∀ s, S05.ZeroGap F.geometry (ς s F)) ∧ ∀ t, Free F t → ∀ ε > 0, ∃ s, t < ς s F ∧ ς s F < t + ε) :
    ∀ᵐ J ∂levelLaw c, Smp c x y ς J := by
  have h5 := ae_all_iff.2 fun N : ℕ => ae_all_iff.2 fun k : ℕ => (k1 ((k : ℝ≥0) / ((N : ℝ≥0) + 1))).2.1
  filter_upwards [ae_disk (c := c) h1 hT h2 h3 h4 hd, h5, k2] with J G h6 h7
  exact ⟨G, fun N k => (h6 N k).2.1, fun N k => (h6 N k).2.2, h7.1, h7.2.1, h7.2.2.2⟩

/-- **The stages with the record.** -/
theorem stage_was (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops) (hd : GoodMarks x y)
    (k1 : ∀ s, AEStop c x y (ς s) ∧ LocalAt c x y (ς s)) (hs : ∀ᵐ J ∂levelLaw c, Smp c x y ς J) (z : ℕ → ℂ) (S : Finset ℕ) (N k : ℕ) :
    ∃ A : Fld dWin → Layer, P201.IsRev dWin (levelLaw c) {c, c - 2 * heightGap, c + 2 * heightGap} A ∧
      ∀ᵐ J ∂levelLaw c, A J = store ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N k),
        if k = 0 ∨ Tog z S ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N (k - 1))) then 0 else 1) := by
  have hpos : (0 : ℝ≥0) < (N : ℝ≥0) + 1 := by positivity
  obtain ⟨A, hA, eA⟩ := stages h1 hT h2 h3 h4 hd (ς := fun s => ς (s / ((N : ℝ≥0) + 1))) (fun s => k1 _)
    (hs.mono fun J H s t hst => H.mono ((div_lt_div_iff_of_pos_right hpos).2 hst)) (was_meas x y z S k) k
  refine ⟨A, hA, ?_⟩
  filter_upwards [eA, hs] with J e H
  rw [e]
  congr 2
  unfold was
  have h5 : Tog z S (Lr x y (if k - 1 ≤ k then pathTo (signedExploration c x y J)
      (ς (((k - 1 : ℕ) : ℝ≥0) / ((N : ℝ≥0) + 1)) (signedExploration c x y J)) else (0, 0))) ↔
      Tog z S ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N (k - 1))) := by
    rw [ite_eq_left (Nat.sub_le k 1)]
    exact tog_congr ((lr_trace hd H.good _).trans (H.tr N (k - 1)).symm)
  simp only [h5]

/-- **What a stage says about the two-valued layer**: it is larger, and a cell with another value than `c` stays. -/
theorem stage_keep (h1 : P201.TV) {A : Fld dWin → Layer} (hA : P201.IsRev dWin (levelLaw c) {c, c - 2 * heightGap, c + 2 * heightGap} A) :
    ∀ᵐ J ∂levelLaw c, (A J).trace ⊆ (L2 c dWin J).trace ∧
      ∀ n, (A J).label n ≠ c → ∀ w ∈ P201.cel (P201.off dWin (A J)) n, w ∈ P201.off dWin (L2 c dWin J) := by
  have hP : IsProbabilityMeasure (levelLaw c) := P201.gff_prob bd c
  have hg := P201.gap_pos
  have hbd : ∀ s ∈ ({c, c - 2 * heightGap, c + 2 * heightGap} : Set ℝ), |s| ≤ |c| + 2 * heightGap := by
    have a1 := abs_nonneg c
    have a2 := le_abs_self c
    have a3 := neg_abs_le c
    rintro s (rfl | rfl | rfl) <;> rw [abs_le] <;> constructor <;> linarith
  filter_upwards [hA.reg, stage_fill h1 hA, P201.ae_cellGood bd (B := |c| + 2 * heightGap) (by positivity) hbd (Set.toFinite _).measurableSet
    (measurableSet_singleton c) (fil h1) hA] with J h2 h3 h4
  have hG : P201.GR dWin {c} (A J, fun n => Yf c (A J) n J) := ⟨h2, fun n hn hs => (h4 n ⟨hn, hs⟩).1⟩
  refine ⟨?_, fun n hn w hw => ⟨P201.off_le _ _ (P201.cel_le _ _ hw), fun k => ?_⟩⟩
  · rw [← h3.1]; exact P201.fill_sub (x := (A J, fun n => Yf c (A J) n J))
  · rw [← h3.1] at k
    exact hn ((P201.fill_cell hG hw).1 k).1

end CriticalFK.P465
