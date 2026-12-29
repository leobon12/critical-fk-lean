import CriticalFK.P1155Layer
import CriticalFK.P1078Bounded
import CriticalFK.P1165Integral
import CriticalFK.P1165Node

/-! P1234: on the event that the address `s` is active, its state and the layers of its
strict ancestors are functions of ONE generation layer, up to null sets. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1234
open S10 P201 P203 P38

/-- A generation together with all fillings of its cells is known to the next generation.
(The proof of `P465.past_of_fill`, for events of the whole record.) -/
theorem full_recovery (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (n : ℕ)
    {C : Set Rec} (hC : MeasurableSet C) : ∃ D : Set Layer, MeasurableSet D ∧
      ∀ᵐ h ∂gffLaw U (fun _ => c), P1155.full U c n h ∈ C ↔ generationLayer U c (n + 1) h ∈ D := by
  letI := gff_prob hU.2 c
  have mr := P1155.meas_full hF hU c n
  have hr := generationLayer_reveals hF hU c n
  have hL := generationLayer_reveals hF hU c (n + 1)
  have hB := generationBound_nonneg c (n + 1)
  have hS : ∀ s ∈ Icc (-generationBound c n) (generationBound c n), |s| ≤ generationBound c (n + 1) :=
    fun s hs => (abs_le.2 hs).trans (by rw [generationBound_succ]; linarith [gap_pos])
  have hI := ident_lim hU.2 MeasurableSet.univ hB measurable_id mr
    (ident_stage hU.2 hB hS measurableSet_Icc MeasurableSet.univ (P1155.full_filler hF) hr
      fun s hs _ => by
        rw [generationBound_succ]
        obtain ⟨hl, hr⟩ := hs
        have := gap_pos
        constructor <;> rw [abs_le] <;> constructor <;> linarith)
  obtain ⟨K1, k1, j1, c1⟩ := exists_kernel hU.2 measurable_id mr
    (presc_stage hU.2 MeasurableSet.univ hB) hI
  obtain ⟨K2, k2, j2, c2⟩ := exists_kernel hU.2 measurable_id hL.meas (presc_layer hU.2 hB)
    (hL.idt hB fun s hs => abs_le.2 hs)
  have hE' : MeasurableSet (P1155.full U c n ⁻¹' C) := mr hC
  refine ⟨{ℓ | K2 ℓ (P1155.full U c n ⁻¹' C) = 1}, (K2.measurable_coe hE') (measurableSet_singleton 1), ?_⟩
  filter_upwards [P465.kernel_event mr j1 hC, ae_of_ae_map mr.aemeasurable c1,
    ae_of_ae_map hL.meas.aemeasurable c2, ae_generation_filling_regular hF hU c] with h h1 h2 h3 h4
  have h4 : GR U univ (P1155.full U c n h) := h4 n
  have e : K1 (P1155.full U c n h) = K2 (generationLayer U c (n + 1) h) := by
    refine Lib.N37_4Fin.law_ext fun φ => ?_
    rw [h2 φ, h3 φ]
    have e3 : off U (generationLayer U c (n + 1) h) =
        SW U univ (fun _ => True) (P1155.full U c n h) := off_fill h4
    have e4 : ∀ z, SM U univ (generationBound c (n + 1)) (fun _ => True) (P1155.full U c n h) z =
        clip (generationBound c (n + 1)) (layerMean U (generationLayer U c (n + 1) h) z) := fun z => by
      rw [← fill_mean h4 hB z]; rfl
    rw [← e3]
    simp only [e4]
  constructor
  · intro hx
    show K2 _ _ = 1
    rw [← e]; exact h1.1 hx
  · intro hx
    by_contra hn
    have h6 : K2 (generationLayer U c (n + 1) h) (P1155.full U c n ⁻¹' C) = 1 := hx
    rw [← e, h1.2 hn] at h6
    exact zero_ne_one h6

section
variable (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ)
include hF hU

/-- Events of the field which one generation decides. -/
abbrev Dec (U : Window) (c : ℝ) (n : ℕ) : MeasurableSpace (Fld U) :=
  P1078.recordSpace (gffLaw U fun _ => c) (generationLayer U c n)

theorem dec_mono {m n : ℕ} (hmn : m ≤ n) : Dec U c m ≤ Dec U c n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (P1078.recordSpace_mono (P1078.bounded_recovery hF hU c k))

omit hF hU in
theorem dec_congr {n : ℕ} {A B : Set (Fld U)} (hB : MeasurableSet[Dec U c n] B)
    (h : ∀ᵐ k ∂gffLaw U (fun _ => c), k ∈ A ↔ k ∈ B) : MeasurableSet[Dec U c n] A := by
  obtain ⟨C, hC, he⟩ := hB
  exact ⟨C, hC, EventuallyEq.trans (h.mono fun k hk => propext hk) he⟩

theorem past_dec (n : ℕ) : P1013.generationPast U c n ≤ Dec U c n :=
  P1078.past_le_recordSpace (P1078.bounded_recovery hF hU c) n

/-- The state of an active address. -/
theorem state_dec (i : ℕ) (t : List ℕ) {S : Set (Window × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet[Dec U c t.length] {k | ActiveNode U c k (i :: t) ∧ nodeState U c k (i :: t) ∈ S} := by
  have hA := P1165.layers_past U c i t
  have h1 := @P1165.measurable_stateOf (Fld U) (P1013.generationPast U c t.length) U
    (fun h m => generationLayer U c m h) c (i :: t) hA
  have h2 := @P1165.measurableSet_actOf (Fld U) (P1013.generationPast U c t.length) U
    (fun h m => generationLayer U c m h) c (i :: t) hA
  refine dec_congr c (past_dec hF hU c _ _ (MeasurableSet.inter h2 (h1 hS))) ?_
  filter_upwards [ae_generationCells hF hU c] with k hk
  obtain ⟨h3, h4⟩ := P1165.node_read hk (i :: t)
  constructor
  · rintro ⟨h5, h6⟩
    refine ⟨h3.1 h5, ?_⟩
    rw [h4 h5] at h6; exact h6
  · rintro ⟨h5, h6⟩
    refine ⟨h3.2 h5, ?_⟩
    rw [h4 (h3.2 h5)]; exact h6

/-- The layer of a strict ancestor. -/
theorem layer_dec (i : ℕ) (t : List ℕ) {a u : List ℕ} (ha : a ≠ []) (hs : a ++ u = i :: t)
    {S : Set Layer} (hS : MeasurableSet S) :
    MeasurableSet[Dec U c t.length] {k | ActiveNode U c k (i :: t) ∧ nodeLayer U c k u ∈ S} := by
  have hlen : u.length ≤ t.length := by
    have h1 := congrArg List.length hs
    have h2 := List.length_pos_iff.2 ha
    simp only [List.length_append, List.length_cons] at h1
    omega
  have hact : ∀ k, ActiveNode U c k (i :: t) → ActiveNode U c k u := fun k hk => by
    rw [← hs] at hk; exact ((activeNode_append U c k a u).1 hk).1
  have hbase : MeasurableSet[Dec U c t.length] {k | ActiveNode U c k (i :: t)} := by
    have := state_dec hF hU c i t MeasurableSet.univ
    simpa only [mem_univ, and_true] using this
  cases u with
  | nil =>
    have h2 : ∀ k : Fld U, nodeLayer U c k [] = generationLayer U c 0 k := fun k => by
      show twoValued U c (2 * heightGap) (2 * heightGap) (restrictField U k) = _
      rw [P202.restrict_self]; rfl
    simp only [h2]
    exact MeasurableSet.inter hbase (dec_mono hF hU c (Nat.zero_le _) _ ⟨S, hS, EventuallyEq.rfl⟩)
  | cons j v =>
    have hv : v.length + 1 ≤ t.length := by simpa using hlen
    obtain ⟨D, hD, hDe⟩ := full_recovery hF hU c v.length
      (((measurable_pi_apply j).comp measurable_snd) hS : MeasurableSet {x : Rec | x.2 j ∈ S})
    refine dec_congr c (MeasurableSet.inter hbase (dec_mono hF hU c hv _ ⟨D, hD, EventuallyEq.rfl⟩)) ?_
    filter_upwards [ae_generationCells hF hU c, hDe] with k hk h1
    refine and_congr_right fun h2 => ?_
    obtain ⟨h3, h4⟩ := P1165.node_index (hk v.length) rfl (hact k h2)
    have h5 : nodeLayer U c k (j :: v) = (P1155.full U c v.length k).2 j :=
      nodeLayer_eq_generation_filler h3 h4
    rw [h5]
    exact h1

end
end CriticalFK.P1234
