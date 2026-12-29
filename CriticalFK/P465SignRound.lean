import CriticalFK.P465SignPast

/-! P465: **one round of the exploration.** If the bound for `n` points is `m` and all bounds for fewer points are 0, then with the point `w` at one of the
places the bound is `m` times the probability that `w` is not in a completed loop. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S44 S10
open S07 (SignedRecord geometricMarks)

variable {c : ℝ} {z : ℕ → ℂ} {S : Finset ℕ} {x y : ℂ} {ς : ℝ≥0 → SignedRecord → ℝ≥0} {b : Layer → ℝ}

/-- Disjoint events with integral 0. -/
theorem zero_union {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) {H : ℕ → Set Ω}
    (hH : ∀ k, MeasurableSet (H k)) (h0 : ∀ k, ∫ ω in H k, f ω ∂P = 0) (hd : ∀ j k, j < k → AEDisjoint P (H j) (H k)) (K : ℕ) :
    ∫ ω in ⋃ k ∈ Finset.range K, H k, f ω ∂P = 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : ⋃ k ∈ Finset.range (K + 1), H k = (⋃ k ∈ Finset.range K, H k) ∪ H K := by
      rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
    have hD : AEDisjoint P (⋃ k ∈ Finset.range K, H k) (H K) :=
      AEDisjoint.iUnion_left_iff.2 fun k => AEDisjoint.iUnion_left_iff.2 fun hk => hd k K (Finset.mem_range.1 hk)
    rw [e, setIntegral_union₀ hD (hH K).nullMeasurableSet hf.integrableOn hf.integrableOn, ih, h0, add_zero]

/-- A stored number does not change cells. -/
theorem off_store (a : Layer) (r : ℝ) : P201.off dWin (store (a, r)) = P201.off dWin a := rfl

theorem lab_store {a : Layer} {r : ℝ} {w : ℂ} (hw : w ∈ P201.off dWin a) :
    (store (a, r)).label (P201.ix (P201.off dWin a) w) = a.label (P201.ix (P201.off dWin a) w) :=
  Function.update_of_ne (out_idx _ (P201.ix_spec hw).1) _ _

theorem nc_store {a : Layer} {r : ℝ} : Nc c z S (store (a, r)) ↔ Nc c z S a :=
  exists_congr fun k => and_congr_right fun _ => and_congr_right_iff.2 fun hw => by
    show (store (a, r)).label (P201.ix (P201.off dWin a) (z k)) = c ↔ _
    rw [lab_store (a := a) (r := r) hw]

theorem tog_store {a : Layer} {r : ℝ} : Tog z S (store (a, r)) ↔ Tog z S a := Iff.rfl

theorem out_store {a : Layer} {r : ℝ} : (store (a, r)).label out = r := Function.update_self ..

/-- The first separation, with one point in a cell of value `c`. -/
def CH (c : ℝ) (z : ℕ → ℂ) (S : Finset ℕ) : Set Layer := {a | ¬ Tog z S a ∧ a.label out = 0 ∧ Nc c z S a}

/-- All points in one cell of value `c`. -/
def CG (c : ℝ) (z : ℕ → ℂ) (S : Finset ℕ) : Set Layer := {a | Tog z S a ∧ Nc c z S a}

theorem ch_meas : MeasurableSet (CH c z S) :=
  (tog_meas z S).compl.inter (((P201.meas_lab out) (measurableSet_singleton 0)).inter (nc_meas c z S))

theorem cg_meas : MeasurableSet (CG c z S) := (tog_meas z S).inter (nc_meas c z S)

theorem ch_card {a : Layer} (ha : a ∈ CH c z S) : ∃ i, P201.SelAt dWin {c} a i ∧ 1 ≤ (inC a i z S).card ∧ (inC a i z S).card < S.card := by
  obtain ⟨h1, -, k, hk, h2, h3⟩ := ha
  refine ⟨_, ⟨(P201.ix_spec h2).1, h3⟩, Finset.card_pos.2 ⟨k, mem_inC.2 ⟨hk, P201.mem_cel_ix h2⟩⟩, ?_⟩
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hs => h1 ?_⟩
  have h4 : ∀ l ∈ S, z l ∈ P201.cel (P201.off dWin a) (P201.ix (P201.off dWin a) (z k)) := fun l hl => (mem_inC.1 (hs hl)).2
  exact ⟨fun l hl => P201.cel_le _ _ (h4 l hl), fun l hl l' hl' => (P201.mem_cel.1 (h4 l hl)).2.1.trans (P201.mem_cel.1 (h4 l' hl')).2.1.symm⟩

theorem cg_card {a : Layer} (ha : a ∈ CG c z S) : ∃ i, P201.SelAt dWin {c} a i ∧ (inC a i z S).card = S.card := by
  obtain ⟨h1, k, hk, h2, h3⟩ := ha
  refine ⟨_, ⟨(P201.ix_spec h2).1, h3⟩, ?_⟩
  congr 1
  refine Finset.filter_true_of_mem fun l hl => ?_
  rw [h1.2 k hk l hl]; exact P201.mem_cel_ix (h1.1 l hl)

/-- **One round at mesh `1/(N+1)`.** -/
theorem round_mesh (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops) (hd : GoodMarks x y)
    (k1 : ∀ s, AEStop c x y (ς s) ∧ LocalAt c x y (ς s)) (hs : ∀ᵐ J ∂levelLaw c, Smp c x y ς J) (hS : 2 ≤ S.card) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : Bd c S.card m) (hlow : ∀ j, 1 ≤ j → j < S.card → Bd c j 0) (hb : Adm dWin b) {s₀ : ℕ} (hs₀ : s₀ ∈ S) (T N : ℕ) :
    ∃ R : Set (Fld dWin), MeasurableSet R ∧
      |∫ J, val c dWin z S b (L2 c dWin J) ∂levelLaw c| ≤ m * (levelLaw c).real {J | Nc c z {s₀} ((signedExploration c x y J).revealed
        (ς T (signedExploration c x y J)))} + |∫ J in R, val c dWin z S b (L2 c dWin J) ∂levelLaw c| ∧
      ∀ᵐ J ∂levelLaw c, J ∈ R → val c dWin z S b (L2 c dWin J) ≠ 0 → ∃ k, BadAt c x y ς z S J N k := by
  have hP : IsProbabilityMeasure (levelLaw c) := P201.gff_prob bd c
  have hg := P201.gap_pos
  choose A hA eA using fun k => stage_was h1 hT h2 h3 h4 hd k1 hs z S N k
  set K : ℕ := T * (N + 1) with hK
  have hbd : ∀ s ∈ ({c, c - 2 * heightGap, c + 2 * heightGap} : Set ℝ), |s| ≤ |c| + 2 * heightGap := by
    have a1 := abs_nonneg c
    have a2 := le_abs_self c
    have a3 := neg_abs_le c
    rintro s (rfl | rfl | rfl) <;> rw [abs_le] <;> constructor <;> linarith
  have hcB : |c| ≤ |c| + 2 * heightGap := by linarith
  set f : Fld dWin → ℝ := fun J => val c dWin z S b (L2 c dWin J) with hf
  have fi : Integrable f (levelLaw c) := val_int hb (two_rev h1 dom_disk c).meas
  have eA' := ae_all_iff.2 eA
  have keep := ae_all_iff.2 fun k => stage_keep h1 (hA k)
  -- the events
  let H : ℕ → Set (Fld dWin) := fun k => A k ⁻¹' CH c z S
  let G : Set (Fld dWin) := A K ⁻¹' CG c z S
  have mH : ∀ k, MeasurableSet (H k) := fun k => (hA k).meas ch_meas
  have mG : MeasurableSet G := (hA K).meas cg_meas
  have hH0 : ∀ k, ∫ J in H k, f J ∂levelLaw c = 0 := fun k => by
    have := stage_bound (z := z) (S := S) (m := 0) h1 (Set.toFinite _) hbd (by positivity) hcB (hA k) (stage_fill h1 (hA k)) ch_meas hb
      (fun a ha _ => by obtain ⟨i, h5, h6, h7⟩ := ch_card ha; exact ⟨i, h5, hlow _ h6 h7⟩)
    rw [zero_mul] at this
    exact abs_nonpos_iff.1 this
  have hGm : |∫ J in G, f J ∂levelLaw c| ≤ m * (levelLaw c).real G :=
    stage_bound h1 (Set.toFinite _) hbd (by positivity) hcB (hA K) (stage_fill h1 (hA K)) cg_meas hb
      (fun a ha _ => by obtain ⟨i, h5, h6⟩ := cg_card ha; exact ⟨i, h5, by rw [h6]; exact hm⟩)
  -- what the events say
  have sH : ∀ᵐ J ∂levelLaw c, ∀ k, J ∈ H k ↔
      ¬ Tog z S ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N k)) ∧
      (k = 0 ∨ Tog z S ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N (k - 1)))) ∧
      Nc c z S ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N k)) := by
    filter_upwards [eA'] with J e k
    show A k J ∈ CH c z S ↔ _
    rw [e k]
    unfold CH
    rw [mem_ofPred_eq, tog_store, nc_store, out_store]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false one_ne_zero h
  have sG : ∀ᵐ J ∂levelLaw c, J ∈ G ↔ Tog z S ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N K)) ∧
      Nc c z S ((signedExploration c x y J).revealed (tm ς (signedExploration c x y J) N K)) := by
    filter_upwards [eA'] with J e
    show A K J ∈ CG c z S ↔ _
    rw [e K]
    unfold CG
    rw [mem_ofPred_eq, tog_store, nc_store]
  have dH : ∀ j k, j < k → AEDisjoint (levelLaw c) (H j) (H k) := fun j k hjk => by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [sH, hs] with J e Q hJ
    have h5 := (e j).1 hJ.1
    have h6 := (e k).1 hJ.2
    exact h5.1 ((h6.2.1.resolve_left (by omega)).anti (Q.tr_mono N (by omega)))
  set U : Set (Fld dWin) := ⋃ k ∈ Finset.range (K + 1), H k with hU
  have mU : MeasurableSet U := Finset.measurableSet_biUnion _ fun k _ => mH k
  have hU0 : ∫ J in U, f J ∂levelLaw c = 0 := zero_union fi mH hH0 dH (K + 1)
  have dG : AEDisjoint (levelLaw c) U G := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [sH, sG, hs] with J e e' Q hJ
    obtain ⟨k, hk, h5⟩ := mem_iUnion₂.1 hJ.1
    exact ((e k).1 h5).1 ((e'.1 hJ.2).1.anti (Q.tr_mono N (by have := Finset.mem_range.1 hk; omega)))
  refine ⟨(U ∪ G)ᶜ, (mU.union mG).compl, ?_, ?_⟩
  · have e1 : ∫ J, f J ∂levelLaw c = ∫ J in G, f J ∂levelLaw c + ∫ J in (U ∪ G)ᶜ, f J ∂levelLaw c := by
      rw [← integral_add_compl (mU.union mG) fi, setIntegral_union₀ dG mG.nullMeasurableSet fi.integrableOn fi.integrableOn, hU0, zero_add]
    have e2 : (levelLaw c).real G ≤ (levelLaw c).real {J | Nc c z {s₀} ((signedExploration c x y J).revealed (ς T (signedExploration c x y J)))} := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [sG] with J e hJ
      obtain ⟨h5, k, hk, h6, h7⟩ := e.1 hJ
      have e3 : tm ς (signedExploration c x y J) N K = ς T (signedExploration c x y J) := by
        unfold tm; congr 1; rw [hK]; push_cast; exact mul_div_cancel_right₀ _ (by positivity)
      rw [e3] at h5 h6 h7
      exact ⟨s₀, Finset.mem_singleton_self _, h5.1 _ hs₀, by rw [h5.2 s₀ hs₀ k hk]; exact h7⟩
    show |∫ J, f J ∂levelLaw c| ≤ _
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add (hGm.trans (mul_le_mul_of_nonneg_left e2 hm0)) le_rfl)
  · filter_upwards [sH, sG, hs, eA', keep] with J e e' Q ea hk hJ hv
    set F := signedExploration c x y J with hF
    -- the points are apart in the two-valued layer
    have hap : Apart dWin z S (L2 c dWin J) := by
      by_contra hn; exact hv (ite_eq_right hn)
    have hoff : ∀ k, ∀ i ∈ S, z i ∈ P201.off dWin (F.revealed (tm ς F N k)) := fun k i hi => by
      have h5 := (hk k).1
      rw [ea k] at h5
      exact off_anti (A := F.revealed (tm ς F N k)) h5 (hap.1 i hi)
    have hnot : ¬ Tog z S (F.revealed (tm ς F N K)) := by
      intro ht
      have hN : ¬ Nc c z S (F.revealed (tm ς F N K)) := fun h => hJ (Or.inr (e'.2 ⟨ht, h⟩))
      obtain ⟨i, hi, l, hl, hil⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
      have h5 := (hk K).2 (P201.ix (P201.off dWin (F.revealed (tm ς F N K))) (z i))
      rw [ea K] at h5
      have h6 : (store (F.revealed (tm ς F N K), if K = 0 ∨ Tog z S (F.revealed (tm ς F N (K - 1))) then 0 else 1)).label
          (P201.ix (P201.off dWin (F.revealed (tm ς F N K))) (z i)) ≠ c := by
        rw [lab_store (hoff K i hi)]; exact fun h7 => hN ⟨i, hi, hoff K i hi, h7⟩
      have h7 := h5 h6
      set W := P201.off dWin (F.revealed (tm ς F N K)) with hW
      have hCc : IsPreconnected (P201.cel W (P201.ix W (z i)) : Set ℂ) := by
        rw [P201.cel_idx (P201.ix_spec (hoff K i hi)).1]; exact isPreconnected_connectedComponentIn
      refine hil (hap.2 i hi l hl ?_)
      refine P201.ix_conn hCc h7 ?_ (P201.mem_cel_ix (hoff K i hi))
      show z l ∈ P201.cel W _
      rw [ht.2 i hi l hl]; exact P201.mem_cel_ix (hoff K l hl)
    -- the first separation
    have hex : ∃ k, ¬ Tog z S (F.revealed (tm ς F N k)) := ⟨K, hnot⟩
    set k := Nat.find hex with hkd
    have h5 : ¬ Tog z S (F.revealed (tm ς F N k)) := Nat.find_spec hex
    have h6 : k ≤ K := Nat.find_min' hex hnot
    have h7 : ∀ l < k, Tog z S (F.revealed (tm ς F N l)) := fun l hl => not_not.1 (Nat.find_min hex hl)
    have h8 : ¬ Nc c z S (F.revealed (tm ς F N k)) := fun h => by
      refine hJ (Or.inl (mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), (e k).2 ⟨h5, ?_, h⟩⟩))
      rcases Nat.eq_zero_or_pos k with h9 | h9
      · exact Or.inl h9
      · exact Or.inr (h7 _ (by omega))
    exact ⟨k, fun l hl => h7 l (by omega), h5, fun i hi => ⟨hoff k i hi, fun h9 => h8 ⟨i, hi, hoff k i hi, h9⟩⟩⟩

/-- **One round.** -/
theorem round (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops) (hd : GoodMarks x y)
    (k1 : ∀ s, AEStop c x y (ς s) ∧ LocalAt c x y (ς s)) (hs : ∀ᵐ J ∂levelLaw c, Smp c x y ς J) (hS : 2 ≤ S.card) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : Bd c S.card m) (hlow : ∀ j, 1 ≤ j → j < S.card → Bd c j 0) (hb : Adm dWin b) {s₀ : ℕ} (hs₀ : s₀ ∈ S) (T : ℕ) :
    |∫ J, val c dWin z S b (L2 c dWin J) ∂levelLaw c| ≤ m * (levelLaw c).real {J | Nc c z {s₀} ((signedExploration c x y J).revealed
        (ς T (signedExploration c x y J)))} := by
  have hP : IsProbabilityMeasure (levelLaw c) := P201.gff_prob bd c
  choose R mR h5 h6 using fun N => round_mesh h1 hT h2 h3 h4 hd k1 hs hS hm0 hm hlow hb hs₀ T N
  have fi : Integrable (fun J => val c dWin z S b (L2 c dWin J)) (levelLaw c) := val_int hb (two_rev h1 dom_disk c).meas
  have h7 : Tendsto (fun N => ∫ J in R N, val c dWin z S b (L2 c dWin J) ∂levelLaw c) atTop (𝓝 0) := by
    have h8 := tendsto_integral_of_dominated_convergence (μ := levelLaw c) (F := fun N => (R N).indicator fun J => val c dWin z S b (L2 c dWin J))
      (f := fun _ => 0) (fun _ => 1) (fun N => (fi.indicator (mR N)).aestronglyMeasurable) (integrable_const _)
      (fun N => ae_of_all _ fun J => (norm_indicator_le_norm_self _ _).trans (val_abs hb.bd _)) (by
        filter_upwards [ae_all_iff.2 h6, hs] with J e Q
        obtain ⟨N₀, hN⟩ := Q.no_bad hd z S
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N₀] with N hNN
        by_cases hJ : J ∈ R N
        · rw [indicator_of_mem hJ]
          by_contra hv
          obtain ⟨k, hk⟩ := e N hJ (Ne.symm hv)
          exact hN N hNN k hk
        · rw [indicator_of_notMem hJ])
    simp only [integral_zero] at h8
    exact h8.congr fun N => integral_indicator (mR N)
  have h9 := (h7.abs).const_add (m * (levelLaw c).real {J | Nc c z {s₀} ((signedExploration c x y J).revealed (ς T (signedExploration c x y J)))})
  rw [abs_zero, add_zero] at h9
  exact ge_of_tendsto' h9 h5

end CriticalFK.P465
