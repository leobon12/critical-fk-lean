import CriticalFK.P770Reader
import CriticalFK.P770Transfer
import CriticalFK.P770Jump
import CriticalFK.P469Plan

/-! Gap 7: from fixed addresses to measurable distinct selected jumps. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P770
open S44 P469
open S07 (branchPath branchJumpPayload branchJumpKernel IsJump sideJump signedInputLaw CornerPath)

/-- Two integrals over a set agree if they agree on the parts of a countable partition.
Nothing is asked of the integrands. -/
theorem setLIntegral_eq_of_partition {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {S : Set Ω} {B : ι → Set Ω} (hB : ∀ i, NullMeasurableSet (B i) μ)
    (hd : Pairwise (Function.onFun Disjoint B)) (hS : S =ᵐ[μ] ⋃ i, B i) {F G : Ω → ℝ≥0∞}
    (h : ∀ i, ∫⁻ w in B i, F w ∂μ = ∫⁻ w in B i, G w ∂μ) :
    ∫⁻ w in S, F w ∂μ = ∫⁻ w in S, G w ∂μ := by
  have hd' : Pairwise (Function.onFun (AEDisjoint μ) B) := fun i j hij => (hd hij).aedisjoint
  rw [setLIntegral_congr hS, setLIntegral_congr hS, lintegral_iUnion₀ hB hd',
    lintegral_iUnion₀ hB hd']
  exact tsum_congr h

abbrev SideNests := Side → S42.Nest

/-- The nested lengths for which the selected jumps have the addresses `addr`. -/
def Cell (D : Nests → CornerPath) (A : Set CornerPath) {n : ℕ}
    (pick : CornerPath → Fin n → ℝ≥0 × S07.Side) (addr : Fin n → Side × List ℕ) :
    Set SideNests :=
  {N | D (fun a => N (ofSide7 a)) ∈ A ∧ ∀ i,
    ofSide7 (pick (D fun a => N (ofSide7 a)) i).2 = (addr i).1 ∧
    addressAt (N (addr i).1, ((pick (D fun a => N (ofSide7 a)) i).1 : ℝ)) = some (addr i).2}

section
variable {D : Nests → CornerPath} {A : Set CornerPath} {n : ℕ}
  {pick : CornerPath → Fin n → ℝ≥0 × S07.Side}

theorem measurableSet_cell (hD : Measurable D) (hA : MeasurableSet A) (hp : Measurable pick)
    (addr : Fin n → Side × List ℕ) : MeasurableSet (Cell D A pick addr) := by
  have hr : Measurable fun N : SideNests => D fun a => N (ofSide7 a) :=
    hD.comp (measurable_pi_iff.2 fun a => measurable_pi_apply (ofSide7 a))
  have hq : ∀ i, Measurable fun N : SideNests => pick (D fun a => N (ofSide7 a)) i :=
    fun i => (measurable_pi_iff.1 hp i).comp hr
  have he : {N : SideNests | ∀ i,
      ofSide7 (pick (D fun a => N (ofSide7 a)) i).2 = (addr i).1 ∧
      addressAt (N (addr i).1, ((pick (D fun a => N (ofSide7 a)) i).1 : ℝ)) = some (addr i).2} =
      ⋂ i, ((fun N : SideNests => (pick (D fun a => N (ofSide7 a)) i).2) ⁻¹'
          {a | ofSide7 a = (addr i).1} ∩
        (fun N : SideNests => (N (addr i).1, ((pick (D fun a => N (ofSide7 a)) i).1 : ℝ))) ⁻¹'
          {p | addressAt p = some (addr i).2}) := by
    ext N; simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage]
  have hm := MeasurableSet.iInter fun i => ((hq i).snd
    (show MeasurableSet {a | ofSide7 a = (addr i).1} from trivial)).inter
    (((measurable_pi_apply (X := fun _ : Side => S42.Nest) (addr i).1).prodMk
      (measurable_subtype_coe.comp (hq i).fst)) (measurableSet_addressAt (some (addr i).2)))
  exact (hr hA).inter (he.symm.subst (motive := fun S => MeasurableSet S) hm)

theorem cell_disjoint : Pairwise (Function.onFun Disjoint (Cell D A pick)) := by
  intro a b hab
  refine Set.disjoint_left.2 fun N ha hb => hab (funext fun i => ?_)
  have h1 := (ha.2 i).1.symm.trans (hb.2 i).1
  have h2 := (ha.2 i).2
  rw [h1, (hb.2 i).2] at h2
  exact Prod.ext h1 (Option.some.inj h2).symm

theorem ofSide7_injective : Function.Injective ofSide7 := fun a b h => by
  rw [← side7_ofSide7 a, h, side7_ofSide7]

theorem cell_addr (hi : ∀ v, Function.Injective (pick v)) {addr : Fin n → Side × List ℕ}
    {N : SideNests} (hN : N ∈ Cell D A pick addr) :
    Function.Injective addr ∧ ∀ i, (addr i).2 ≠ [] := by
  have hf := fun i => (addressAt_some.1 (hN.2 i).2).1
  refine ⟨fun i j hij => hi (D fun a => N (ofSide7 a)) ?_, fun i => (hf i).1⟩
  refine Prod.ext (NNReal.coe_injective ?_) (ofSide7_injective ?_)
  · rw [← (hf i).2.2, ← (hf j).2.2, hij]
  · rw [(hN.2 i).1, (hN.2 j).1, hij]

end

/-- The field samples, for one split. -/
theorem full_input {z : ℝ × ℝ} (hcell : RootedCellLaw 0 z) (hread : HasReader 0 z)
    (hjump : ∀ᵐ w ∂signedInputLaw z 0,
      FitsNests (duoNests (duoOf 0 w)) (branchPath (branchInField w.1 0 w.2)) ∧ JumpRead 0 w) :
    S07.FullMarkedLaw (signedInputLaw z 0) fun w => branchInField w.1 0 w.2 := by
  obtain ⟨m, D, hm, hD, hr⟩ := hread
  intro n pick hp hi f hf hfi hf1 A hA hj
  let N : DiskInput → SideNests := fun w s => nestLens s (duoOf 0 w)
  have hN : AEMeasurable N (signedInputLaw z 0) := by
    refine ⟨fun w s => m w (side7 s),
      measurable_pi_iff.2 fun s => (measurable_pi_apply (side7 s)).comp hm, ?_⟩
    filter_upwards [hr] with w hw
    funext s
    rw [← hw.1]
    simp only [N, duoNests, ofSide7_side7]
  have hgood : ∀ᵐ w ∂signedInputLaw z 0,
      D (fun a => N w (ofSide7 a)) = branchPath (branchInField w.1 0 w.2) ∧ JumpRead 0 w := by
    filter_upwards [hr, hjump] with w h1 h2
    exact ⟨h1.2.symm.trans (decodeNests_eq h2.1), h2.2⟩
  refine setLIntegral_eq_of_partition (ι := Fin n → Side × List ℕ)
    (B := fun addr => N ⁻¹' Cell D A pick addr)
    (fun addr => hN.nullMeasurableSet_preimage (measurableSet_cell hD hA hp addr))
    (fun a b hab => (cell_disjoint hab).preimage N) ?_ fun addr => ?_
  · refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hgood] with w ⟨h1, h2⟩
    simp only [mem_preimage, mem_iUnion, Cell, mem_ofPred_eq, h1]
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => h⟩
    choose σ v hσ _ _ _ using fun i => h2 _ _ (hj _ h i)
    exact ⟨fun i => (ofSide7 (pick _ i).2, σ i), h, fun i => ⟨rfl, hσ i⟩⟩
  · by_cases hne : (Cell D A pick addr).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
    obtain ⟨N0, hN0⟩ := hne
    obtain ⟨ha1, ha2⟩ := cell_addr hi hN0
    have hB := measurableSet_cell hD hA hp addr
    have hnull : NullMeasurableSet (N ⁻¹' Cell D A pick addr) (signedInputLaw z 0) :=
      hN.nullMeasurableSet_preimage hB
    have key := hcell n addr ha1 ha2 f hf hfi hf1 ((Cell D A pick addr).indicator 1)
      (measurable_one.indicator hB)
    rw [← lintegral_indicator₀ hnull, ← lintegral_indicator₀ hnull]
    refine Eq.trans (lintegral_congr_ae ?_) (key.trans (lintegral_congr_ae ?_))
    all_goals
      filter_upwards [hgood] with w ⟨h1, h2⟩
      by_cases hw : N w ∈ Cell D A pick addr
      swap
      · have hw' : (fun s => nestLens s (duoOf 0 w)) ∉ Cell D A pick addr := hw
        simp only [indicator_apply, mem_preimage, hw, hw', ite_false, zero_mul]
      have hw' : (fun s => nestLens s (duoOf 0 w)) ∈ Cell D A pick addr := hw
      simp only [indicator_apply, mem_preimage, hw, hw', ite_true, Pi.one_apply, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hA' := hw.1
      have hsel := hw.2 i
      rw [h1] at hA' hsel
      obtain ⟨σ, v, hσ, hv, hpay, hsize⟩ := h2 _ _ (hj _ hA' i)
      rw [hsel.1] at hσ hv hsize
      obtain rfl : σ = (addr i).2 := Option.some.inj (hσ.symm.trans hsel.2)
      rw [hv]
      simp only [Option.elim_some]
    · exact hpay (f i) (hfi i)
    · unfold branchJumpKernel
      rw [hsize]

/-- **Gap 7 of P469**, without further hypotheses. -/
theorem Gap7_of : CriticalFK.P469.Gap7 := by
  intro hL hB hF hScale h12 hC hR hLen hPath s hs
  have hcrit := critMap_of_path hPath
  filter_upwards [reader_forSplits hL hB hF h12 hScale 0 s hs,
    jumpRead_ae hL hB hF hScale h12 hC hR hLen hPath s hs, ae_restrict_mem measurableSet_Ioo]
    with u hr hj hu hcell
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  obtain ⟨hm, he⟩ := P463.transport_law hz 0
  have hX := (P463.readout_clipped hcrit _ hz).1
  rw [← full_clip, ← he]
  rw [← he] at hX
  exact full_unmap hm hX (full_clip.2 (full_input hcell hr hj))

end CriticalFK.P770

example : CriticalFK.P469.Gap7 := CriticalFK.P770.Gap7_of
#print axioms CriticalFK.P770.Gap7_of
