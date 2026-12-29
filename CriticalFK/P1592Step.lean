import CriticalFK.P1592Along

/-! P1592: the first step: limit of area and tree of an inherited entry, along coupled words. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1592
open I01 P564 P1193

variable {u r : ℝ} {m : EntryMode} {e : EntryExtra} {κ : ℕ → S07.CornerPath → EntryMode × EntryExtra} {P : ℕ → ℝ} {n : ℕ → ℕ}
  {m' : ℕ → EntryMode} {Z : Type} [MeasurableSpace Z] {Q : Measure Z} {w : ℕ → Z → P1193.Word} {p : Z → S07.CornerPath}

/-- Area, root and children at the limit. -/
def limWhole (r : ℝ) (m : EntryMode) (x : S07.CornerPath × (ℕ → Pair)) : ℝ≥0∞ × RootData × (ℕ → S12.PrimaryInput) :=
  (∑' i, (x.2 i).1, rootLim r m x.1, fun i => (x.2 i).2)

theorem limWhole_measurable (r : ℝ) (m : EntryMode) : Measurable (limWhole r m) := by
  have h1 : Measurable fun x : S07.CornerPath × (ℕ → Pair) => ∑' i, (x.2 i).1 :=
    Measurable.tsum fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have h2 : Measurable fun (x : S07.CornerPath × (ℕ → Pair)) (i : ℕ) => (x.2 i).2 :=
    measurable_pi_iff.2 fun i => measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)
  exact h1.prodMk (((rootLim_measurable r m).comp measurable_fst).prodMk h2)

theorem whole_measurable (d : ℕ) : Measurable (whole d) := by
  obtain ⟨_, _, _⟩ := good_pair
  obtain ⟨_, _, _⟩ := good_root
  obtain ⟨_, _, _⟩ := good_input
  exact (whole_continuous d).measurable

/-- The limit law at the depth `d + 1`. -/
def stepLaw (d : ℕ) (K : Kernel Data Pair) [IsMarkovKernel K] (r : ℝ) (m : EntryMode) (hG : GoodLimit u κ) : Measure Pair :=
  (S07.cornerLaw (u, 1 - u) ⊗ₘ kidsLim K r hG.meas).map fun x => whole d (limWhole r m x)

theorem stepLaw_prob (d : ℕ) (K : Kernel Data Pair) [IsMarkovKernel K] (r : ℝ) (m : EntryMode) (hG : GoodLimit u κ) :
    IsProbabilityMeasure (stepLaw d K r m hG) := by
  have := corner_prob hG.mem
  exact prob_map inferInstance ((whole_measurable d).comp (limWhole_measurable r m))

theorem step_along {d : ℕ} {K : Kernel Data Pair} [IsMarkovKernel K] (hB : FiniteBranch) (hS : SplitArea) (hK : IsKernel d K) (hm : Reg m e)
    (hb : m.1 = false) (hr : 0 < r) (hG : GoodLimit u κ) (h : Coupled u r m e κ P n m' Q w p) (I : Finset S12.Address)
    (f : (ℝ≥0∞ × (I → Unit ⊕ S12.PrimaryNode)) →ᵇ ℝ) :
    Tendsto (fun j => ∫ z, f (P564.cut I z) ∂cutLaw (d + 1) (P j) (n j) (m' j)) atTop
      (𝓝 (∫ z, f (P564.cut I z) ∂stepLaw d K r m hG)) := by
  have hC := corner_prob hG.mem
  obtain ⟨_, _, _⟩ := good_pair
  obtain ⟨_, _, _⟩ := good_root
  obtain ⟨_, _, _⟩ := good_input
  obtain ⟨_, _, _⟩ := good_slot
  obtain ⟨k₀, hk₀⟩ := covers_exists I
  choose μ hμ hμ1 hR hs using fun j => hB (n j) (h.start j).1 (m' j) (h.start j).2.1 (h.start j).2.2
  -- the readings
  have cg : Continuous fun z : ℝ≥0∞ × (RootData × (ℕ → S12.PrimaryInput)) => P564.cut I (whole d z) :=
    (P564.continuous_cut I).comp (whole_continuous d)
  let g : (ℝ≥0∞ × (RootData × (ℕ → S12.PrimaryInput))) →ᵇ ℝ := f.compContinuous ⟨_, cg⟩
  let A : ℕ → Room → ℝ≥0∞ := fun j ω => area (P j) ω.1
  let V : ℕ → ℕ → Room → ℝ≥0∞ × (RootData × (ℕ → S12.PrimaryInput)) := fun k j ω =>
    pack k k₀ (rootData (P j) (n j) (m' j) ω.2.1, childPair d (P j) (n j) (m' j) ω.2.1 ω.2.2)
  let V' : ℕ → S07.CornerPath × (ℕ → Pair) → ℝ≥0∞ × (RootData × (ℕ → S12.PrimaryInput)) := fun k x => pack k k₀ (rootLim r m x.1, x.2)
  have mV : ∀ k j, Measurable (V k j) := fun k j =>
    (pack_continuous k k₀).measurable.comp ((childPair_joint d (P j) (n j) (m' j)).comp measurable_snd)
  have mV' : ∀ k, Measurable (V' k) := fun k =>
    (pack_continuous k k₀).measurable.comp (((rootLim_measurable r m).comp measurable_fst).prodMk measurable_snd)
  have mA : ∀ j, Measurable (A j) := fun j => (area_measurable (P j)).comp measurable_fst
  have mA' : Measurable fun x : S07.CornerPath × (ℕ → Pair) => ∑' i, (x.2 i).1 := measurable_fst.comp (limWhole_measurable r m)
  have main := squeeze_law (good_root.prod good_input.pi) (μ := μ) (ν := S07.cornerLaw (u, 1 - u) ⊗ₘ kidsLim K r hG.meas)
    hμ inferInstance (A := A) (S := fun k j ω => (V k j ω).1) (W := fun j ω => (V 0 j ω).2) mA (fun k j => measurable_fst.comp (mV k j))
    (fun j => measurable_snd.comp (mV 0 j)) (A' := fun x => ∑' i, (x.2 i).1) (S' := fun k x => (V' k x).1) (W' := fun x => (V' 0 x).2)
    mA'.aemeasurable (fun k => (measurable_fst.comp (mV' k)).aemeasurable) (measurable_snd.comp (mV' 0)).aemeasurable
    (fun k => .of_forall fun j => by
      filter_upwards [hs j] with ω hω
      exact first_le d (P j) (n j) (m' j) ω.2.1 ω.2.2 ω.1 hω.1 k)
    (by
      filter_upwards [eventually_ge_atTop k₀] with k hk g
      exact pack_tendsto hk hK hm hb hr hG h hR g)
    (fun g => by
      have a := area_limit h.near.scale hr h.near.size g
      rw [← sum_area hS hG.mem hr K hG.meas hG.jump (by
        filter_upwards [hG.reg] with v hv i
        exact (hK _ _ _ (hv i).2 (mul_pos hr (hv i).1)).area (mul_pos hr (hv i).1) (hv i).2) g] at a
      refine a.congr fun j => ?_
      rw [← hμ1 j]
      exact im measurable_fst (g.continuous.measurable.comp (area_measurable (P j))))
    (.of_forall fun x => ENNReal.tendsto_nat_tsum fun i => (x.2 i).1) g
  -- the limit
  have e1 : ∫ z, f (P564.cut I z) ∂stepLaw d K r m hG =
      ∫ x, g (∑' i, (x.2 i).1, (V' 0 x).2) ∂(S07.cornerLaw (u, 1 - u) ⊗ₘ kidsLim K r hG.meas) := by
    refine (im ((whole_measurable d).comp (limWhole_measurable r m)) (f.continuous.measurable.comp (P564.measurable_cut I))).trans
      (integral_congr_ae (.of_forall fun x => ?_))
    exact congrArg f (whole_congr hk₀ d _ _ fun i hi => (ite_eq_left hi).symm)
  rw [e1]
  -- the finite side
  have hd : Tendsto (fun j => ∫ z, f (P564.cut I z) ∂cutLaw (d + 1) (P j) (n j) (m' j) - ∫ ω, g (A j ω, (V 0 j ω).2) ∂μ j) atTop (𝓝 0) := by
    have b := (bad_small k₀ h hR).const_mul (2 * ‖f‖)
    rw [mul_zero] at b
    refine squeeze_zero_norm (fun j => ?_) b
    have := hμ j
    have mf : Measurable fun x : S08.Filling × Seeds => f (P564.cut I (readE (d + 1) (P j) (m' j) x)) :=
      f.continuous.measurable.comp ((P564.measurable_cut I).comp (readE_measurable (d + 1) (P j) (m' j)))
    have c1 : ∫ z, f (P564.cut I z) ∂cutLaw (d + 1) (P j) (n j) (m' j) = ∫ ω, f (P564.cut I (readE (d + 1) (P j) (m' j) ω.1)) ∂μ j := by
      rw [← im measurable_fst mf, hμ1 j]
      exact im (readE_measurable (d + 1) (P j) (m' j)) (f.continuous.measurable.comp (P564.measurable_cut I))
    have mg : Measurable fun ω => g (A j ω, (V 0 j ω).2) := g.continuous.measurable.comp ((mA j).prodMk (measurable_snd.comp (mV 0 j)))
    have mf1 : Measurable fun ω : Room => f (P564.cut I (readE (d + 1) (P j) (m' j) ω.1)) := mf.comp measurable_fst
    rw [c1, ← integral_sub (Integrable.of_bound mf1.aestronglyMeasurable ‖f‖ (.of_forall fun x => f.norm_coe_le_norm _))
      (Integrable.of_bound mg.aestronglyMeasurable ‖g‖ (.of_forall fun x => g.norm_coe_le_norm _)), ← integral_const_mul]
    have mB : Measurable fun ω : Room => if Bad k₀ ω.2.1 then (1 : ℝ) else 0 :=
      (Measurable.of_discrete (f := fun q : P1193.Word => if Bad k₀ q then (1 : ℝ) else 0)).comp (measurable_fst.comp measurable_snd)
    refine norm_integral_le_of_norm_le ((Integrable.of_bound mB.aestronglyMeasurable 1 (.of_forall fun ω => by split_ifs <;> simp)).const_mul _) ?_
    filter_upwards [hs j] with ω hω
    split_ifs with hbad
    · rw [mul_one, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
    · have := tree_built hk₀ (d := d) hω (not_not.1 hbad) (P j)
      rw [this, mul_zero]
      exact le_of_eq (by rw [show g (A j ω, (V 0 j ω).2) = _ from rfl]; exact norm_eq_zero.2 (sub_self _))
  have := hd.add main
  rw [zero_add] at this
  exact this.congr fun j => sub_add_cancel _ _

end CriticalFK.P1592
