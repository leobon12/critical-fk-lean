import CriticalFK.P1295Match

/-! P1295: the matching passes to the limit. The finite tolerance is removed with a finite list
of candidates; areas are compared in [0,1], so that infinite values need no separate case. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1295
open I01 P559

/-- Bounded continuous injective coordinate of an area. -/
def unitArea (t : ℝ≥0∞) : ℝ := (ENNReal.orderIsoUnitIntervalBirational t : ℝ)

theorem continuous_unitArea : Continuous unitArea :=
  continuous_subtype_val.comp ENNReal.orderIsoUnitIntervalBirational.continuous

theorem unitArea_injective : Function.Injective unitArea :=
  Subtype.val_injective.comp ENNReal.orderIsoUnitIntervalBirational.injective

/-- Distance of a payload node from the node a of continuation i. -/
def gapOf (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address)
    (s : ℕ × S12.Address) (x : BlockJoint c) : ℝ :=
  max |unitArea (nodeArea (payloadTree (x.2.1 b).2 i (s.1+1) s.2)) -
      unitArea (nodeArea (continuation c b i x a))|
    |nodePerim (payloadTree (x.2.1 b).2 i (s.1+1) s.2) - nodePerim (continuation c b i x a)|

section
variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} {a : S12.Address}

theorem continuous_cont : Continuous fun x : BlockJoint c => continuation c b i x a := by
  unfold continuation; fun_prop

theorem continuous_pay (s : ℕ × S12.Address) :
    Continuous fun x : BlockJoint c => payloadTree (x.2.1 b).2 i (s.1+1) s.2 := by
  unfold payloadTree; fun_prop

theorem continuous_gapOf (s : ℕ × S12.Address) : Continuous (gapOf c b i a s) := by
  have h1 := continuous_unitArea.comp (continuous_nodeArea.comp (continuous_pay (b := b) (i := i) s))
  have h2 := continuous_unitArea.comp (continuous_nodeArea.comp (continuous_cont (b := b) (i := i) (a := a)))
  have h3 := continuous_nodePerim.comp (continuous_pay (b := b) (i := i) s)
  have h4 := continuous_nodePerim.comp (continuous_cont (b := b) (i := i) (a := a))
  exact (h1.sub h2).abs.max (h3.sub h4).abs

theorem gapOf_nonneg (s : ℕ × S12.Address) (x : BlockJoint c) : 0 ≤ gapOf c b i a s x :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem gapOf_le {τ : ℝ} (hτ : 0 ≤ τ) {s : ℕ × S12.Address} {x : BlockJoint c}
    (h : Near τ c b i a s x) : gapOf c b i a s x ≤ τ := by
  refine max_le ?_ h.2
  rw [h.1, sub_self, abs_zero]
  exact hτ

theorem near_of_gapOf {s : ℕ × S12.Address} {x : BlockJoint c} (h : gapOf c b i a s x = 0) :
    Near 0 c b i a s x := by
  have h1 := (le_max_left _ _).trans h.le
  have h2 := (le_max_right _ _).trans h.le
  exact ⟨unitArea_injective (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _)))), h2⟩

theorem open_mode : IsOpen {x : BlockJoint c | (x.2.2.2.1 (some b) i).1 = false} := by
  have h : Continuous fun x : BlockJoint c => (x.2.2.2.1 (some b) i).1 := by fun_prop
  exact (isOpen_discrete {false}).preimage h
end

section Extraction
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
  {c : FiniteChartCode} {b : Fin c.blocks}

/-- Matching in the limit: a node of an inherited continuation with positive perimeter has the
same area and perimeter as a node of a source-zero query of the same payload. -/
theorem limit_match (hx : IsBlockExtraction p F L) (hm : ∀ j, Measurable (finiteJointAt p F c j))
    (hc : ∀ bound, Covariant p F c b bound) (hi : ∀ bound, Invariant p c b bound)
    (ha : ∀ bound, ArcTight p c b bound) (ht : ∀ bound, ChildTight p F c b bound) :
    ∀ᵐ x ∂jointEnvelope p L c, ∀ i, (x.2.2.2.1 (some b) i).1 = false → ∀ a, a ≠ [] →
      0 < nodePerim (continuation c b i x a) → ∃ s : ℕ × S12.Address,
        s.2 ≠ [] ∧ (diskEntryQuery s.1).1 = 0 ∧ Near 0 c b i a s x := by
  have hp : IsPrimaryExtraction p := hx.1.1
  refine Measure.ae_sum_iff.2 fun bound => ?_
  refine ae_all_iff.2 fun i => ?_
  have main : ∀ a : S12.Address, a ≠ [] → ∀ n : ℕ, limitChartJoint p L c bound {x |
      (x.2.2.2.1 (some b) i).1 = false ∧ 1 / ((n : ℝ) + 1) < nodePerim (continuation c b i x a) ∧
      ∀ s : ℕ × S12.Address, s.2 ≠ [] → (diskEntryQuery s.1).1 = 0 → gapOf c b i a s x ≠ 0} = 0 := by
    intro a hane n
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    rw [zero_add]
    obtain ⟨S, hS, hev⟩ := match_uniform (b := b) hp (hc bound) (hi bound) (ha bound) (ht bound) i hane
      (δ := 1 / ((n : ℝ) + 1)) (by positivity) (ε := ε) (by exact_mod_cast hε)
    let U : ℕ → Set (BlockJoint c) := fun N => {x | (x.2.2.2.1 (some b) i).1 = false} ∩
      ({x | 1 / ((n : ℝ) + 1) < nodePerim (continuation c b i x a)} ∩
        ⋂ s ∈ S, {x | 1 / ((N : ℝ) + 1) < gapOf c b i a s x})
    have hU : ∀ N, IsOpen (U N) := fun N => open_mode.inter
      ((isOpen_lt continuous_const (continuous_nodePerim.comp continuous_cont)).inter
        (isOpen_biInter_finset fun s _ => isOpen_lt continuous_const (continuous_gapOf s)))
    have hle : ∀ N, limitChartJoint p L c bound (U N) ≤ ε := by
      intro N
      refine joint_open_le hx hm bound (hU N) ENNReal.coe_ne_top ?_
      have hsc : ∀ᶠ j in atTop, 2 / p.scale j ≤ 1 / ((N : ℝ) + 1) :=
        (tendsto_const_nhds.div_atTop hp.1).eventually (Iic_mem_nhds (by positivity))
      filter_upwards [hev, hsc] with j hj hsc
      refine (measure_mono ?_).trans hj
      rintro z ⟨h1, h2, h3⟩
      refine ⟨h1, le_of_lt h2, fun s hs hn => ?_⟩
      have h4 : 1 / ((N : ℝ) + 1) < gapOf c b i a s (finiteJointAt p F c j z) := mem_iInter₂.1 h3 s hs
      have h5 := gapOf_le (div_nonneg zero_le_two (hp.2.1 j).1.le) hn
      linarith
    have hmono : Monotone U := by
      intro N N' hN x hx
      refine ⟨hx.1, hx.2.1, mem_iInter₂.2 fun s hs => ?_⟩
      have h4 : 1 / ((N : ℝ) + 1) < gapOf c b i a s x := mem_iInter₂.1 hx.2.2 s hs
      refine lt_of_le_of_lt ?_ h4
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hN)
    calc _ ≤ limitChartJoint p L c bound (⋃ N, U N) := by
          refine measure_mono fun x hx => ?_
          obtain ⟨h1, h2, h3⟩ := hx
          have h4 : ∀ s ∈ S, ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) < gapOf c b i a s x := by
            intro s hs
            have hpos : 0 < gapOf c b i a s x :=
              lt_of_le_of_ne (gapOf_nonneg s x) (h3 s (hS s hs).1 (hS s hs).2).symm
            exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hpos)
          obtain ⟨N, hN⟩ := ((Finset.eventually_all S).2 h4).exists
          exact mem_iUnion.2 ⟨N, h1, h2, mem_iInter₂.2 hN⟩
      _ = ⨆ N, limitChartJoint p L c bound (U N) := hmono.measure_iUnion
      _ ≤ ε := iSup_le hle
  have hall : ∀ᵐ x ∂limitChartJoint p L c bound, ∀ (a : S12.Address), a ≠ [] → ∀ n : ℕ,
      ¬ ((x.2.2.2.1 (some b) i).1 = false ∧ 1 / ((n : ℝ) + 1) < nodePerim (continuation c b i x a) ∧
      ∀ s : ℕ × S12.Address, s.2 ≠ [] → (diskEntryQuery s.1).1 = 0 → gapOf c b i a s x ≠ 0) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun hane => ae_all_iff.2 fun n => ?_
    exact measure_eq_zero_iff_ae_notMem.1 (main a hane n)
  filter_upwards [hall] with x hxa hmode a hane hper
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hper
  by_contra hcon
  refine hxa a hane n ⟨hmode, hn, fun s h1 h2 h3 => hcon ⟨s, h1, h2, near_of_gapOf h3⟩⟩

/-- The root area is read from the payload. -/
theorem limit_root (hx : IsBlockExtraction p F L) (hm : ∀ j, Measurable (finiteJointAt p F c j)) :
    ∀ᵐ x ∂jointEnvelope p L c, ∀ i,
      nodeArea (continuation c b i x []) = ((x.2.1 b).2.1 i).2.1 := by
  refine ae_all_iff.2 fun i => ?_
  have h1 : Continuous fun x : BlockJoint c => nodeArea (continuation c b i x []) :=
    continuous_nodeArea.comp continuous_cont
  have h2 : Continuous fun x : BlockJoint c => ((x.2.1 b).2.1 i).2.1 := by fun_prop
  exact joint_closed hx hm (isClosed_eq h1 h2) fun bound j z hz => finite_root p F c b bound j i hz
end Extraction

end CriticalFK.P1295
