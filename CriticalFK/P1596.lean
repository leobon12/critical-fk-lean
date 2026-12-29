import CriticalFK.P1596Law
import CriticalFK.P1596Fan

/-! P1596: from the mass of a tree of callers in one critical disk to the mass of a chart code under the
finite Palm law (`P1302.Gap4`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1596
open I01 S03 S48 P659 P1404
open P1302 (ShadowAt ChartOutcome chartCode chartMass ringMass callerMass FanMass PeelingMass InBounds setTape)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks}

/-- The good charts with the code o. -/
def codeSetAt (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (o : ChartOutcome) : Set PalmSample :=
  {x | Good c P x m ∧ chartCode c x P m = o ∧ 0 < palmBlue x ∧ 0 < palmRed x}

theorem bit_ae (P : ℝ) : ∀ᵐ x ∂pairLaw P, x.2.2.2 = false := by
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (palmWeight_measurable P)).mpr
  exact Filter.Eventually.of_forall fun x hx => (weight_support hx).1

/-- The retained disks are read from the map, so the sum over them costs nothing. -/
theorem lists_sum {K : ℝ} (hK : 1 ≤ K) (hP : 0 < P) (k : RawChartKey c) (s : List (ℕ × ℕ)) (o : ChartOutcome) :
    ∑' l, pairLaw P (ShadowAt c K P m k l s o) ≤ pairLaw P (codeSetAt c P m o) := by
  set B := codeSetAt c P m o
  let T : P1118.DiskLists c → Set PalmSample := fun l => {x | P1118.listsOf c x P m = l}
  have hT : ∀ l, MeasurableSet (T l) := fun l =>
    measurableSet_setOfPred.2 ((lists_measurable c P l).comp (measurable_id.prodMk measurable_const))
  have hd : Pairwise (Function.onFun Disjoint T) := fun l l' h =>
    disjoint_left.2 fun x h1 h2 => h (h1.symm.trans h2)
  have h1 : ∀ l, pairLaw P (ShadowAt c K P m k l s o) ≤ (pairLaw P).restrict B (T l) := by
    intro l
    rw [Measure.restrict_apply (hT l)]
    refine measure_mono_ae ?_
    filter_upwards [bit_ae P] with x hb hx
    obtain ⟨h1, h2, h3, h4⟩ := shadow_real c hx hb
    have h5 : ∀ n ∈ [palmBlue x, palmRed x], 0 < n := by
      intro n hn
      have := (h4.1 n (List.mem_append_right _ hn)).1
      have h6 : 0 < P / K := by positivity
      exact_mod_cast h6.trans_le this
    exact ⟨h2, h1, h3, h5 _ (by simp), h5 _ (by simp)⟩
  calc _ ≤ ∑' l, (pairLaw P).restrict B (T l) := ENNReal.tsum_le_tsum h1
    _ = (pairLaw P).restrict B (⋃ l, T l) := (measure_iUnion hd hT).symm
    _ ≤ _ := (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ B)

theorem code_bound (hF : FanMass) (hP : 0 < P) (o : ChartOutcome) :
    pairLaw P (codeSetAt c P m o) ≤ (codeIntensity P univ)⁻¹ * chartMass P o := by
  have hr : U3_ring := P84.U3_ring_of P70.U3_tutte_of P73.U3_gasketWeights_of P73.E3_3_of
  rcases eq_empty_or_nonempty (codeSetAt c P m o) with h0 | ⟨x, hx, hxo, hxb, hxr⟩
  · rw [h0, measure_empty]; exact zero_le
  have hper : ∀ y ∈ codeSetAt c P m o, wordRuns (readCode y).2.1 = o.1 ∧
      (readCode y).1 = (o.1.length, o.1.sum) ∧ 0 < o.1.length ∧ 0 < o.1.sum := by
    rintro y ⟨hy, hyo, hb, hd⟩
    obtain ⟨h1, h2⟩ := central_runs hr y hy.2.2
    have h3 : P1302.centralRuns y = o.1 := congrArg Prod.fst hyo
    rw [h3] at h1
    have hb' : 0 < (readCode y).1.1 := by rw [h2]; exact hb
    have h4 := runs_length (readCode y).2.1
    have h5 := runs_sum (readCode y).2.1 hb'
    rw [← h1] at h4 h5
    refine ⟨h1.symm, Prod.ext h4.symm h5.symm, by rw [h4]; exact hb', ?_⟩
    rw [h5, h2]; exact hd
  obtain ⟨-, -, hk, hl⟩ := hper x ⟨hx, hxo, hxb, hxr⟩
  let n : Bool → ℕ := fun s => if s then o.1.sum else o.1.length
  have hn : ∀ s, 0 < n s := by rintro (_ | _); exacts [hk, hl]
  let F : Bool → Set FanInput := fun s => toMeasurable (fanLaw (n s)) (fanEvent c x P m s)
  have hFm : ∀ s, MeasurableSet (F s) := fun s => measurableSet_toMeasurable _ _
  have hsub : codeSetAt c P m o ⊆ (fun y => (readCode y, tapes hr y)) ⁻¹' codeSet o.1.length o.1.sum o.1 F := by
    intro y hy
    obtain ⟨h1, h2, -, -⟩ := hper y hy
    refine ⟨⟨h2, h1⟩, fun s => subset_toMeasurable _ _ (fan_mem hr hx hy.1 (hy.2.1.trans hxo.symm) s ?_)⟩
    cases s
    · change 0 < (readCode y).1.1; rw [h2]; exact hk
    · change 0 < (readCode y).1.2; rw [h2]; exact hl
  have hG : Measurable fun y => (readCode y, tapes hr y) := readCode_measurable.prodMk (tapes_measurable hr)
  have hfan : ∀ s, fanLaw (n s) (F s) ≤ ∏ a ∈ sideCallers c s, ((codeAt c x P m a).map callerMass).getD 1 := by
    intro s
    rw [measure_toMeasurable]
    refine (fan_bound hF hr hx.2.2 hx s (hn s)).trans_eq (Finset.prod_congr rfl fun a ha => ?_)
    obtain ⟨d, hd⟩ := caller_some (alive_of hx) (mem_side.1 ha).1
    simp only [theCode, codeAt, hd, Option.map_some, Option.getD_some]
  calc _ ≤ pairLaw P ((fun y => (readCode y, tapes hr y)) ⁻¹' codeSet o.1.length o.1.sum o.1 F) := measure_mono hsub
    _ = ((mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw)) (codeSet o.1.length o.1.sum o.1 F) := by
        rw [← joint_law hr hP, Measure.map_apply hG (codeSet_measurable hFm)]
    _ ≤ _ := code_mass hP hk o.1 hFm
    _ ≤ (codeIntensity P univ)⁻¹ * (ringMass P o.1 *
          ((∏ a ∈ sideCallers c false, ((codeAt c x P m a).map callerMass).getD 1) *
            ∏ a ∈ sideCallers c true, ((codeAt c x P m a).map callerMass).getD 1)) := by
        rw [ringMass, ← mul_assoc (ENNReal.ofReal (perimeterDensity P o.1.length))]
        gcongr
        · exact hfan false
        · exact hfan true
    _ = _ := by
        rw [chartMass, ← hxo, mass_split, Fintype.prod_bool, mul_comm (∏ a ∈ sideCallers c false, _)]

/-- **From one disk to the Palm map.** -/
theorem peeling (hF : FanMass) : PeelingMass := by
  intro c _ _
  obtain ⟨P₀, h1, h2⟩ := code_floor
  refine ⟨(Real.exp (-3) / 2)⁻¹, P₀, fun P hP K m k s o hK => ?_⟩
  have hP0 : 0 < P := by linarith
  refine (lists_sum hK hP0 k s o).trans ((code_bound hF hP0 o).trans ?_)
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  gcongr
  exact h2 P hP

theorem Gap4_of : CriticalFK.P1302.Gap4 := peeling

#print axioms Gap4_of
end CriticalFK.P1596
