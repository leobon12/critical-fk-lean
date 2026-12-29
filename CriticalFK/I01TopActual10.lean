import CriticalFK.I01StatementsActual10Geometry
import CriticalFK.S20StatementsScales

/-! Lemma 10.16 from its two parts and the passage from certificates to good-time
witnesses (pp.191--196). The budget is lowered to one which grows slowly enough. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01.TopActual10

theorem exists_slow {p : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, p k n) :
    ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧ ∀ᶠ n in atTop, p (L n) n := by
  choose N hN using fun k => eventually_atTop.1 (h k)
  refine ⟨fun n => Nat.findGreatest (fun k => ∀ j ≤ k, N j ≤ n) n, ?_, ?_⟩
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b,
      eventually_ge_atTop ((Finset.range (b+1)).sup N)] with n hb hn
    exact Nat.le_findGreatest hb fun j hj =>
      (Finset.le_sup (f := N) (Finset.mem_range.2 (by omega))).trans hn
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    have := Nat.findGreatest_spec (P := fun k => ∀ j ≤ k, N j ≤ n) (Nat.zero_le n)
      (fun j hj => by obtain rfl : j = 0 := by omega
                      exact hn)
    exact hN _ _ (this _ le_rfl)

theorem levelTime_tendsto (hu : S20.U10_3_scales) {c : S20.ScaleParameters}
    {s : ℕ → S20.LargeParameters} (hs : S20.AdmissibleSequence c s) {level : ℕ → ℤ}
    (hl : ∀ᶠ n in atTop, level n ∈ S20.logLevels c (s n)) :
    Tendsto (fun n => levelTime c (s n) (level n)) atTop atTop := by
  obtain ⟨ε,l,u,hε,-,-,h⟩ := (hu c s hs).1 0
  have hv := hs.1
  have hR : (2:ℝ) ≤ c.shellRatio := by exact_mod_cast hv.2.2.2.2.2.2.2
  have hlog : 0 < Real.log c.shellRatio := Real.log_pos (by linarith)
  have ha : 1 < c.exponents.a := hv.1.2.2.2.2.2.2.2.1
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop hε).comp hs.2.1)
  filter_upwards [h,hl] with n hn hi
  refine (hn (Real.log c.shellRatio * level n) ?_).1
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.1 hi
  have h1 := (div_le_iff₀ hlog).1 (Int.ceil_le.1 h1)
  have h2 := (le_div_iff₀ hlog).1 (Int.le_floor.1 h2)
  have hN : (0:ℝ) ≤ (s n).N := Nat.cast_nonneg _
  have h3 : 0 ≤ c.aPlus * (s n).N := mul_nonneg (by linarith [hv.2.1]) hN
  have h4 : c.bMinus * (s n).N ≤ c.exponents.b * (s n).N :=
    mul_le_mul_of_nonneg_right hv.2.2.2.1.le hN
  constructor <;> nlinarith

theorem scale_nonneg (P : ℝ) : 0 ≤ S18.scale A P := (S18.A_pos _ _ _).le

theorem L10_16_actual_of (hs : OrdinarySeparator_actual) (ht : SeparatorTransfer_actual)
    (hb : U10_5_transfer_actual) (hu : S20.U10_3_scales) : L10_16_actual := by
  obtain ⟨N,m,ht⟩ := ht
  refine ⟨N, ?_⟩
  intro c buffers s interval e a level δ K hbuf hseq hξ he hδ hl hK E
  obtain ⟨L,hL,hLT⟩ := exists_slow fun k : ℕ =>
    hb N c buffers s interval e a level hbuf hseq hξ he hl ((k:ℝ)+1) (by positivity)
  let K' : ℕ → ℝ := fun n => min (L n) (K n)
  have hK' : Tendsto K' atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hL).eventually_ge_atTop b,
      hK.eventually_ge_atTop b] with n h1 h2 using le_min h1 h2
  have h1 := hs buffers.red c.moment e δ he hδ m (fun n => levelTime c (s n) (level n)) K'
    (levelTime_tendsto hu hseq hl) hK'
  have h2 := ht c buffers s interval e a level hbuf hseq he hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h2,hLT] with n h2 hLT
  have hP : unitPerimeter (levelTime c (s n) (level n)) = levelPerimeter c (s n) (level n) := rfl
  simp only [hP]
  unfold targetedRecords
  rw [Measure.map_apply Measurable.of_discrete MeasurableSpace.measurableSet_top,
    Measure.restrict_apply (MeasurableSet.of_discrete)]
  refine measure_mono ?_
  rintro y ⟨⟨hreg,-,hno⟩,hy⟩
  refine ⟨hy,hreg,fun hsep => hno ?_⟩
  obtain ⟨C,hC,hodd,hcost,hz⟩ := h2 y hy hreg _ hsep
  have h0 := scale_nonneg (levelPerimeter c (s n) (level n))
  refine ⟨C,hC,hodd,hcost.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h0),
    fun z hz' => ⟨(hz z hz').1, ?_⟩⟩
  refine hLT _ C ⟨_,hreg,rfl⟩ hC hodd (hcost.trans (mul_le_mul_of_nonneg_right ?_ h0)) hz z hz'
  exact (min_le_left _ _).trans (by linarith)

end CriticalFK.I01.TopActual10
