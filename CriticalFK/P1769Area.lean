import CriticalFK.P1769Mass
import CriticalFK.P1858
import CriticalFK.P1469
import CriticalFK.P967Disks
import CriticalFK.P1624Assembly

/-! P1769: one surface. For almost every sample and marks of a chart the area of every caller below an entry of the limit is the area
(total area `exp (2 h)`) of the limit of its cells (`areas_ae`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1769
open I01 S08
open P1822 (entryAt)

theorem area_continuous : Continuous P1624.nodeArea := by
  refine continuous_sum_dom.2 ⟨continuous_const, ?_⟩
  change Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.1
  fun_prop

theorem normal_area (e : EntryMode) (T : S12.PrimaryInput) (a : S12.Address) : P1624.nodeArea (normalTree e T a) = P1624.nodeArea (T a) := by
  unfold normalTree
  cases T a with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} {a : S12.Address}

/-- The area in the finite cut counts the flags. -/
theorem finite_area {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) :
    P1624.nodeArea ((finiteChartCut c x P m).2.2 (some b) i a) =
      ENNReal.ofReal (pairAreaUnit P * ((entryFlags c b i a x P m).card / 2 : ℝ)) := by
  have none_case : entryAt c b i a x P m = none → (entryFlags c b i a x P m).card = 0 := fun h => by simp [entryFlags, h]
  change P1624.nodeArea ((((cutEntry c x P m (some b) i).map (fun d => callerTree x.2.1 d P (pairAreaUnit P))).getD S12.emptyPrimary) a) = _
  cases h : cutEntry c x P m (some b) i with
  | none =>
    rw [none_case (by simp [entryAt, h])]
    simp [S12.emptyPrimary, P1624.nodeArea]
  | some d =>
    simp only [Option.map_some, Option.getD_some, callerTree]
    cases h' : descendCaller x.2.1 d a with
    | none =>
      rw [none_case (by simp [entryAt, h, h'])]
      simp [P1624.nodeArea]
    | some e =>
      rw [entryFlags_card hx (d := e) (by simp [entryAt, h, h'])]
      simp only [P1624.nodeArea, callerNode]
      congr 2
      push_cast; ring

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {m : MosaicMarks}

/-- If the cuts converge, the shares of the flags converge. -/
theorem Fair.quota_lim (F : Fair x ω c m) {C : P591.CutEntries c}
    (h : Tendsto (fun j => (finiteChartCut c (x.primary.finite j ω) (x.primary.scale j) m).2) atTop (𝓝 C)) (b : Fin c.blocks) (i : ℕ)
    (a : S12.Address) : P1624.nodeArea (C.2 (some b) i a) ≠ ⊤ ∧ Tendsto (Fair.quota x c b i a (ω, m)) atTop
      (𝓝 ((P1624.nodeArea (C.2 (some b) i a)).toReal / Real.exp (2 * x.height ω))) := by
  obtain ⟨η, c', G⟩ := F.good
  obtain ⟨-, -, -, -, -, -, -, hunit⟩ := G.sound.spatial
  have hc : Continuous fun C : P591.CutEntries c => P1624.nodeArea (C.2 (some b) i a) := by
    refine area_continuous.comp ?_
    exact (continuous_apply a).comp ((continuous_apply i).comp ((continuous_apply (some b)).comp continuous_snd))
  have h1 := (hc.tendsto C).comp h
  have h2 : Tendsto (fun j => ENNReal.ofReal (pairAreaUnit (x.primary.scale j) *
      ((entryFlags c b i a (x.primary.finite j ω) (x.primary.scale j) m).card / 2 : ℝ))) atTop (𝓝 (P1624.nodeArea (C.2 (some b) i a))) :=
    h1.congr' (F.real.mono fun j hj => finite_area hj)
  set A := P1624.nodeArea (C.2 (some b) i a)
  have hE := Real.exp_pos (2 * x.height ω)
  have hu : ∀ j, 0 ≤ pairAreaUnit (x.primary.scale j) := fun j => P594.pairAreaUnit_nonneg _
  have hA : A ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto_of_tendsto' h2 ((ENNReal.continuous_ofReal.tendsto _).comp hunit) fun j => ?_)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hu j))
    have h3 : (entryFlags c b i a (x.primary.finite j ω) (x.primary.scale j) m).card ≤ _ := Finset.card_le_univ _
    have h4 : (Fintype.card (ST1.Flag (ST4.size (x.primary.finite j ω).1)) : ℝ) = 4 * (((x.primary.finite j ω).1 : ℝ) + 1) := by
      rw [P84.flag_card]; simp [ST4.size]
    have h5 := (Nat.cast_le (α := ℝ)).2 h3
    rw [h4] at h5
    linarith
  refine ⟨hA, (((ENNReal.tendsto_toReal hA).comp h2).div hunit hE.ne').congr' ?_⟩
  filter_upwards [hunit.eventually (lt_mem_nhds hE)] with j h3
  have hu0 : pairAreaUnit (x.primary.scale j) ≠ 0 := fun h => by rw [h, zero_mul] at h3; exact lt_irrefl _ h3
  rw [Pi.div_apply, Function.comp_apply, ENNReal.toReal_ofReal (mul_nonneg (hu j) (by positivity)), Fair.quota]
  have h4 : ((x.primary.finite j ω).1 : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The area of each caller below the entries is the area of its place. -/
def AreaOfPlace : P1624.SurfaceStatement := fun x L c b s => ∀ i a, P1624.nodeArea (P1624.trees L c b s i a) =
  ENNReal.ofReal (Real.exp (2 * x.height s.1)) * ((x.sphere s.1).1.1.1.2 : Measure ST1.Sphere) (rawCell x c b i a s)

theorem fair_ae (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hT : S02.T1_1) (h9 : S08.P5_9) (hW : S43.WholePlane)
    (hM : S43.WholePlaneMobius) {κ : SurfaceKind} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T F L)
    (hc : c.Separable) (hr : c.HasReservoir) : ∀ᵐ s ∂allChartMeasure x.primary c, Fair x s.1 c s.2 := by
  have hp := P599.marked_of_surface κ x hx.1
  obtain ⟨ν,B,-,-,hB,dx⟩ := P1471.trees h1 h3 κ
  obtain ⟨-,-,hP,mf,-⟩ := (P1471.kind_of hp).basic
  have := P599.Cut.markLaw_sfinite
  have nodes := ae_all_iff.2 fun b : Fin c.blocks => ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun a : S12.Address =>
    P1822.cellFromNodes h1 h3 κ Ω x T F L hx c ⟨hc, hr⟩ b i a
  have rope : ∀ᵐ s ∂allChartMeasure x.primary c, P1471.Rope c x.primary.scale (fun j => x.primary.finite j s.1) (x.primary.limit s.1).tree s.2 := by
    refine (ae_allCharts x.primary c _).2 fun bound => ?_
    have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
      (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (mf j)))
    refine (ae_restrict_iff' hS).2 ?_
    filter_upwards [P1471.knots_ae h1 h3 hp c (dx Ω x.primary hp).2 bound] with z a1 hz
    exact P1471.Knots.rope hB hP (a1 hz)
  have one : ∀ᵐ s ∂allChartMeasure x.primary c, (∃ η c', P1858.Good x s.1 η c') ∧ P1824.Sample x s.1 ∧
      ∀ᵐ p ∂((x.sphere s.1).1.1.1.2 : Measure ST3.Sphere), ∀ n, Tight n (p, (x.sphere s.1).1.1.2) := by
    refine ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (p := fun ω => (∃ η c', P1858.Good x ω η c') ∧ P1824.Sample x ω ∧
      ∀ᵐ p ∂((x.sphere ω).1.1.1.2 : Measure ST3.Sphere), ∀ n, Tight n (p, (x.sphere ω).1.1.2)) ?_)
    filter_upwards [P1858.good_ae h1 h3 hT (P1577.CLE4SphereLaw_of hW hM) h9 hx.1, P1824.sample_ae h1 h3 hT h9 hx.1,
      P1824.sphere_marked hx.1 (P192.marked_of_sample (tight_ae hT h9 hW hM))] with ω a1 a2 a3
    exact ⟨a1.1, a2, a3⟩
  filter_upwards [nodes, rope, one] with s a1 a2 a3
  exact ⟨a3.1, a3.2.1, a3.2.2, a2, a1⟩

/-- **The areas of the nodes are the areas of their places**, on one surface. -/
theorem areas_ae (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hT : S02.T1_1) (h9 : S08.P5_9) (hW : S43.WholePlane)
    (hM : S43.WholePlaneMobius) : P1624.OnSurfaces AreaOfPlace := by
  intro κ Ω _ x T F L hx c hc hr
  have hp := P599.marked_of_surface κ x hx.1
  obtain ⟨A,hA,hAl⟩ := P1468.Gap1_of h1 h3 κ c hc
  obtain ⟨B,hB,hBl⟩ := P1469.Gap2_of h1 h3 κ c hc
  have hm := (hA.comp P599.treeMarks_measurable).prodMk (hB.comp P599.treeMarks_measurable)
  have hL := P599.Cut.cut_eq P967.cut_borel P967.readout_borel hx c (fun v => (A (P599.treeMarks v),B (P599.treeMarks v))) hm (by
    filter_upwards [hAl Ω x.primary hp,hBl Ω x.primary hp] with z hz hz'
    exact hz.prodMk_nhds hz')
  filter_upwards [fair_ae h1 h3 hT h9 hW hM hx hc hr, hL, hBl Ω x.primary hp] with s F e hs b i a
  obtain ⟨g1, g2⟩ := F.quota_lim hs b i a
  have e2 : P1624.nodeArea (P1624.trees L c b s i a) = P1624.nodeArea ((B ((x.primary.limit s.1).tree, s.2)).2 (some b) i a) := by
    unfold P1624.trees entryData
    dsimp only
    rw [normal_area, e]; rfl
  rw [e2]
  have h5 := F.mass g2
  have hE := Real.exp_pos (2 * x.height s.1)
  refine Eq.trans ?_ (congrArg (ENNReal.ofReal (Real.exp (2 * x.height s.1)) * ·) h5.symm)
  rw [← ENNReal.ofReal_mul hE.le, mul_div_cancel₀ _ hE.ne', ENNReal.ofReal_toReal g1]

end CriticalFK.P1769
#print axioms CriticalFK.P1769.areas_ae
