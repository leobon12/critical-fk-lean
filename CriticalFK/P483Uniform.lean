import CriticalFK.P483Words
import CriticalFK.P483Split
import CriticalFK.P483Mix
import CriticalFK.P163
import CriticalFK.P162
import CriticalFK.P149CornerLaw
import CriticalFK.S48StatementsStep

/-! P483: `S48.UniformStart`, no hypotheses: `P483.mixed` for the kernels of P163, the start being the uniform split;
the word of a sequence carries the whole sequence, since the peeling stops. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical unitInterval
namespace CriticalFK.P483
open S08 F14

theorem corner_law : S07.L5_1 := P149.L5_1_of
theorem sequences : S08.L5_10b := P160.L5_10b_of recursion
theorem local_coupling : ∀ P b z, ConvergingStarts P b z → LocalCoupling P b z :=
  (P163.L5_10_of (P163.L5_10f_of (P161.E5_1_of recursion) (P162.L5_10e_of recursion) corner_law sequences
    (P161.L5_10d_of recursion))).2.1

/-- The two kernels: peeling sequences and corner paths. -/
def sys : P166.Sys PeelingSequence S07.CornerPath SideLengths (ℝ × ℝ) := P163.routeSys corner_law sequences
lemma sys_approx : sys.Approx := P163.routeSys_approx corner_law sequences local_coupling
lemma sys_kernel (b : SideLengths) : sys.κ b = peelingSequenceLaw b := rfl
lemma sys_path (z : ℝ × ℝ) : sys.κ' z = P163.positiveCorner z := rfl
lemma sys_marked {P : ℕ → ℝ} (hP : ∀ n, 1 < P n) {b : ℕ → SideLengths} {w : ℕ → PeelingSequence}
    {v : S07.CornerPath} (h : sys.Marked P b w v) : MarkedPreterminal P b w v :=
  (P163.routeSys_marked corner_law sequences hP).1 h

def start (u : I) : ℝ × ℝ := ((u : ℝ), 1 - (u : ℝ))
lemma measurable_start : Measurable start :=
  measurable_subtype_coe.prodMk (measurable_const.sub measurable_subtype_coe)

abbrev Sample := I × (S07.CornerPath × P166.Seeds)
abbrev sampleLaw : Measure Sample := mixLaw sys start measurable_start

variable {k : ℕ} {w : Sample → PeelingSequence}

lemma word_law (hw : Measurable w)
    (H : ∀ u, (P166.pairKernel sys (start u)).map (fun q => w (u, q)) = sys.κ (S48.splitOf k u)) :
    sampleLaw.map (fun y => (S48.splitOf k y.1, S48.stopWord (w y))) = S48.wordLaw k := by
  have := P163.countable_step
  have := P163.countable_lengths
  have hm : Measurable fun y : Sample => (S48.splitOf k y.1, S48.stopWord (w y)) :=
    ((measurable_splitOf k).comp measurable_fst).prodMk (measurable_stopWord.comp hw)
  ext A hA
  have hs : Measurable fun b : SideLengths => (peelingSequenceLaw b).map fun s => (b, S48.stopWord s) := .of_discrete
  rw [Measure.map_apply hm hA, sampleLaw, mixLaw,
    Measure.compProd_apply (hm hA), S48.wordLaw, Measure.bind_apply hA hs.aemeasurable,
    lintegral_map (.of_discrete) (measurable_splitOf k)]
  refine lintegral_congr fun u => ?_
  have hp : Measurable fun s : PeelingSequence => (S48.splitOf k u, S48.stopWord s) :=
    measurable_const.prodMk measurable_stopWord
  have hu : Measurable fun q => w (u, q) := hw.comp measurable_prodMk_left
  rw [← sys_kernel, ← H u, Measure.map_map hp hu, Measure.map_apply (hp.comp hu) hA]
  rfl

lemma path_law : sampleLaw.map (fun y => y.2.1) = S07.uniformSplitLaw 1 := by
  ext A hA
  have hm : Measurable fun y : Sample => y.2.1 := measurable_snd.fst
  have hc := P165.measurable_cornerLaw corner_law
  have hs : Measurable fun u : ℝ => S07.cornerLaw (1 * u, 1 * (1 - u)) := hc.comp (by fun_prop)
  rw [Measure.map_apply hm hA, sampleLaw, mixLaw, Measure.compProd_apply (hm hA), S07.uniformSplitLaw,
    Measure.bind_apply hA hs.aemeasurable]
  have h1 : ∀ u : I, mixKernel sys start measurable_start u (Prod.mk u ⁻¹' ((fun y : Sample => y.2.1) ⁻¹' A)) =
      (fun x : ℝ => P163.positiveCorner (x, 1 - x) A) u := by
    intro u
    have := P163.positiveCorner_prob corner_law (start u)
    change ((P163.positiveCorner (start u)).prod P166.seedLaw) (Prod.fst ⁻¹' A) = _
    rw [← Measure.map_apply measurable_fst hA]
    change (Measure.fst _) A = _
    rw [Measure.fst_prod]; rfl
  simp_rw [h1]
  have h2 : Measurable fun x : ℝ => P163.positiveCorner (x, 1 - x) A :=
    (Measure.measurable_coe hA).comp ((P163.measurable_positiveCorner corner_law).comp (by fun_prop))
  have h3 : (volume : Measure I).map ((↑) : I → ℝ) = volume.restrict (Icc 0 1) :=
    map_comap_subtype_coe measurableSet_Icc volume
  rw [← lintegral_map h2 measurable_subtype_coe, h3, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp only [one_mul]
  rw [P163.positiveCorner_eq ⟨hx.1, sub_pos.2 hx.2⟩]

lemma word_carries (hw : Measurable w)
    (H : ∀ u, (P166.pairKernel sys (start u)).map (fun q => w (u, q)) = sys.κ (S48.splitOf k u)) :
    ∀ᵐ y ∂sampleLaw, S48.asSequence (S48.stopWord (w y)) = w y := by
  have := P163.countable_step
  have hseq : Measurable S48.asSequence := .of_discrete
  have hset : MeasurableSet {q : PeelingSequence | S48.asSequence (S48.stopWord q) = q} :=
    measurableSet_eq_fun (hseq.comp measurable_stopWord) measurable_id
  refine Measure.ae_compProd_of_ae_ae (hw hset) (.of_forall fun u => ?_)
  have h1 := sequence_word (S48.splitOf k u)
  rw [← sys_kernel, ← H u] at h1
  exact ae_of_ae_map (hw.comp measurable_prodMk_left).aemeasurable h1

lemma measurableSet_words {P : ℕ → ℝ} (hP : ∀ n, 1 < P n) :
    MeasurableSet {z : (ℕ → SideLengths × List Step) × S07.CornerPath |
      MarkedPreterminal P (fun n => (z.1 n).1) (fun n => S48.asSequence (z.1 n).2) z.2} := by
  have := P163.countable_step
  have := P163.countable_lengths
  have e : {z : (ℕ → SideLengths × List Step) × S07.CornerPath |
      MarkedPreterminal P (fun n => (z.1 n).1) (fun n => S48.asSequence (z.1 n).2) z.2} =
      {z | ∀ τ, ∀ᶠ n in atTop, P163.singleRel τ (P n) (z.1 n).1 (S48.asSequence (z.1 n).2)
        (P163.singleCell τ z.2)} := by
    ext z
    simp only [mem_ofPred_eq]
    exact (P163.singleRel_iff hP).symm
  rw [e]
  simp only [eventually_atTop, ofPred_forall, ofPred_exists]
  refine .iInter fun τ => .iUnion fun M => .iInter fun n => .iInter fun _ => ?_
  have h1 : MeasurableSet {q : (SideLengths × List Step) × ℕ |
      P163.singleRel τ (P n) q.1.1 (S48.asSequence q.1.2) q.2} := .of_discrete
  have h2 : Measurable fun z : (ℕ → SideLengths × List Step) × S07.CornerPath =>
      (z.1 n, P163.singleCell τ z.2) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk ((P163.measurable_singleCell τ).comp measurable_snd)
  exact h2 h1

/-- **C2, p. 73.** -/
theorem UniformStart_of : CriticalFK.S48.UniformStart := by
  intro k hk
  have := P163.countable_step
  have := P163.countable_lengths
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hk.eventually_ge_atTop 2)
  set r : ℕ → ℕ := fun n => k (n + N) with hr
  have hr2 : ∀ n, 2 ≤ r n := fun n => hN _ (Nat.le_add_left _ _)
  have hrt : Tendsto r atTop atTop := hk.comp (tendsto_add_atTop_nat N)
  have h01 : ∀ᵐ u : I, sys.Conv (fun n => (r n : ℝ)) (fun n => S48.splitOf (r n) u) (start u) := by
    have h1 : ∀ᵐ u : I, u ≠ 0 := Measure.ae_ne volume 0
    have h2 : ∀ᵐ u : I, u ≠ 1 := Measure.ae_ne volume 1
    filter_upwards [h1, h2] with u h1 h2
    exact split_converges hrt hr2 (unitInterval.pos_iff_ne_zero.2 h1) (unitInterval.lt_one_iff_ne_one.2 h2)
  obtain ⟨m, hm, w, hw, H, hmark⟩ := mixed sys sys_approx (fun n => measurable_splitOf (r n)) measurable_start h01
  let X : Sample → (ℕ → SideLengths × List Step) × S07.CornerPath :=
    fun y => (fun n => (S48.splitOf (r (m n)) y.1, S48.stopWord (w n y)), y.2.1)
  have hX1 : ∀ n, Measurable fun y : Sample => (S48.splitOf (r (m n)) y.1, S48.stopWord (w n y)) := fun n =>
    ((measurable_splitOf _).comp measurable_fst).prodMk (measurable_stopWord.comp (hw n))
  have hX : Measurable X := (Measurable.of_eval hX1).prodMk measurable_snd.fst
  refine ⟨fun n => m n + N, fun a b h => Nat.add_lt_add_right (hm h) N, sampleLaw.map X, inferInstance,
    fun n => ?_, ?_, ?_⟩
  · have hn : Measurable fun z : (ℕ → SideLengths × List Step) × S07.CornerPath => z.1 n :=
      (measurable_pi_apply n).comp measurable_fst
    rw [Measure.map_map hn hX]
    exact word_law (hw n) (H n)
  · rw [Measure.map_map measurable_snd hX]
    exact path_law
  · have hP : ∀ n, (1 : ℝ) < r (m n) := fun n => Nat.one_lt_cast.2 (hr2 (m n))
    refine (ae_map_iff hX.aemeasurable (measurableSet_words hP)).2 ?_
    filter_upwards [hmark, ae_all_iff.2 fun n => word_carries (hw n) (H n)] with y hy hc
    have h2 := sys_marked hP hy
    have h3 : (fun n => S48.asSequence ((X y).1 n).2) = fun n => w n y := funext hc
    change MarkedPreterminal (fun n => (r (m n) : ℝ)) (fun n => ((X y).1 n).1)
      (fun n => S48.asSequence ((X y).1 n).2) (X y).2
    rw [h3]
    exact h2

end CriticalFK.P483
#print axioms CriticalFK.P483.UniformStart_of
