import CriticalFK.P1941Code
import CriticalFK.P650Final

/-! P1941, part 3: the code of a sample, a point of a standard Borel space, and a step for every code (`exists_steps`): all data of the step are Borel
functions of the code, and the step of the code of w is the step of w, for almost every w. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1941
open S44 (levelLaw)
open S48 (StepData LoopDisk unitLaw)
open P650
open P1720 (std_E1)
open IGBlueprint.Lib.N79_1Rul.Law (null_factor)

/-! ### Paths are read at countably many times -/

theorem cadlag_gen : MeasurableSpace.CountablyGenerated F04.CadlagPath := by
  let D : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  let r : F04.CadlagPath → ℕ → ℝ × ℝ := fun z n => z.val (D n)
  have h : (inferInstance : MeasurableSpace F04.CadlagPath) = MeasurableSpace.comap r inferInstance := by
    refine le_antisymm ?_ (Measurable.comap_le (measurable_pi_iff.2 fun n => (measurable_pi_apply (D n)).comp measurable_subtype_coe))
    have hr : @Measurable _ _ (MeasurableSpace.comap r inferInstance) _ fun z : F04.CadlagPath => z.val := by
      refine @measurable_pi_lambda _ _ _ (MeasurableSpace.comap r inferInstance) _ _ fun t => ?_
      have hx : ∀ k : ℕ, ∃ n, D n ∈ Ioo t (t + 1 / ((k : ℝ≥0) + 1)) := fun k =>
        (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (lt_add_of_pos_right t (by positivity)))
      choose n hn using hx
      have hl : Tendsto (fun k => D (n k)) atTop (𝓝[>] t) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => (hn k).1⟩
        have h0 : Tendsto (fun k : ℕ => t + 1 / ((k : ℝ≥0) + 1)) atTop (𝓝 t) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add t
          simpa using this
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun k => (hn k).1.le) fun k => (hn k).2.le
      refine @measurable_of_tendsto_metrizable _ _ (MeasurableSpace.comap r inferInstance) _ _ _ _ (fun k z => z.val (D (n k))) _ (fun k => ?_)
        (tendsto_pi_nhds.2 fun z => ?_)
      · exact (measurable_pi_apply (n k)).comp (comap_measurable r)
      · exact ((z.2.isRightContinuous t).tendsto).comp hl
    exact Measurable.comap_le hr
  have h2 := MeasurableSpace.CountablyGenerated.comap (m := (inferInstance : MeasurableSpace (ℕ → ℝ × ℝ))) r
  rw [← h] at h2
  exact h2

theorem path_gen : MeasurableSpace.CountablyGenerated S07.CornerPath := by
  have := cadlag_gen
  exact inferInstanceAs (MeasurableSpace.CountablyGenerated (ℝ≥0∞ × F04.CadlagPath))

/-! ### The code -/

/-- A Borel version of the fields of the pieces. -/
def kidM : Smp → Flds := if h : AEMeasurable kidFld law then h.mk _ else fun _ _ => 0
theorem kidM_meas : Measurable kidM := by
  unfold kidM; split_ifs with h
  · exact h.measurable_mk
  · exact measurable_const
theorem kidM_eq (F : Facts) : ∀ᵐ w ∂law, kidFld w = kidM w := by
  have h := kid_meas F
  have e : kidM = h.mk _ := dite_eq_left h
  rw [e]; exact h.ae_eq_mk

abbrev Code := Kn × (ℕ → ST3.LoopCollection)
def code (w : Smp) : Code := (kn w, fun i => nst (kidM w i))
theorem code_meas : Measurable code :=
  kn_meas.prodMk (measurable_pi_iff.2 fun i => nst_spec.1.comp ((measurable_pi_apply i).comp kidM_meas))

theorem std_flds : StandardBorelSpace Flds := by
  have := standard_fld
  exact StandardBorelSpace.pi_countable
theorem std_kn : StandardBorelSpace Kn := by
  have := standard_D
  have := std_E1
  have := std_flds
  have a1 : StandardBorelSpace (S05.D × ℝ) := StandardBorelSpace.prod
  have a2 : StandardBorelSpace ((S05.D × ℝ) × P1720.E1) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod
theorem std_code : StandardBorelSpace Code := by
  have := std_kn
  have : PolishSpace ST3.LoopCollection := ST3.collection_polish
  have a1 : StandardBorelSpace (ℕ → ST3.LoopCollection) := StandardBorelSpace.pi_countable
  exact StandardBorelSpace.prod

/-- The law of the code. -/
def codeLaw : Measure Code := law.map code
instance : IsProbabilityMeasure codeLaw := (Measure.isProbabilityMeasure_map_iff code_meas.aemeasurable).2 inferInstance

/-- Steps for all codes, with Borel data. -/
structure Steps (S : Code → StepData) : Prop where
  disk : Measurable fun e => (S e).disk
  path : Measurable fun e => (S e).path
  kids : ∀ n, Measurable fun e => (S e).kids n
  shut : ∀ (n : ℕ) (z : S07.ClosedDisk), Measurable fun e => (S e).shut n z
  same : ∀ᵐ w ∂law, S (code w) = step w

theorem exists_steps (F : Facts) : ∃ S : Code → StepData, Steps S := by
  have := standard_smp
  have := std_code
  have := path_gen
  have := P485.standard_loopDisk
  obtain ⟨-, hd, hf, hs⟩ : Meas := ⟨F.roots.1, dsk_meas F.roots, F.charts.1, F.charts.2⟩
  let G0 : Set Smp := {w | Good w ∧ kidFld w = kidM w}
  have hG0 : ∀ᵐ w ∂law, w ∈ G0 := by filter_upwards [F.good, kidM_eq F] with w a b using ⟨a, b⟩
  obtain ⟨w0, -⟩ := hG0.exists
  let _ : Nonempty Smp := ⟨w0⟩
  let S0 : Code → StepData := fun e => step (Function.invFunOn code G0 e)
  have e0 : ∀ w ∈ G0, S0 (code w) = step w := fun w hw => by
    have h : ∃ a ∈ G0, code a = code w := ⟨w, hw, rfl⟩
    have h1 := Function.invFunOn_mem h
    have h2 := Function.invFunOn_eq h
    have hl : ∀ v ∈ G0, kidLoops v = (code v).2 := fun v hv => by unfold kidLoops; rw [hv.2]; rfl
    refine step_same h1.1 hw.1 (congrArg Prod.fst h2) ?_
    rw [hl _ h1, hl _ hw, h2]
  -- a function of the step which is measurable on the samples
  have key : ∀ {A : Type} [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A] (H : StepData → A), AEMeasurable (fun w => H (step w)) law →
      AEMeasurable (fun e => H (S0 e)) codeLaw := fun {A} _ _ H hH => by
    refine NullMeasurable.aemeasurable fun B mB => ?_
    refine null_factor (T := {e | H (S0 e) ∈ B}) code_meas.aemeasurable ((hH.nullMeasurableSet_preimage mB).congr ?_)
    filter_upwards [hG0] with w hw
    show (H (step w) ∈ B) = (H (S0 (code w)) ∈ B)
    rw [e0 w hw]
  have kd : AEMeasurable (fun e => (S0 e).disk) codeLaw :=
    key StepData.disk (measurable_fst.fst.prodMk (nst_spec.1.comp measurable_fst.snd.snd)).aemeasurable
  have kp : AEMeasurable (fun e => (S0 e).path) codeLaw := key StepData.path F.roots.1
  have kk : ∀ n, AEMeasurable (fun e => (S0 e).kids n) codeLaw := fun n =>
    key (fun s => s.kids n) ((hd n).prodMk (nst_spec.1.comp_aemeasurable (hf n)))
  have ks : ∀ (n : ℕ) (z : S07.ClosedDisk), AEMeasurable (fun e => (S0 e).shut n z) codeLaw := fun n z => key (fun s => s.shut n z) (hs n z)
  have h : ∀ᵐ e ∂codeLaw, (S0 e).disk = kd.mk _ e ∧ (S0 e).path = kp.mk _ e ∧ (∀ n, (S0 e).kids n = (kk n).mk _ e) ∧
      ∀ n k, (S0 e).shut n (dpt k) = (ks n (dpt k)).mk _ e := by
    filter_upwards [kd.ae_eq_mk, kp.ae_eq_mk, ae_all_iff.2 fun n => (kk n).ae_eq_mk,
      ae_all_iff.2 fun n => ae_all_iff.2 fun k => (ks n (dpt k)).ae_eq_mk] with ω a b c d using ⟨a, b, c, d⟩
  obtain ⟨G, h0, mG, hG⟩ := h.exists_measurable_mem
  let S : Code → StepData := fun e => if e ∈ G then S0 e else step w0
  have get : ∀ {A : Type} [MeasurableSpace A] (H : StepData → A) (f : Code → A), Measurable f → (∀ e ∈ G, H (S0 e) = f e) → Measurable fun e => H (S e) := by
    intro A _ H f mf hf
    have : (fun e => H (S e)) = fun e => if e ∈ G then f e else H (step w0) := by
      funext e
      by_cases he : e ∈ G
      · simp only [S, ite_eq_left he]; exact hf e he
      · simp only [S, ite_eq_right he]
    rw [this]; exact Measurable.ite mG mf measurable_const
  refine ⟨S, get StepData.disk _ kd.measurable_mk fun e he => (hG e he).1, get StepData.path _ kp.measurable_mk fun e he => (hG e he).2.1,
    fun n => get (fun s => s.kids n) _ (kk n).measurable_mk fun e he => (hG e he).2.2.1 n, fun n z => ?_, ?_⟩
  · have m : ∀ k, Measurable fun e => (S e).shut n (dpt k) := fun k =>
      get (fun s => s.shut n (dpt k)) _ (ks n (dpt k)).measurable_mk fun e he => (hG e he).2.2.2 n k
    have : Nonempty S07.ClosedDisk := ⟨⟨0, by simp⟩⟩
    obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 ((TopologicalSpace.denseRange_denseSeq S07.ClosedDisk) z)
    choose k hk' using hx
    refine measurable_of_tendsto_metrizable (fun i => m (k i)) (tendsto_pi_nhds.2 fun e => ?_)
    have : (fun i => (S e).shut n (dpt (k i))) = fun i => (S e).shut n (x i) := funext fun i => congrArg _ (hk' i)
    rw [this]
    exact ((S e).shut n).continuous.continuousAt.tendsto.comp hl
  · filter_upwards [hG0, ae_of_ae_map code_meas.aemeasurable h0] with w hw hg
    exact (ite_eq_left hg).trans (e0 w hw)

end CriticalFK.P1941
#print axioms CriticalFK.P1941.exists_steps
