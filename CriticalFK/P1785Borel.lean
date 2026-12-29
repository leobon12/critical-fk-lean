import CriticalFK.P1785Entry
import CriticalFK.P1785Fresh
import CriticalFK.P1785Convert
import CriticalFK.P887Plan
import CriticalFK.P615MapGood

/-! P1785: the conditions on one entry as a Borel set of block records, which has full measure and implies `Rec`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1785
open S08 S48 I01 P1291 P559
open P1294 (NearWindow windowTree)
open P887 (BlockRecord)

theorem right_cont (w : S12.SidePath) (s : ℝ≥0) : ContinuousWithinAt w (Ici s) s :=
  continuousWithinAt_Ioi_iff_Ici.1 (w.cadlag.1 s)

/-- A closed condition along a right continuous function, up to time q, is countable. -/
theorem upto_iff {Y : Type*} [TopologicalSpace Y] {f : ℝ≥0 → Y} (hf : ∀ s, ContinuousWithinAt f (Ici s) s) {C : Set Y}
    (hC : IsClosed C) (q : ℝ≥0) :
    (∀ s ≤ q, f s ∈ C) ↔ f q ∈ C ∧ ∀ r : ℚ, Real.toNNReal r ≤ q → f (Real.toNNReal r) ∈ C := by
  refine ⟨fun h => ⟨h q le_rfl, fun r hr => h _ hr⟩, fun ⟨h1, h2⟩ s hs => ?_⟩
  by_contra h
  rcases hs.eq_or_lt with rfl | hs
  · exact h h1
  have h3 : ∀ᶠ x in 𝓝[≥] s, f x ∉ C := (hf s).eventually (hC.isOpen_compl.mem_nhds h)
  obtain ⟨u, hu, hu'⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hs).1 h3
  obtain ⟨r, a1, a2⟩ := exists_rat_btwn (show (s : ℝ) < min u q from by exact_mod_cast lt_min hu hs)
  have hr : (0 : ℝ) ≤ r := s.2.trans a1.le
  have b1 : s < Real.toNNReal r := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr]; exact a1
  have b2 : Real.toNNReal (r : ℝ) < min u q := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr]; exact_mod_cast a2
  exact hu' ⟨b1.le, b2.trans_le (min_le_left _ _)⟩ (h2 r (b2.trans_le (min_le_right _ _)).le)

theorem measurable_upto {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → ℝ≥0 → Y} (hf : ∀ x s, ContinuousWithinAt (f x) (Ici s) s) (hm : ∀ s, Measurable fun x => f x s) {C : Set Y}
    (hC : IsClosed C) (q : ℝ≥0) : MeasurableSet {x | ∀ s ≤ q, f x s ∈ C} := by
  simp only [upto_iff (hf _) hC]
  refine (hm q hC.measurableSet).inter ?_
  change MeasurableSet {x | ∀ r : ℚ, Real.toNNReal r ≤ q → f x (Real.toNNReal r) ∈ C}
  simp only [ofPred_forall]
  exact .iInter fun r => .iInter fun _ => hm _ hC.measurableSet

/-- Two paths make the same steps up to time q. -/
def Agree (q : ℝ≥0) (Q T : S12.PrimaryInput) : Prop :=
  ∀ s ≤ q, rootPath Q s - rootPath Q 0 = rootPath T s - rootPath T 0

theorem measurable_rootPath_eval (s : ℝ≥0) : Measurable fun T : S12.PrimaryInput => rootPath T s :=
  (GMCTilings.CadlagPath.measurable_eval s).comp continuous_rootPath.measurable

theorem measurable_agree (q : ℝ≥0) : MeasurableSet {x : S12.PrimaryInput × S12.PrimaryInput | Agree q x.1 x.2} := by
  have h := measurable_upto (X := S12.PrimaryInput × S12.PrimaryInput)
    (f := fun x s => (rootPath x.1 s - rootPath x.1 0) - (rootPath x.2 s - rootPath x.2 0))
    (fun x s => ((right_cont _ s).sub continuousWithinAt_const).sub ((right_cont _ s).sub continuousWithinAt_const))
    (fun s => ((((measurable_rootPath_eval s).comp measurable_fst).sub ((measurable_rootPath_eval 0).comp measurable_fst)).sub
      (((measurable_rootPath_eval s).comp measurable_snd).sub ((measurable_rootPath_eval 0).comp measurable_snd))))
    (isClosed_singleton (x := 0)) q
  have e : {x : S12.PrimaryInput × S12.PrimaryInput | Agree q x.1 x.2} = {x | ∀ s ≤ q,
      (rootPath x.1 s - rootPath x.1 0) - (rootPath x.2 s - rootPath x.2 0) ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2)))} := by
    ext x; simp only [mem_ofPred_eq, Agree, mem_singleton_iff, sub_eq_zero]
  rw [e]; exact h

theorem measurable_held (q : ℝ≥0) (δ : ℝ) : MeasurableSet {T : S12.PrimaryInput | Held (rootPath T) q δ} := by
  refine measurable_upto (f := fun T s => rootPath T s) (C := {v | ∀ a : Fin 2, δ ≤ v a}) (fun T s => right_cont _ s)
    (fun s => measurable_rootPath_eval s) (closed_all fun a => isClosed_le continuous_const (by fun_prop)) q

/-- Positivity, at rational times. -/
def Up (T : S12.PrimaryInput) : Prop :=
  ∀ q : ℚ, ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < rootDuration T → ∃ n : ℕ, Held (rootPath T) (Real.toNNReal q) (1 / ((n : ℝ) + 1))

/-- The sharing of steps with the queries of small windows, at rational times. -/
def Sh (u : BlockPayload) (i : ℕ) (T : S12.PrimaryInput) : Prop :=
  ∀ q : ℚ, ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < rootDuration T → per u i ≠ 0 → 0 < rootPath T 0 0 / per u i →
    rootPath T 0 0 / per u i < 1 → rootPath T 0 1 = per u i * (1 - rootPath T 0 0 / per u i) →
    ∃ n : ℕ, ∀ l r : ℚ, rootPath T 0 0 / per u i - 1 / ((n : ℝ) + 1) < l → (l : ℝ) < rootPath T 0 0 / per u i →
      rootPath T 0 0 / per u i < r → (r : ℝ) < rootPath T 0 0 / per u i + 1 / ((n : ℝ) + 1) →
        Agree (Real.toNNReal q) (windowTree u i l r) T

theorem measurable_up : MeasurableSet {T | Up T} := by
  unfold Up
  simp only [ofPred_forall]
  refine .iInter fun q => ?_
  refine MeasurableSet.imp (measurableSet_lt measurable_const continuous_rootDuration.measurable) ?_
  simp only [ofPred_exists]
  exact .iUnion fun n => measurable_held _ _

theorem measurable_per (i : ℕ) : Measurable fun u : BlockPayload => per u i := by unfold per; fun_prop

theorem measurable_sh (i : ℕ) : MeasurableSet {x : BlockPayload × S12.PrimaryInput | Sh x.1 i x.2} := by
  have hP : Measurable fun x : BlockPayload × S12.PrimaryInput => per x.1 i := (measurable_per i).comp measurable_fst
  have h (a : Fin 2) : Measurable fun x : BlockPayload × S12.PrimaryInput => rootPath x.2 0 a :=
    (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable.comp
      ((measurable_rootPath_eval 0).comp measurable_snd)
  have hr := (h 0).div hP
  have hD : Measurable fun x : BlockPayload × S12.PrimaryInput => rootDuration x.2 :=
    continuous_rootDuration.measurable.comp measurable_snd
  unfold Sh
  simp only [ofPred_forall]
  refine .iInter fun q => ?_
  refine MeasurableSet.imp (measurableSet_lt measurable_const hD) ?_
  refine MeasurableSet.imp (measurableSet_eq_fun hP measurable_const).compl ?_
  refine MeasurableSet.imp (measurableSet_lt measurable_const hr) ?_
  refine MeasurableSet.imp (measurableSet_lt hr measurable_const) ?_
  refine MeasurableSet.imp (measurableSet_eq_fun (h 1) (hP.mul (measurable_const.sub hr))) ?_
  simp only [ofPred_exists]
  refine .iUnion fun n => ?_
  simp only [ofPred_forall]
  refine .iInter fun l => .iInter fun r => ?_
  refine MeasurableSet.imp (measurableSet_lt (hr.sub_const _) measurable_const) ?_
  refine MeasurableSet.imp (measurableSet_lt measurable_const hr) ?_
  refine MeasurableSet.imp (measurableSet_lt hr measurable_const) ?_
  refine MeasurableSet.imp (measurableSet_lt measurable_const (hr.add_const _)) ?_
  refine (measurable_agree _).preimage (f := fun x : BlockPayload × S12.PrimaryInput => (windowTree x.1 i l r, x.2)) ?_
  unfold windowTree payloadTree; fun_prop

theorem measurable_new (i : ℕ) : MeasurableSet {x : BlockPayload × EntryMode × S12.PrimaryInput | New i x.1 x.2.1 x.2.2} := by
  have hc : Measurable core := by
    unfold core; exact measurable_id.sumMap (by fun_prop)
  refine MeasurableSet.inter ?_ ?_
  · refine measurableSet_eq_fun (hc.comp (by fun_prop)) (hc.comp ?_)
    unfold payloadTree; fun_prop
  · exact isClosed_signed.measurableSet.preimage
      (f := fun x : BlockPayload × EntryMode × S12.PrimaryInput => (x.2.2 [], x.2.1)) (by fun_prop)

/-- The Borel conditions on entry i of a record. -/
def Raw (t : Bool) (i : ℕ) : Set BlockRecord :=
  {w | (w.1.2 i).1 = true → New i w.1.1 (w.1.2 i) (w.2 i)} ∩ {w | (w.1.2 i).1 = false →
    (∀ k : ℕ, ∃ N, Approx t (1 / ((k : ℝ) + 1)) N (w.1.2 i, per w.1.1 i, w.2 i)) ∧ Up (w.2 i) ∧ Sh w.1.1 i (w.2 i)}

theorem measurable_raw (t : Bool) (i : ℕ) : MeasurableSet (Raw t i) := by
  have he : Measurable fun w : BlockRecord => w.1.2 i := by fun_prop
  have hu : Measurable fun w : BlockRecord => w.1.1 := by fun_prop
  have hT : Measurable fun w : BlockRecord => w.2 i := by fun_prop
  have hflag : Measurable fun w : BlockRecord => (w.1.2 i).1 := he.fst
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.imp (hflag (measurableSet_singleton true)) ?_
    refine (measurable_new i).preimage (f := fun w : BlockRecord => (w.1.1, w.1.2 i, w.2 i)) (hu.prodMk (he.prodMk hT))
  · refine MeasurableSet.imp (hflag (measurableSet_singleton false)) (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
    · change MeasurableSet {w : BlockRecord | ∀ k : ℕ, ∃ N, Approx t (1 / ((k : ℝ) + 1)) N (w.1.2 i, per w.1.1 i, w.2 i)}
      simp only [ofPred_forall, ofPred_exists]
      exact .iInter fun k => .iUnion fun N => (isClosed_approx t _ N).measurableSet.preimage
        (he.prodMk (((measurable_per i).comp hu).prodMk hT))
    · exact measurable_up.preimage hT
    · exact (measurable_sh i).preimage (hu.prodMk hT)

/-- The Borel conditions give the description of the root. -/
theorem rec_of_raw {t : Bool} {i : ℕ} {w : BlockRecord} (h : w ∈ Raw t i) : Rec t i w.1.1 (w.1.2 i) (w.2 i) := by
  refine ⟨h.1, fun hf => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h.2 hf
  have later : ∀ q : ℝ≥0, (q : ℝ≥0∞) < rootDuration (w.2 i) → ∃ s : ℚ, q ≤ Real.toNNReal s ∧
      ((Real.toNNReal s : ℝ≥0) : ℝ≥0∞) < rootDuration (w.2 i) := by
    intro q hq
    obtain ⟨s0, h0, hs0⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq
    obtain ⟨s, h1, h2⟩ := exists_rat_btwn (show (q : ℝ) < s0 from ENNReal.coe_lt_coe.1 h0)
    have hs : (0 : ℝ) ≤ s := q.2.trans h1.le
    refine ⟨s, ?_, (ENNReal.coe_lt_coe.2 ?_).trans hs0⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs]; exact h1.le
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs]; exact h2
  refine old_of_approx (fun ε hε => ?_) (fun q hq => ?_) fun r h1 h2 h0 hst q hq => ?_
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := a1 k
    exact ⟨N, hN.weaken hk.le⟩
  · obtain ⟨s, hs, hs'⟩ := later q hq
    obtain ⟨n, hn⟩ := a2 s hs'
    exact ⟨_, by positivity, fun x hx => hn x (hx.trans hs)⟩
  · obtain ⟨s, hs, hs'⟩ := later q hq
    have e0 : rootPath (w.2 i) 0 0 = per w.1.1 i * r := by rw [hst]; rfl
    have e1 : rootPath (w.2 i) 0 1 = per w.1.1 i * (1 - r) := by rw [hst]; rfl
    have er : rootPath (w.2 i) 0 0 / per w.1.1 i = r := by rw [e0]; field_simp
    have h := a3 s hs' h0
    rw [er] at h
    obtain ⟨n, hn⟩ := h h1 h2 e1
    exact ⟨_, by positivity, fun l r' b1 b2 b3 b4 x hx => hn l r' b1 b2 b3 b4 x (hx.trans hs)⟩

section ae
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {b : Fin c.blocks}

/-- The record of a block without normal form and in its own units. -/
def rawAt (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) : BlockRecord :=
  (((L.actual c b z).2, (L.cut c z).2.1 (some b)), (L.cut c z).2.2 (some b))

/-- **Almost every limit record satisfies the Borel conditions.** -/
theorem raw_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {F : LocalReaders} {L : BlockLimits Ω}
    (hp : IsBlockExtraction p F L) (hm : ∀ j, Measurable (finiteJointAt p F c j)) (i : ℕ) :
    ∀ᵐ z ∂allChartMeasure p c, rawAt L c b z ∈ Raw (term c b i) i := by
  have hpos := positivity_of c b i hp hm (firmEntries_of h1 h3 hp.1 F c b i)
  have hall : ∀ k : ℕ, ∀ᵐ z ∂allChartMeasure p c, ∃ N, limitJointAt p L c z ∈ OldC c b i (1 / ((k : ℝ) + 1)) N := fun k =>
    closed_limit hp hm (fun N => isClosed_oldC i _ N)
      (fun N N' h y hy => hy.imp_right fun hy => Approx.mono h hy)
      fun bound => (fine_ae h1 h3 hp.1 c bound).mono fun z hz => finite_old hz F i (by positivity)
  filter_upwards [ae_all_iff.2 hall, hpos, share_ae hp hm (finiteAgreement_of c b i p F hp.1) hpos, new_ae h1 h3 hp hm i]
    with z a1 a2 a3 a4
  refine ⟨a4, fun hmode => ⟨fun k => ?_, fun q hq => ?_, fun q hq h0 r0 r1 e1 => ?_⟩⟩
  · obtain ⟨N, hN⟩ := a1 k
    refine ⟨N, hN.resolve_left fun h => ?_⟩
    have h : ((L.cut c z).2.1 (some b) i).1 = true := h
    have hmode : ((L.cut c z).2.1 (some b) i).1 = false := hmode
    rw [hmode] at h; cases h
  · obtain ⟨δ, hδ, h⟩ := a2 hmode _ hq
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact ⟨n, fun x hx a => hn.le.trans (h x hx a)⟩
  · obtain ⟨δ, hδ, h⟩ := a3 hmode (per (L.actual c b z).2 i) _ r0 r1 (by
      ext a
      fin_cases a
      · exact (mul_div_cancel₀ _ h0).symm
      · exact e1) _ hq
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact ⟨n, fun l r b1 b2 b3 b4 => h l r (by linarith) b2 b3 (by linarith)⟩
end ae

end CriticalFK.P1785
