import CriticalFK.P1680Sum
import CriticalFK.P1645Equal
import CriticalFK.P532Discrete

/-! P1680: **one step of the elimination**, at almost every sample: if the limit of a reading is 0, then in its deepest level the source has the
coefficient 0, and the infima cancel except `d` times the length of the rim. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1680
open I01 S08 P965 P1153 P1645

/-- The part of a reading at one caller: side minima with coefficients, and the coefficient of the source. -/
abbrev Lv := List (ℤ × F14.Side × MosaicTime × MosaicTime) × ℤ

def lowSum (h : ℕ) (m : MosaicMarks) (w : S12.SidePath) (c : List (ℤ × F14.Side × MosaicTime × MosaicTime)) : ℝ :=
  (c.map fun q => (q.1 : ℝ) * limLow h m w q.2.1 q.2.2.1 q.2.2.2).sum

/-- Limit of the part of one caller with the path `w` and the source number `x`. -/
def lvVal (h : ℕ) (m : MosaicMarks) (w : S12.SidePath) (x : ℝ) (c : Lv) : ℝ := lowSum h m w c.1 + c.2 * x * tot w 0

/-- Limit of a reading: a list of parts at depths. -/
def val (h : ℕ) (m : MosaicMarks) (W : ℕ → S12.SidePath) (X : ℕ → ℝ) (C : List (ℕ × Lv)) : ℝ :=
  (C.map fun q => lvVal h m (W q.1) (X q.1) q.2).sum

def GoodCuts (h : ℕ) (m : MosaicMarks) (w : S12.SidePath) (c : List (ℤ × F14.Side × MosaicTime × MosaicTime)) : Prop :=
  ∀ k : Fin c.length, GoodSpec w (specOf (mosaicRequests h) m (c.get k).2.2.1) ∧ GoodSpec w (specOf (mosaicRequests h) m (c.get k).2.2.2)

/-- The step of the elimination, for the path `w`, the source number `x`, the length `l` and the rest `R`. -/
def Elim (h : ℕ) (m : MosaicMarks) (w : S12.SidePath) (x l R : ℝ) (c : Lv) : Prop :=
  0 < l → GoodCuts h m w c.1 → lowSum h m w c.1 + c.2 * x * l + R = 0 → c.2 = 0 ∧ ∃ d : ℤ, -R = d * l ∧
    Cancels (fun k => (c.1.get k).2.1) (fun k => (c.1.get k).1) (fun k => limLow h m w (c.1.get k).2.1 (c.1.get k).2.2.1 (c.1.get k).2.2.2)
      (fun s => sideVal w s 0) d

theorem lowSum_eq (h m w) (c : List (ℤ × F14.Side × MosaicTime × MosaicTime)) :
    lowSum h m w c = ∑ k : Fin c.length, ((c.get k).1 : ℝ) * limLow h m w (c.get k).2.1 (c.get k).2.2.1 (c.get k).2.2.2 := by
  unfold lowSum
  rw [← Fin.sum_univ_fun_getElem]; rfl

/-! Measurability. -/

theorem spec_measurable (q : MosaicRequests) (t : MosaicTime) : Measurable fun m : MosaicMarks => specOf q m t := by
  have mj : ∀ i b, Measurable fun m : MosaicMarks => jumpSpec q m i b := fun i b =>
    (measurable_from_top (f := fun l : List ℕ => jumpSpec q ((fun _ => 0 : Seeds), l) i b)).comp measurable_snd
  cases t with
  | mark lo hi k => exact measurable_inl.comp (P532.mosaicTime_measurable (.mark lo hi k)).real_toNNReal
  | start => exact measurable_const
  | stop => exact measurable_const
  | beforeJump i => exact mj i false
  | afterJump i => exact mj i true

section meas
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {m : X → MosaicMarks} {w : X → S12.SidePath}

theorem low_meas (hM : LowMeasurable) (hm : AEMeasurable m μ) (hw : AEMeasurable w μ) (h s t u) :
    AEMeasurable (fun z => limLow h (m z) (w z) s t u) μ := by
  have h1 := (hM X μ (hw.mk w) (fun z => specOf (mosaicRequests h) (hm.mk m z) t) (fun z => specOf (mosaicRequests h) (hm.mk m z) u)
    hw.measurable_mk ((spec_measurable _ _).comp hm.measurable_mk) ((spec_measurable _ _).comp hm.measurable_mk)).1 s
  refine h1.aemeasurable.congr ?_
  filter_upwards [hm.ae_eq_mk, hw.ae_eq_mk] with z q1 q2
  unfold limLow; rw [q1, q2]

theorem good_meas (hM : LowMeasurable) (hm : AEMeasurable m μ) (hw : AEMeasurable w μ) (h t) :
    NullMeasurableSet {z | GoodSpec (w z) (specOf (mosaicRequests h) (m z) t)} μ := by
  have h1 := (hM X μ (hw.mk w) (fun z => specOf (mosaicRequests h) (hm.mk m z) t) (fun z => specOf (mosaicRequests h) (hm.mk m z) t)
    hw.measurable_mk ((spec_measurable _ _).comp hm.measurable_mk) ((spec_measurable _ _).comp hm.measurable_mk)).2.1
  refine h1.congr ?_
  filter_upwards [hm.ae_eq_mk, hw.ae_eq_mk] with z q1 q2
  refine propext ?_
  rw [q1, q2]

omit [SFinite μ] in
theorem at_meas (hw : AEMeasurable w μ) (t : ℝ≥0) (i : Fin 2) : AEMeasurable (fun z => w z t i) μ :=
  (P661.eval_measurable t i).comp_aemeasurable hw

theorem lowSum_meas (hM : LowMeasurable) (hm : AEMeasurable m μ) (hw : AEMeasurable w μ) (h c) : AEMeasurable (fun z => lowSum h (m z) (w z) c) μ := by
  simp only [lowSum_eq]
  exact Finset.aemeasurable_fun_sum _ fun k _ => (low_meas hM hm hw h _ _ _).const_mul _

theorem val_meas (hM : LowMeasurable) (hm : AEMeasurable m μ) {W : X → ℕ → S12.SidePath} {Y : X → ℕ → ℝ} (h) (C : List (ℕ × Lv))
    (hW : ∀ q ∈ C, AEMeasurable (fun z => W z q.1) μ ∧ AEMeasurable (fun z => Y z q.1) μ) :
    AEMeasurable (fun z => val h (m z) (W z) (Y z) C) μ := by
  induction C with
  | nil => exact aemeasurable_const
  | cons q C ih =>
    obtain ⟨h1, h2⟩ := hW q List.mem_cons_self
    have h3 := ih fun q hq => hW q (List.mem_cons_of_mem _ hq)
    have h4 : AEMeasurable (fun z => lvVal h (m z) (W z q.1) (Y z q.1) q.2) μ :=
      (lowSum_meas hM hm h1 h _).add ((h2.const_mul _).mul ((at_meas h1 0 0).add (at_meas h1 0 1)))
    refine (h4.add h3).congr (.of_forall fun z => ?_)
    simp only [val, List.map_cons, List.sum_cons, Pi.add_apply]

theorem elim_meas (hM : LowMeasurable) (hm : AEMeasurable m μ) (hw : AEMeasurable w μ) {x l R : X → ℝ} (hx : AEMeasurable x μ)
    (hl : AEMeasurable l μ) (hR : AEMeasurable R μ) (h c) : NullMeasurableSet {z | Elim h (m z) (w z) (x z) (l z) (R z) c} μ := by
  have m1 : NullMeasurableSet {z | 0 < l z} μ := nullMeasurableSet_lt aemeasurable_const hl
  have m2 : NullMeasurableSet {z | GoodCuts h (m z) (w z) c.1} μ := by
    refine (NullMeasurableSet.iInter fun k : Fin c.1.length => (good_meas hM hm hw h (c.1.get k).2.2.1).inter (good_meas hM hm hw h (c.1.get k).2.2.2)).congr
      (.of_forall fun z => propext ?_)
    exact mem_iInter
  have m3 : NullMeasurableSet {z | lowSum h (m z) (w z) c.1 + c.2 * x z * l z + R z = 0} μ :=
    nullMeasurableSet_eq_fun (((lowSum_meas hM hm hw h _).add ((hx.const_mul _).mul hl)).add hR) aemeasurable_const
  have m4 : ∀ d : ℤ, NullMeasurableSet {z | -R z = d * l z ∧ Cancels (fun k => (c.1.get k).2.1) (fun k => (c.1.get k).1)
      (fun k => limLow h (m z) (w z) (c.1.get k).2.1 (c.1.get k).2.2.1 (c.1.get k).2.2.2) (fun s => sideVal (w z) s 0) d} μ := fun d => by
    refine (nullMeasurableSet_eq_fun hR.neg (hl.const_mul _)).inter ?_
    have h1 : AEMeasurable (fun z => ((fun k : Fin c.1.length => limLow h (m z) (w z) (c.1.get k).2.1 (c.1.get k).2.2.1 (c.1.get k).2.2.2),
        (fun s => sideVal (w z) s 0 : F14.Side → ℝ))) μ :=
      have : Countable F14.Side := Function.Injective.countable (f := fun s : F14.Side => decide (s = .left)) fun a b => by cases a <;> cases b <;> simp
      (AEMeasurable.of_eval fun k => low_meas hM hm hw h _ _ _).prodMk (AEMeasurable.of_eval fun s => at_meas hw 0 (ix s))
    exact h1.nullMeasurableSet_preimage (cancels_measurable _ _ d)
  refine (m1.compl.union (m2.compl.union (m3.compl.union ((MeasurableSet.const (c.2 = 0)).nullMeasurableSet.inter (NullMeasurableSet.iUnion m4))))).congr
    (.of_forall fun z => propext ?_)
  change z ∈ _ ↔ Elim h (m z) (w z) (x z) (l z) (R z) c
  simp only [mem_union, mem_compl_iff, mem_ofPred_eq, mem_inter_iff, mem_iUnion, Elim]
  tauto

end meas

/-! What is above an address. -/

abbrev Up (n : ℕ) := (Fin n → S12.SidePath) × (Fin n → ℝ) × ℝ

def exW {n : ℕ} (U : Up n) (i : ℕ) : S12.SidePath := if h : i < n then U.1 ⟨i, h⟩ else GMCTilings.stepPath 1 fun _ => 0
def exX {n : ℕ} (U : Up n) (i : ℕ) : ℝ := if h : i < n then U.2.1 ⟨i, h⟩ else 0

theorem exW_meas {n : ℕ} (i : ℕ) : Measurable fun U : Up n => exW U i := by
  unfold exW; split_ifs with h
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact measurable_const

theorem exX_meas {n : ℕ} (i : ℕ) : Measurable fun U : Up n => exX U i := by
  unfold exX; split_ifs with h
  · exact (measurable_pi_apply _).comp measurable_snd.fst
  · exact measurable_const

theorem split_finite : IsFiniteMeasure (S07.uniformSplitLaw 1) := by
  have hk : Measurable fun u : ℝ => S07.cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  refine ⟨?_⟩
  rw [S07.uniformSplitLaw, Measure.bind_apply .univ hk.aemeasurable]
  calc _ ≤ ∫⁻ _ in Ioo (0:ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun u => P165.cornerLaw_mass P149.L5_1_of _
    _ < ⊤ := by simp

/-- The step of the elimination for fixed marks and a law of path, source and past as in `ChainLaw`. -/
theorem elim_fixed (hP : PathGeneric) (hM : LowMeasurable) {n : ℕ} {ν : Measure (Up n)} [IsFiniteMeasure ν] {ρ : Measure (Up n × ℝ)} [IsFiniteMeasure ρ]
    {κ : Measure ((Up n × ℝ) × S12.SidePath)} (h1 : ρ ≪ ν.prod seedLaw)
    (h2 : κ ≪ (ρ.prod (S07.uniformSplitLaw 1)).map fun q => (q.1, P661.limPath q.2 q.1.1.2.2)) (h : ℕ) (m : MosaicMarks) (c : Lv) (C : List (ℕ × Lv)) :
    ∀ᵐ y ∂κ, Elim h m y.2 y.1.2 y.1.1.2.2 (val h m (exW y.1.1) (exX y.1.1) C) c := by
  have fU := split_finite
  have fs : SFinite seedLaw := by unfold seedLaw; infer_instance
  have mv : ∀ (μ : Measure (Up n)) [SFinite μ], AEMeasurable (fun U : Up n => val h m (exW U) (exX U) C) μ := fun μ _ =>
    val_meas hM aemeasurable_const h C fun q _ => ⟨(exW_meas _).aemeasurable, (exX_meas _).aemeasurable⟩
  -- the source
  have k0 : ∀ᵐ r ∂ρ, 0 < r.1.2.2 → c.2 ≠ 0 → ∀ d : ℤ, -(val h m (exW r.1) (exX r.1) C + c.2 * r.2 * r.1.2.2) ≠ d * r.1.2.2 := by
    refine h1.ae_le ?_
    have ml : AEMeasurable (fun r : Up n × ℝ => r.1.2.2) (ν.prod seedLaw) := measurable_fst.snd.snd.aemeasurable
    have mA : NullMeasurableSet {r : Up n × ℝ | ¬ (0 < r.1.2.2 → c.2 ≠ 0 → ∀ d : ℤ, -(val h m (exW r.1) (exX r.1) C + c.2 * r.2 * r.1.2.2) ≠ d * r.1.2.2)}
        (ν.prod seedLaw) := by
      refine (((nullMeasurableSet_lt (aemeasurable_const (b := (0 : ℝ))) ml).inter (MeasurableSet.const (c.2 ≠ 0)).nullMeasurableSet).inter
        (NullMeasurableSet.iUnion fun d : ℤ => nullMeasurableSet_eq_fun
          (((mv ν).comp_fst.add ((measurable_snd.aemeasurable.const_mul (c.2 : ℝ)).mul ml)).neg) (ml.const_mul (d : ℝ)))).congr (.of_forall fun r => propext ?_)
      change r ∈ _ ↔ ¬ _
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, Pi.neg_apply, Pi.add_apply, Pi.mul_apply]
      push Not
      tauto
    refine (P1644.ae_swap mA (.of_forall fun U => ?_)).mono fun r hr => not_not.1 hr
    by_cases hl : 0 < U.2.2
    swap
    · exact .of_forall fun x hx => hx fun h => absurd h hl
    by_cases hc : c.2 = 0
    · exact .of_forall fun x hx => hx fun _ h => absurd hc h
    have hne : (c.2 : ℝ) * U.2.2 ≠ 0 := mul_ne_zero (by exact_mod_cast hc) hl.ne'
    have k1 : ∀ᵐ x ∂seedLaw, ∀ d : ℤ, x ≠ -(d * U.2.2 + val h m (exW U) (exX U) C) / (c.2 * U.2.2) := ae_all_iff.2 fun d => by
      unfold seedLaw
      exact ae_restrict_of_ae (Measure.ae_ne _ _)
    filter_upwards [k1] with x hx hn
    refine hn fun _ _ d he => hx d ?_
    rw [eq_div_iff hne]
    linarith
  -- the path
  let g : (Up n × ℝ) × S07.CornerPath → (Up n × ℝ) × S12.SidePath := fun q => (q.1, P661.limPath q.2 q.1.1.2.2)
  have mg : Measurable g := measurable_fst.prodMk (limPath_measurable.comp (measurable_snd.prodMk measurable_fst.fst.snd.snd))
  refine h2.ae_le ?_
  have mB : NullMeasurableSet {y : (Up n × ℝ) × S12.SidePath | Elim h m y.2 y.1.2 y.1.1.2.2 (val h m (exW y.1.1) (exX y.1.1) C) c}ᶜ
      ((ρ.prod (S07.uniformSplitLaw 1)).map g) := by
    refine (elim_meas hM aemeasurable_const measurable_snd.aemeasurable measurable_fst.snd.aemeasurable measurable_fst.fst.snd.snd.aemeasurable ?_ h c).compl
    exact val_meas hM aemeasurable_const h C fun q _ =>
      ⟨((exW_meas _).comp measurable_fst.fst).aemeasurable, ((exX_meas _).comp measurable_fst.fst).aemeasurable⟩
  change (ρ.prod (S07.uniformSplitLaw 1)).map g _ᶜ = 0
  rw [Measure.map_apply₀ mg.aemeasurable mB]
  refine measure_eq_zero_iff_ae_notMem.2 (P1644.ae_swap (mB.preimage ⟨mg, Measure.AbsolutelyContinuous.rfl⟩) ?_)
  filter_upwards [k0] with r hr
  by_cases hl : 0 < r.1.2.2
  swap
  · exact .of_forall fun v hv => hv fun h => absurd h hl
  filter_upwards [hP r.1.2.2 hl (-(val h m (exW r.1) (exX r.1) C + c.2 * r.2 * r.1.2.2)) c.1.length
    (fun k => ((c.1.get k).2.1, specOf (mosaicRequests h) m (c.1.get k).2.2.1, specOf (mosaicRequests h) m (c.1.get k).2.2.2)) (fun k => (c.1.get k).1)]
    with v hv hn
  refine hn fun _ hgood he => ?_
  obtain ⟨d, e1, e2⟩ := hv hgood (by
    rw [lowSum_eq] at he
    simp only [limLow] at he
    linarith)
  have hc : c.2 = 0 := by
    by_contra hc
    exact hr hl hc d e1
  refine ⟨hc, d, ?_, e2⟩
  rw [← e1, hc]; push_cast; ring

/-! The samples. -/

def pathOf (L : PrimaryLimit) (s : Bool) (b : List ℕ) (i : ℕ) : S12.SidePath := pathAt L (S48.sideAddress s (b.take i))
def srcOf (L : PrimaryLimit) (s : Bool) (b : List ℕ) (i : ℕ) : ℝ := L.sources (Encodable.encode (S48.sideAddress s (b.take i)))

theorem val_congr {h m W W' Y Y'} {C : List (ℕ × Lv)} (hC : ∀ q ∈ C, W q.1 = W' q.1 ∧ Y q.1 = Y' q.1) : val h m W Y C = val h m W' Y' C := by
  unfold val
  rw [List.map_congr_left fun q hq => by rw [(hC q hq).1, (hC q hq).2]]

theorem elim_ae (hP : PathGeneric) (hL : ChainLaw) (hM : LowMeasurable) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} [IsProbabilityMeasure p.law]
    (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) (s : Bool) (b : List ℕ) (c : Lv) (C : List (ℕ × Lv)) (hC : ∀ q ∈ C, q.1 < b.length) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Elim h z.2 (pathAt (p.limit z.1) (S48.sideAddress s b))
      ((p.limit z.1).sources (Encodable.encode (S48.sideAddress s b))) ((p.limit z.1).perimeter (S48.sideAddress s b))
      (val h z.2 (pathOf (p.limit z.1) s b) (srcOf (p.limit z.1) s b) C) c := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hL Ω p hp hm s b
  have hval : ∀ z : Ω × MosaicMarks, val h z.2 (pathOf (p.limit z.1) s b) (srcOf (p.limit z.1) s b) C =
      val h z.2 (exW (above (p.limit z.1) s b)) (exX (above (p.limit z.1) s b)) C := fun z => val_congr fun q hq => by
    simp only [exW, exX, dite_eq_left (hC q hq)]
    exact ⟨rfl, rfl⟩
  have fm : SFinite mosaicMarkLaw := by have := P657.seeds_probability; unfold mosaicMarkLaw; infer_instance
  simp only [hval]
  have b1 : AEMeasurable (fun z : Ω × MosaicMarks => above (p.limit z.1) s b) (p.law.prod mosaicMarkLaw) := a1.comp_fst
  have mA := (elim_meas (μ := p.law.prod mosaicMarkLaw) hM measurable_snd.aemeasurable a3.comp_fst a2.comp_fst (b1.snd.snd)
    (val_meas hM measurable_snd.aemeasurable h C fun q _ => ⟨(exW_meas q.1).comp_aemeasurable b1, (exX_meas q.1).comp_aemeasurable b1⟩) h c).compl
  have sw : Measure.QuasiMeasurePreserving Prod.swap (mosaicMarkLaw.prod p.law) (p.law.prod mosaicMarkLaw) :=
    ⟨measurable_swap, by rw [Measure.prod_swap]⟩
  have key := P1644.ae_swap (mA.preimage sw) (.of_forall fun m => ?_)
  · have sw' : Measure.QuasiMeasurePreserving Prod.swap (p.law.prod mosaicMarkLaw) (mosaicMarkLaw.prod p.law) :=
      ⟨measurable_swap, by rw [Measure.prod_swap]⟩
    exact (sw'.ae key).mono fun z hz => not_not.1 hz
  have b2 : AEMeasurable (fun ω => (above (p.limit ω) s b, (p.limit ω).sources (Encodable.encode (S48.sideAddress s b)))) p.law := a1.prodMk a2
  have f1 : IsFiniteMeasure (p.law.map fun ω => above (p.limit ω) s b) := inferInstance
  have f2 : IsFiniteMeasure (p.law.map fun ω => (above (p.limit ω) s b, (p.limit ω).sources (Encodable.encode (S48.sideAddress s b)))) := inferInstance
  exact (ae_of_ae_map (b2.prodMk a3) (elim_fixed hP hM a4 a5 h m c C)).mono fun ω hω hn => hn hω

end CriticalFK.P1680
