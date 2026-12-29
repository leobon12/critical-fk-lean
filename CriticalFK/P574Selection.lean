import CriticalFK.P574Topology

/-! Selecting the positive half, the near helper and the interfering run is Borel. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P574

lemma measurable_cases {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable I]
    (idx : X → I) (h : ∀ i, MeasurableSet {x | idx x = i}) (F : I → X → Y)
    (hF : ∀ i, Measurable (F i)) : Measurable (fun x => F (idx x) x) := by
  intro s hs
  have he : (fun x => F (idx x) x) ⁻¹' s = ⋃ i, {x | idx x = i} ∩ F i ⁻¹' s := by
    ext x; simp
  rw [he]
  exact MeasurableSet.iUnion fun i => (h i).inter (hF i hs)

/-- A selection which reads finitely many events is measurable. -/
lemma measurable_table {X I J : Type*} [MeasurableSpace X] [Finite J] (p : J → X → Prop)
    (hp : ∀ j, MeasurableSet {x | p j x}) (N : (J → Prop) → I) (i : I) :
    MeasurableSet {x | N (fun j => p j x) = i} := by
  have hm : Measurable (fun x => fun j => p j x) :=
    Measurable.of_eval fun j => measurableSet_setOfPred.mp (hp j)
  exact hm (MeasurableSet.of_discrete (s := {q : J → Prop | N q = i}))

/-! ### Càdlàg functions at rational times -/

lemma nnrat_btwn {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ≥0, a < q ∧ (q : ℝ≥0) < b := by
  obtain ⟨q,h1,h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr h)
  have hq : 0 ≤ q := by exact_mod_cast (a.2.trans h1.le)
  lift q to ℚ≥0 using hq
  exact ⟨q,by rw [← NNReal.coe_lt_coe]; exact_mod_cast h1,
    by rw [← NNReal.coe_lt_coe]; exact_mod_cast h2⟩

section scalar
variable {f : ℝ≥0 → ℝ}

lemma tendsto_left (hf : IsCadlag f) (t : ℝ≥0) :
    Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)) := by
  rcases eq_or_ne (𝓝[<] t) ⊥ with h | h
  · rw [h]; exact tendsto_bot
  · obtain ⟨l,hl⟩ := hf.tendsto_nhdsLT t
    have : (𝓝[<] t).NeBot := ⟨h⟩
    rwa [_root_.leftLim_eq_of_tendsto hl]

lemma exists_rat_right (hf : IsCadlag f) {t b : ℝ≥0} (htb : t < b) {U : Set ℝ}
    (hU : U ∈ 𝓝 (f t)) : ∃ q : ℚ≥0, t < q ∧ (q : ℝ≥0) < b ∧ f q ∈ U := by
  have h1 : ∀ᶠ s in 𝓝[>] t, f s ∈ U := (hf.isRightContinuous t).tendsto.eventually hU
  obtain ⟨c,hc,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h1
  obtain ⟨q,hq,hq'⟩ := nnrat_btwn (lt_min htb hc)
  exact ⟨q,hq,hq'.trans_le (min_le_left _ _),hs ⟨hq,hq'.trans_le (min_le_right _ _)⟩⟩

lemma exists_rat_left (hf : IsCadlag f) {a t : ℝ≥0} (hat : a < t) {U : Set ℝ}
    (hU : U ∈ 𝓝 (Function.leftLim f t)) : ∃ q : ℚ≥0, a < q ∧ (q : ℝ≥0) < t ∧ f q ∈ U := by
  have h1 : ∀ᶠ s in 𝓝[<] t, f s ∈ U := (tendsto_left hf t).eventually hU
  obtain ⟨c,hc,hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hat).mp h1
  obtain ⟨q,hq,hq'⟩ := nnrat_btwn (max_lt hat hc)
  exact ⟨q,(le_max_left _ _).trans_lt hq,hq',hs ⟨(le_max_right _ _).trans_lt hq,hq'⟩⟩

end scalar

def coordPath (w : S20.TangentRecord) (j : ℕ) (b : S21.Bit) (t : ℝ≥0) : ℝ :=
  w.windows j b.forward t b.coordinate

lemma coord_cadlag (w : S20.TangentRecord) (j : ℕ) (b : S21.Bit) : IsCadlag (coordPath w j b) :=
  (w.windows j b.forward).cadlag.continuous_comp (EuclideanSpace.proj b.coordinate).continuous

def ratValue (w : S20.TangentRecord) (j : ℕ) (b : S21.Bit) (q : ℚ≥0) : ℝ :=
  (w.offsets j b.forward b.coordinate).toReal + coordPath w j b q

lemma value_right (w : S20.TangentRecord) (j : ℕ) (b : S21.Bit) (t : ℝ≥0) :
    S20.tangentValue w j b false t =
      (w.offsets j b.forward b.coordinate).toReal + coordPath w j b t := by
  simp [S20.tangentValue, coordPath]
lemma value_left (w : S20.TangentRecord) (j : ℕ) (b : S21.Bit) (t : ℝ≥0) :
    S20.tangentValue w j b true t =
      (w.offsets j b.forward b.coordinate).toReal + Function.leftLim (coordPath w j b) t := by
  simp only [S20.tangentValue, ite_true]; rfl

def winLen (j : ℕ) : ℝ := S20.windowOuter j - S20.windowInner j

lemma dip_iff (w : S20.TangentRecord) (b : S21.Bit) :
    S20.TangentDip w b ↔ ∃ (j : ℕ) (q : ℚ≥0), (0 : ℝ≥0) < q ∧ ((q : ℝ≥0) : ℝ) < winLen j ∧
      ratValue w j b q < 0 := by
  constructor
  · rintro ⟨j,t,left,h0,hD,hv⟩
    cases left with
    | false =>
      rw [value_right] at hv
      have hb : t < (winLen j).toNNReal := Real.lt_toNNReal_iff_coe_lt.mpr hD
      obtain ⟨q,h1,h2,h3⟩ := exists_rat_right (coord_cadlag w j b) hb
        (U := {y | (w.offsets j b.forward b.coordinate).toReal + y < 0})
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hv)
      exact ⟨j,q,h0.trans h1,Real.lt_toNNReal_iff_coe_lt.mp h2,h3⟩
    | true =>
      rw [value_left] at hv
      obtain ⟨q,h1,h2,h3⟩ := exists_rat_left (coord_cadlag w j b) h0
        (U := {y | (w.offsets j b.forward b.coordinate).toReal + y < 0})
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hv)
      exact ⟨j,q,h1,(NNReal.coe_lt_coe.mpr h2).trans hD,h3⟩
  · rintro ⟨j,q,h0,hD,hv⟩
    exact ⟨j,q,false,h0,hD,by rw [value_right]; exact hv⟩

lemma positive_iff (w : S20.TangentRecord) (b : S21.Bit) :
    S20.TangentPositive w b ↔ ∀ (j : ℕ) (a c : ℚ≥0), (0 : ℝ≥0) < a → (a : ℝ≥0) < c →
      ((c : ℝ≥0) : ℝ) < winLen j → ∃ n : ℕ, ∀ q : ℚ≥0, (a : ℝ≥0) ≤ q → (q : ℝ≥0) ≤ c →
        1 / ((n : ℝ) + 1) ≤ ratValue w j b q := by
  constructor
  · intro h j a c ha hac hc
    obtain ⟨ε,hε,hv⟩ := h j ((a : ℝ≥0) : ℝ) ((c : ℝ≥0) : ℝ) (by exact_mod_cast ha)
      (NNReal.coe_lt_coe.mpr hac) hc
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n,fun q h1 h2 => hn.le.trans ?_⟩
    have := hv q (NNReal.coe_le_coe.mpr h1) (NNReal.coe_le_coe.mpr h2) false
    rwa [value_right] at this
  · intro h j a c ha hac hc
    have ha' : (0 : ℝ≥0) < a.toNNReal := Real.toNNReal_pos.mpr ha
    have hc0 : 0 ≤ c := (ha.trans hac).le
    have hD0 : 0 ≤ winLen j := hc0.trans hc.le
    have hcD : c.toNNReal < (winLen j).toNNReal :=
      (Real.toNNReal_lt_toNNReal_iff (hc0.trans_lt hc)).mpr hc
    obtain ⟨a0,h1,h2⟩ := nnrat_btwn ha'
    obtain ⟨c0,h3,h4⟩ := nnrat_btwn hcD
    have hac' : a.toNNReal < c.toNNReal := (Real.toNNReal_lt_toNNReal_iff (ha.trans hac)).mpr hac
    obtain ⟨n,hn⟩ := h j a0 c0 h1 (h2.trans (hac'.trans h3)) (by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hD0] at h4; exact h4)
    refine ⟨1/((n:ℝ)+1),by positivity,fun t hat htc left => ?_⟩
    have ht1 : (a0 : ℝ≥0) < t := h2.trans_le (Real.toNNReal_le_iff_le_coe.mpr hat)
    have ht2 : t < (c0 : ℝ≥0) := lt_of_le_of_lt
      (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc0]; exact htc) h3
    by_contra hlt
    rw [not_le] at hlt
    have ho : IsOpen {y : ℝ | (w.offsets j b.forward b.coordinate).toReal + y < 1/((n:ℝ)+1)} :=
      isOpen_lt (by fun_prop) continuous_const
    cases left with
    | false =>
      rw [value_right] at hlt
      obtain ⟨q,q1,q2,q3⟩ := exists_rat_right (coord_cadlag w j b) ht2 (ho.mem_nhds hlt)
      exact absurd (hn q (ht1.trans q1).le q2.le) (not_le.mpr q3)
    | true =>
      rw [value_left] at hlt
      obtain ⟨q,q1,q2,q3⟩ := exists_rat_left (coord_cadlag w j b) ht1 (ho.mem_nhds hlt)
      exact absurd (hn q q1.le (q2.trans ht2).le) (not_le.mpr q3)

lemma measurable_windows (j : ℕ) (b : Bool) :
    Measurable (fun w : S20.TangentRecord => w.windows j b) :=
  ((continuous_apply b).comp ((continuous_apply j).comp
    (continuous_fst.comp tangentHomeo.continuous))).measurable
lemma measurable_offsets (j : ℕ) (b : Bool) (a : Fin 2) :
    Measurable (fun w : S20.TangentRecord => w.offsets j b a) :=
  ((continuous_apply a).comp ((continuous_apply b).comp ((continuous_apply j).comp
    (continuous_fst.comp (continuous_snd.comp tangentHomeo.continuous))))).measurable
lemma measurable_osc (j : ℕ) : Measurable (fun w : S20.TangentRecord => w.oscillation j) :=
  ((continuous_apply j).comp
    (continuous_snd.comp (continuous_snd.comp tangentHomeo.continuous))).measurable

lemma measurable_ratValue (j : ℕ) (b : S21.Bit) (q : ℚ≥0) :
    Measurable (fun w => ratValue w j b q) := by
  refine (measurable_ereal_toReal.comp (measurable_offsets j _ _)).add ?_
  exact (EuclideanSpace.proj b.coordinate).continuous.measurable.comp
    ((GMCTilings.CadlagPath.measurable_eval _).comp (measurable_windows j _))

lemma measurableSet_dip (b : S21.Bit) : MeasurableSet {w | S20.TangentDip w b} := by
  simp only [dip_iff, ofPred_exists]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun q => ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_lt (measurable_ratValue j b q) measurable_const))

lemma measurableSet_positive (b : S21.Bit) : MeasurableSet {w | S20.TangentPositive w b} := by
  simp only [positive_iff, ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun a => MeasurableSet.iInter fun c =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_ratValue j b q)

lemma measurableSet_finite : MeasurableSet {w | S20.FiniteCore w} := by
  refine MeasurableSet.inter (s₁ := {w : S20.TangentRecord | ∀ j, w.oscillation j < ⊤})
    (s₂ := {w : S20.TangentRecord | Tendsto w.oscillation atTop (𝓝 0)}) ?_ ?_
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (measurable_osc j) measurable_const
  · exact measurableSet_tendsto (𝓝 0) measurable_osc

instance : Finite S21.Bit := Finite.of_fintype _

lemma measurableSet_onePositive : MeasurableSet {w | S20.ExactlyOnePositive w} := by
  refine measurableSet_finite.inter (s₂ := {w | ∃ b, S20.TangentPositive w b ∧
    ∀ b', b' ≠ b → S20.TangentDip w b'}) ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun b => (measurableSet_positive b).inter
    (s₂ := {w | ∀ b', b' ≠ b → S20.TangentDip w b'}) ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun b' => MeasurableSet.iInter fun _ => measurableSet_dip b'

lemma measurableSet_half (b : S21.Bit) :
    MeasurableSet {w | I01.positiveHalf w = b} := by
  refine measurable_table (J := S21.Bit ⊕ S21.Bit)
    (fun j w => j.elim (S20.TangentPositive w) (S20.TangentDip w)) ?_
    (fun T => if h : ∃ b, T (.inl b) ∧ ∀ b', b' ≠ b → T (.inr b') then h.choose else default) b
  rintro (j | j)
  · exact measurableSet_positive j
  · exact measurableSet_dip j

section reading
variable {d : ℕ}

lemma measurable_main : Measurable (I01.BaseReading.main (d := d)) := continuous_main.measurable
lemma measurable_aperture (i : Fin 2) (b : Bool) :
    Measurable (fun x : I01.BaseReading d => x.aperture i b) :=
  ((continuous_apply b).comp ((continuous_apply i).comp
    (continuous_snd.comp (baseHomeo d).continuous))).measurable
lemma measurable_kind : Measurable (I01.ApertureReading.kind (d := d)) :=
  (continuous_fst.comp (apertureHomeo d).continuous).measurable
lemma measurable_crossing : Measurable (I01.ApertureReading.crossing (d := d)) :=
  (continuous_fst.comp (continuous_snd.comp (apertureHomeo d).continuous)).measurable
lemma measurable_margin (K : ℕ) : Measurable (fun g : I01.ApertureReading d => g.margin K) :=
  ((continuous_apply K).comp (continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp (apertureHomeo d).continuous)))).measurable
lemma measurable_helper (k : Fin (2*d)) :
    Measurable (fun g : I01.ApertureReading d => g.helper k) :=
  ((continuous_apply k).comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (apertureHomeo d).continuous)))).measurable

lemma measurable_helperTuple : Measurable I01.HelperReading.tuple :=
  helperHomeo.continuous.measurable

/-- The first index with a property. -/
def firstIndex (T : Fin (2*d) → Prop) : Option (Fin (2*d)) :=
  if h : ∃ k : ℕ, ∃ hk : k < 2*d, T ⟨k,hk⟩ then
    some ⟨Nat.find h, (Nat.find_spec h).choose⟩ else none

lemma near_eq (g : I01.ApertureReading d) :
    I01.nearHelper g = firstIndex fun j => (g.helper j).seedDistance = 0 := by
  unfold I01.nearHelper firstIndex
  congr!

lemma early_eq (g : I01.ApertureReading d) :
    I01.interferingHelper g = firstIndex fun k => (g.helper k).consumption = 0 ∧
      ∃ j, I01.nearHelper g = some j ∧ k.val < j.val := by
  unfold I01.interferingHelper firstIndex
  congr!

lemma measurableSet_near (o : Option (Fin (2*d))) :
    MeasurableSet {g : I01.ApertureReading d | I01.nearHelper g = o} := by
  simp only [near_eq]
  refine measurable_table (X := I01.ApertureReading d) (J := Fin (2*d))
    (fun j g => (I01.ApertureReading.helper g j).seedDistance = 0) ?_ firstIndex o
  intro j
  have hm : Measurable (fun g : I01.ApertureReading d => (g.helper j).seedDistance) :=
    (measurable_helperTuple.comp (measurable_helper j)).snd.snd.snd.snd.snd.fst
  exact hm (measurableSet_singleton 0)

lemma measurableSet_early (o : Option (Fin (2*d))) :
    MeasurableSet {g : I01.ApertureReading d | I01.interferingHelper g = o} := by
  simp only [early_eq]
  refine measurable_table (X := I01.ApertureReading d) (J := Fin (2*d))
    (fun k g => (I01.ApertureReading.helper g k).consumption = 0 ∧
      ∃ j, I01.nearHelper g = some j ∧ k.val < j.val) ?_ firstIndex o
  intro k
  have hm : Measurable (fun g : I01.ApertureReading d => (g.helper k).consumption) :=
    (measurable_helperTuple.comp (measurable_helper k)).snd.snd.snd.snd.snd.snd.fst
  refine (hm (measurableSet_singleton 0)).inter
    (s₂ := {g : I01.ApertureReading d | ∃ j, I01.nearHelper g = some j ∧ k.val < j.val}) ?_
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun j => (measurableSet_near (some j)).inter (MeasurableSet.const _)

/-- `passageOf` with the finite selections made constant. -/
def passageAt (b : S21.Bit) (near early : Option (Fin (2*d))) (x : I01.BaseReading d) :
    S20.PassageObservation :=
  let g := x.aperture b.coordinate (!b.forward)
  let near' := (near.map g.helper).getD I01.noReading
  let charged := (early.map g.helper).getD I01.noReading
  { main := x.main
    helper := near'.record
    transfer := g.kind
    protectedDirection := b
    crossingDistance := g.crossing
    exteriorMargin := ⨆ K, g.margin K
    helperStartPerimeter := near'.perimeter
    helperStartOffset := near'.offset.toReal
    helperExecutedTime := near'.executed
    accessible := decide (S20.ExactlyOnePositive x.main) && near'.available && early.isNone
    earlierConsumption := early.isSome
    sourceDistances := charged.source
    ladderError := charged.ladder }

lemma measurable_pick (b : S21.Bit) (o : Option (Fin (2*d))) :
    Measurable (fun x : I01.BaseReading d => ((o.map
      (x.aperture b.coordinate (!b.forward)).helper).getD I01.noReading)) := by
  cases o with
  | none => exact measurable_const
  | some k => exact (measurable_helper k).comp (measurable_aperture _ _)

lemma measurable_passageAt (b : S21.Bit) (near early : Option (Fin (2*d))) :
    Measurable (passageAt b near early) := by
  have hg := measurable_aperture (d := d) b.coordinate (!b.forward)
  have hn := measurable_helperTuple.comp (measurable_pick b near)
  have hc := measurable_helperTuple.comp (measurable_pick b early)
  have ho : Measurable (fun x : I01.BaseReading d => decide (S20.ExactlyOnePositive x.main)) := by
    refine measurable_to_bool ?_
    have h := measurable_main (d := d) measurableSet_onePositive
    convert h using 1
    ext x; simp
  have ha : Measurable (fun x : I01.BaseReading d => (decide (S20.ExactlyOnePositive x.main) &&
      (((near.map (x.aperture b.coordinate (!b.forward)).helper).getD I01.noReading).available)
        && early.isNone)) :=
    (measurable_of_countable (fun p : Bool × Bool => p.1 && p.2 && early.isNone)).comp
      (ho.prodMk hn.snd.fst)
  refine measurable_comap_iff.mpr ?_
  exact measurable_main.prodMk (hn.fst.prodMk ((measurable_kind.comp hg).prodMk
    (measurable_const.prodMk ((measurable_crossing.comp hg).prodMk
    ((Measurable.iSup fun K => (measurable_margin K).comp hg).prodMk
    (hn.snd.snd.fst.prodMk ((measurable_ereal_toReal.comp hn.snd.snd.snd.fst).prodMk
    (hn.snd.snd.snd.snd.fst.prodMk (ha.prodMk (measurable_const.prodMk
    (hc.snd.snd.snd.snd.snd.snd.snd.fst.prodMk hc.snd.snd.snd.snd.snd.snd.snd.snd)))))))))))

lemma measurable_passageOf : Measurable (I01.passageOf : I01.BaseReading d → _) := by
  let idx : I01.BaseReading d → S21.Bit × Option (Fin (2*d)) × Option (Fin (2*d)) := fun x =>
    let b := I01.positiveHalf x.main
    let g := x.aperture b.coordinate (!b.forward)
    (b, I01.nearHelper g, I01.interferingHelper g)
  have h := measurable_cases idx ?_ (fun i => passageAt i.1 i.2.1 i.2.2)
    fun i => measurable_passageAt i.1 i.2.1 i.2.2
  · exact h
  · rintro ⟨b,n,e⟩
    have he : {x : I01.BaseReading d | idx x = (b,n,e)} =
        {x | I01.positiveHalf x.main = b} ∩
          ({x | I01.nearHelper (x.aperture b.coordinate (!b.forward)) = n} ∩
           {x | I01.interferingHelper (x.aperture b.coordinate (!b.forward)) = e}) := by
      ext x
      simp only [idx, mem_ofPred_eq, Prod.mk.injEq, mem_inter_iff]
      constructor
      · rintro ⟨rfl,h1,h2⟩; exact ⟨rfl,h1,h2⟩
      · rintro ⟨rfl,h1,h2⟩; exact ⟨rfl,h1,h2⟩
    rw [he]
    exact (measurable_main (measurableSet_half b)).inter
      ((measurable_aperture _ _ (measurableSet_near n)).inter
        (measurable_aperture _ _ (measurableSet_early e)))

end reading

theorem PassageReadingMeasurable_of : CriticalFK.I01.PassageReadingMeasurable :=
  fun _ => ⟨base_borel, measurable_passageOf⟩

end CriticalFK.P574
