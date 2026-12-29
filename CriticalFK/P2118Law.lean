import CriticalFK.P2118Header
import CriticalFK.P1191Averages

/-! P2118: on the good charts the private tapes of blocks and entries are independent, exactly, of everything which is conditioned: the
raw key, the header and the fillings of the entries. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2118
open I01 P1404 P562 P564 P1191

-- another file, imported indirectly, has a second instance on `Option ℕ`; the statement of `P1191` uses the first one
attribute [-instance] CriticalFK.P165.instMeasurableSpaceOptionNat_criticalFK

/-! The law of the joined tape. -/

theorem sum_law {A B : Type} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : A ⊕ B => μ).map (fun v => ((fun a => v (.inl a)), fun b => v (.inr b))) =
      (Measure.infinitePi fun _ : A => μ).prod (Measure.infinitePi fun _ : B => μ) := by
  have hf : Measurable fun z : (A → ℝ) × (B → ℝ) => (Sum.elim z.1 z.2 : A ⊕ B → ℝ) := by
    refine measurable_pi_iff.2 fun s => ?_
    cases s with
    | inl a => exact (measurable_pi_apply a).comp measurable_fst
    | inr b => exact (measurable_pi_apply b).comp measurable_snd
  have h : ((Measure.infinitePi fun _ : A => μ).prod (Measure.infinitePi fun _ : B => μ)).map
      (fun z => (Sum.elim z.1 z.2 : A ⊕ B → ℝ)) = Measure.infinitePi fun _ : A ⊕ B => μ := by
    refine Measure.eq_infinitePi _ fun s T hT => ?_
    rw [Measure.map_apply hf (.pi s.countable_toSet fun i _ => hT i)]
    have : (fun z : (A → ℝ) × (B → ℝ) => (Sum.elim z.1 z.2 : A ⊕ B → ℝ)) ⁻¹' (Set.pi s T) =
        (Set.pi s.toLeft fun a => T (.inl a)) ×ˢ (Set.pi s.toRight fun b => T (.inr b)) := by
      ext z
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_toLeft, Finset.mem_toRight]
      constructor
      · exact fun h => ⟨fun a ha => h _ ha, fun b hb => h _ hb⟩
      · rintro ⟨h1, h2⟩ (a | b) hs
        · exact h1 a hs
        · exact h2 b hs
    rw [this, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => hT _), Measure.infinitePi_pi _ (fun i _ => hT _)]
    conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := s)]
    rw [Finset.prod_disjSum]
  rw [← h, Measure.map_map (by fun_prop) hf]
  exact Measure.map_id

/-- The joined tape, by blocks and by entries. -/
def split (c : FiniteChartCode) (I : Finset ℕ) (v : Index c I → ℝ) : (Fin c.blocks → BlockSeeds) × (I → Seeds) :=
  (fun b i q => v (.inl (b,i,q)), fun i q => v (.inr (i,q)))

theorem split_measurable (c : FiniteChartCode) (I : Finset ℕ) : Measurable (split c I) := by
  unfold split; fun_prop

theorem split_law (c : FiniteChartCode) (I : Finset ℕ) :
    (Measure.infinitePi fun _ : Index c I => seedLaw).map (split c I) = (blockTapesLaw c).prod (entryTapesLaw I) := by
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have := blockTapesLaw_probability c
  have := entryTapesLaw_probability I
  have m1 : Measurable fun v : TapeIndex c → ℝ => (fun b i q => v (b,i,q) : Fin c.blocks → BlockSeeds) := by fun_prop
  have m2 : Measurable fun v : I × SeedKey → ℝ => (fun i q => v (i,q) : I → Seeds) := by fun_prop
  have h1 : (Measure.infinitePi fun _ : TapeIndex c => seedLaw).map (fun v => (fun b i q => v (b,i,q) : Fin c.blocks → BlockSeeds)) =
      blockTapesLaw c := by
    ext S hS
    rw [Measure.map_apply m1 hS]
    exact index_law c (P1118.rankKey_injective c) hS
  have h2 : (Measure.infinitePi fun _ : I × SeedKey => seedLaw).map (fun v => (fun i q => v (i,q) : I → Seeds)) = entryTapesLaw I := by
    have := Measure.infinitePi_map_curry (fun (_ : I) (_ : SeedKey) => seedLaw)
    exact this.trans (Measure.infinitePi_eq_pi _)
  have h3 := congrArg (Measure.map (Prod.map (fun v : TapeIndex c → ℝ => (fun b i q => v (b,i,q) : Fin c.blocks → BlockSeeds))
    (fun v : I × SeedKey → ℝ => (fun i q => v (i,q) : I → Seeds)))) (sum_law (A := TapeIndex c) (B := I × SeedKey) seedLaw)
  rw [← Measure.map_prod_map _ _ m1 m2, h1, h2, Measure.map_map (m1.prodMap m2) (by fun_prop)] at h3
  exact h3

/-! One event which does not see the private seeds. -/

section one
variable {A : Type} [Countable A] {f : A → SeedKey} (hf : Function.Injective f)
include hf

theorem upper_gen (P : ℝ) (E : Set PalmSample)
    (hE : ∀ x ∈ E, ∀ u : Seeds, (∀ s ∉ range f, u s = palmTape x s) → P1302.setTape x u ∈ E) {S : Set (A → ℝ)} (hS : MeasurableSet S) :
    pairLaw P (E ∩ {x | (fun a => palmTape x (f a)) ∈ S}) ≤ pairLaw P E * (Measure.infinitePi fun _ : A => seedLaw) S := by
  refine le_trans (P1302.fresh f hf P E S hS) (mul_le_mul_left (measure_mono ?_) _)
  rintro x ⟨u, hu, hs⟩
  exact hE _ hu (palmTape x) fun s h => (hs s h).symm

theorem exact_gen {P : ℝ} (hP : 0 < P) (E : Set PalmSample)
    (hE : ∀ x ∈ E, ∀ u : Seeds, (∀ s ∉ range f, u s = palmTape x s) → P1302.setTape x u ∈ E) {S : Set (A → ℝ)} (hS : MeasurableSet S) :
    pairLaw P (E ∩ {x | (fun a => palmTape x (f a)) ∈ S}) = pairLaw P E * (Measure.infinitePi fun _ : A => seedLaw) S := by
  have : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P505.ring_law hP
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have h1 := upper_gen hf P E hE hS
  have h2 := upper_gen hf P E hE hS.compl
  have hg : Measurable fun x : PalmSample => (fun a => palmTape x (f a)) :=
    measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp palmTape_measurable
  have hT : MeasurableSet {x | (fun a => palmTape x (f a)) ∈ S} := hg hS
  have hsplit := measure_inter_add_sdiff (μ := pairLaw P) E hT
  have he : {x | (fun a => palmTape x (f a)) ∈ Sᶜ} = {x | (fun a => palmTape x (f a)) ∈ S}ᶜ := rfl
  rw [he, ← sdiff_eq] at h2
  have hone := measure_add_measure_compl (μ := Measure.infinitePi fun _ : A => seedLaw) hS
  rw [measure_univ] at hone
  generalize pairLaw P (E ∩ {x | (fun a => palmTape x (f a)) ∈ S}) = a at *
  generalize pairLaw P (E \ {x | (fun a => palmTape x (f a)) ∈ S}) = b at *
  have he : pairLaw P E ≠ ∞ := measure_ne_top _ _
  generalize pairLaw P E = e at *
  have hs' : (Measure.infinitePi fun _ : A => seedLaw) Sᶜ ≠ ∞ := measure_ne_top _ _
  generalize (Measure.infinitePi fun _ : A => seedLaw) S = s at *
  generalize (Measure.infinitePi fun _ : A => seedLaw) Sᶜ = t at *
  refine le_antisymm h1 ((ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top he hs')).1 ?_)
  calc e * s + e * t = e := by rw [← mul_add, hone, mul_one]
    _ = a + b := hsplit.symm
    _ ≤ a + e * t := by gcongr

end one

/-! Everything which is conditioned, and the private seeds. -/

variable {c : FiniteChartCode} {I : Finset ℕ} {P : ℝ}

/-- The disks of the entries in `I`. -/
def codes (c : FiniteChartCode) (I : Finset ℕ) (P : ℝ) (z : PalmSample × MosaicMarks) : I → DiskCode := fun i => entryCode c P i z

/-- The private seeds. -/
def seedsOf (c : FiniteChartCode) (I : Finset ℕ) (P : ℝ) (z : PalmSample × MosaicMarks) : Index c I → ℝ :=
  fun a => palmTape z.1 (joint c I (P1118.listsOf c z.1 P z.2) (codes c I P z) a)

/-- Raw key, header and the disks of the entries. -/
abbrev Known (c : FiniteChartCode) (I : Finset ℕ) := RawChartKey c × Header × (I → DiskCode)

def known (c : FiniteChartCode) (I : Finset ℕ) (P : ℝ) (z : PalmSample × MosaicMarks) : Known c I :=
  (rawChartKey c z.1 P z.2, headOf c P z, codes c I P z)

theorem codes_measurable : Measurable (codes c I P) := measurable_pi_iff.2 fun i => nuisanceCode_measurable c P i

theorem headOf_measurable (hcb : ChartCutBorel) : Measurable (headOf c P) := by
  have h1 : Measurable fun z : PalmSample × MosaicMarks => (outsideOf c (finiteChartCut c z.1 P z.2)).2 :=
    (measurable_snd.comp (measurable_outsideOf c)).comp (hcb c P)
  exact ((measurable_fst.comp h1).prodMk (measurable_fst.comp (measurable_snd.comp h1))).prodMk
    (measurable_pi_iff.2 fun i => (measurable_of_countable codeSize).comp (nuisanceCode_measurable c P i))

theorem known_measurable (hcb : ChartCutBorel) : Measurable (known c I P) :=
  (rawChartKey_measurable c P).prodMk ((headOf_measurable hcb).prodMk codes_measurable)

theorem seedsOf_measurable : Measurable (seedsOf c I P) := by
  let g : PalmSample × MosaicMarks → P1118.DiskLists c × (I → DiskCode) := fun z => (P1118.listsOf c z.1 P z.2, codes c I P z)
  have hs : ∀ y, MeasurableSet {z | g z = y} := by
    rintro ⟨l, e⟩
    have h1 := measurableSet_setOfPred.2 (lists_measurable c P l)
    have h2 : MeasurableSet {z | codes c I P z = e} := codes_measurable (measurableSet_singleton e)
    have : {z | g z = (l, e)} = {z | P1118.listsOf c z.1 P z.2 = l} ∩ {z | codes c I P z = e} := by ext z; simp [g]
    rw [this]; exact h1.inter h2
  intro S hS
  have : seedsOf c I P ⁻¹' S = ⋃ y : P1118.DiskLists c × (I → DiskCode), {z | g z = y} ∩
      {z | (fun a => palmTape z.1 (joint c I y.1 y.2 a)) ∈ S} := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    exact ⟨fun h => ⟨g z, rfl, h⟩, by rintro ⟨y, rfl, h⟩; exact h⟩
  rw [this]
  refine .iUnion fun y => (hs y).inter ?_
  have : Measurable fun z : PalmSample × MosaicMarks => (fun a => palmTape z.1 (joint c I y.1 y.2 a)) :=
    measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp (palmTape_measurable.comp measurable_fst)
  exact this hS

/-- For fixed marks. -/
theorem slice_all (hcb : ChartCutBorel) (hc : c.Separable) (hP : 0 < P) (m : MosaicMarks) {K : Set (Known c I)} (hK : MeasurableSet K)
    {S : Set (Index c I → ℝ)} (hS : MeasurableSet S) :
    pairLaw P {x | (Good c P x m ∧ known c I P (x,m) ∈ K) ∧ seedsOf c I P (x,m) ∈ S} =
      pairLaw P {x | Good c P x m ∧ known c I P (x,m) ∈ K} * (Measure.infinitePi fun _ : Index c I => seedLaw) S := by
  have hj : Measurable fun x : PalmSample => (x,m) := measurable_id.prodMk measurable_const
  let E : P1118.DiskLists c × (I → DiskCode) → Set PalmSample := fun y =>
    {x | (Good c P x m ∧ known c I P (x,m) ∈ K) ∧ P1118.listsOf c x P m = y.1 ∧ codes c I P (x,m) = y.2}
  have hK' : MeasurableSet {x | Good c P x m ∧ known c I P (x,m) ∈ K} :=
    (measurableSet_setOfPred.2 ((good_measurable c P).comp hj)).inter (((known_measurable hcb).comp hj) hK)
  have hE : ∀ y, MeasurableSet (E y) := fun y =>
    hK'.inter ((measurableSet_setOfPred.2 ((lists_measurable c P y.1).comp hj)).inter
      ((codes_measurable.comp hj) (measurableSet_singleton y.2)))
  have hd : Pairwise (Function.onFun Disjoint E) := fun y y' h =>
    Set.disjoint_left.2 fun x hx hx' => h (Prod.ext (hx.2.1.symm.trans hx'.2.1) (hx.2.2.symm.trans hx'.2.2))
  have hread : ∀ y, E y ∩ {x | seedsOf c I P (x,m) ∈ S} = E y ∩ {x | (fun a => palmTape x (joint c I y.1 y.2 a)) ∈ S} := by
    intro y
    ext x
    refine and_congr_right fun hx => ?_
    unfold seedsOf
    simp only [mem_ofPred_eq, hx.2.1, hx.2.2]
  have h1 : ∀ y, pairLaw P (E y ∩ {x | seedsOf c I P (x,m) ∈ S}) =
      pairLaw P (E y) * (Measure.infinitePi fun _ : Index c I => seedLaw) S := by
    intro y
    rw [hread]
    rcases (E y).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · rw [he]; simp
    have hf : Function.Injective (joint c I y.1 y.2) := by
      rw [← hx₀.2.1, ← hx₀.2.2]; exact joint_injective hc hx₀.1.1.1
    refine exact_gen hf hP (E y) ?_ hS
    rintro x hx u hu
    have h := stable_all c I x P m hx.1.1 u (by rw [← hx.2.1, ← hx.2.2] at hu; exact hu)
    have hco : codes c I P (P1302.setTape x u, m) = codes c I P (x,m) := funext fun i => h.codes i
    refine ⟨⟨h.good, ?_⟩, h.lists.trans hx.2.1, hco.trans hx.2.2⟩
    have : known c I P (P1302.setTape x u, m) = known c I P (x,m) := Prod.ext h.key (Prod.ext h.head hco)
    change known c I P (P1302.setTape x u, m) ∈ K
    rw [this]; exact hx.1.2
  have hU : {x | Good c P x m ∧ known c I P (x,m) ∈ K} = ⋃ y, E y := by
    ext x; simp [E]
  have hT : MeasurableSet {x | seedsOf c I P (x,m) ∈ S} := (seedsOf_measurable.comp hj) hS
  have h2 : {x | (Good c P x m ∧ known c I P (x,m) ∈ K) ∧ seedsOf c I P (x,m) ∈ S} = ⋃ y, E y ∩ {x | seedsOf c I P (x,m) ∈ S} := by
    rw [← iUnion_inter, ← hU]; rfl
  rw [h2, hU, measure_iUnion hd hE, measure_iUnion (fun y y' h => (hd h).mono inter_subset_left inter_subset_left)
    (fun y => (hE y).inter hT), ← ENNReal.tsum_mul_right]
  exact tsum_congr h1

/-- For the marked map and the marks together, on any set of marks. -/
theorem rect_all (hcb : ChartCutBorel) (hc : c.Separable) (hP : 0 < P) {B : Set MosaicMarks} (hB : MeasurableSet B)
    {K : Set (Known c I)} (hK : MeasurableSet K) {S : Set (Index c I → ℝ)} (hS : MeasurableSet S) :
    ((pairLaw P).prod mosaicMarkLaw) {z | (z.2 ∈ B ∧ Good c P z.1 z.2 ∧ known c I P z ∈ K) ∧ seedsOf c I P z ∈ S} =
      ((pairLaw P).prod mosaicMarkLaw) {z | z.2 ∈ B ∧ Good c P z.1 z.2 ∧ known c I P z ∈ K} *
        (Measure.infinitePi fun _ : Index c I => seedLaw) S := by
  have : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P505.ring_law hP
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hA : MeasurableSet {z : PalmSample × MosaicMarks | z.2 ∈ B ∧ Good c P z.1 z.2 ∧ known c I P z ∈ K} :=
    (measurable_snd hB).inter ((measurableSet_setOfPred.2 (good_measurable c P)).inter ((known_measurable hcb) hK))
  have hA' : MeasurableSet {z : PalmSample × MosaicMarks | (z.2 ∈ B ∧ Good c P z.1 z.2 ∧ known c I P z ∈ K) ∧ seedsOf c I P z ∈ S} :=
    hA.inter (seedsOf_measurable hS)
  rw [Measure.prod_apply_symm hA', Measure.prod_apply_symm hA, ← lintegral_mul_const _ (measurable_measure_prodMk_right hA)]
  refine lintegral_congr fun m => ?_
  by_cases hm : m ∈ B
  · simpa [hm] using slice_all hcb hc hP m hK hS
  · simp [hm]

end CriticalFK.P2118
#print axioms CriticalFK.P2118.rect_all
#print axioms CriticalFK.P2118.split_law
