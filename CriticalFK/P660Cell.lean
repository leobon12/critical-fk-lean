import CriticalFK.P660Mix
import CriticalFK.P494Finite
import CriticalFK.P494Base
import CriticalFK.P659Joint
import CriticalFK.S48DefsFan

/-! P660: the coupling at fixed perimeters: ring word, two disks with seeds, two fans. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P660
open P191 S48 S03

/-- Two objects as a function of the side. -/
def sides {A : Type} (p : A × A) (b : Bool) : A := if b then p.2 else p.1

theorem measurable_sides {A : Type} [MeasurableSpace A] : Measurable (sides (A := A)) := by
  refine measurable_pi_iff.2 fun b => ?_
  cases b
  · exact measurable_fst
  · exact measurable_snd

theorem pi_bool {A : Type} [MeasurableSpace A] (N : Measure A) [IsProbabilityMeasure N] :
    (N.prod N).map sides = Measure.pi fun _ : Bool => N := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have e : sides ⁻¹' (univ.pi s) = s false ×ˢ s true := by
    ext p; simp [sides]
  rw [Measure.map_apply measurable_sides (.univ_pi hs), e, Measure.prod_prod, Fintype.prod_bool, mul_comm]

theorem exchange {A U B V : Type} [MeasurableSpace A] [MeasurableSpace U] [MeasurableSpace B] [MeasurableSpace V]
    (a : Measure A) (s : Measure U) (b : Measure B) (t : Measure V) [IsProbabilityMeasure a] [IsProbabilityMeasure s]
    [IsProbabilityMeasure b] [IsProbabilityMeasure t] :
    ((a.prod s).prod (b.prod t)).map (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))) = (a.prod b).prod (s.prod t) := by
  have m : Measurable fun x : (A × U) × (B × V) => ((x.1.1, x.2.1), (x.1.2, x.2.2)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h1 : Measurable fun x : (A × U) × (B × V) => f ((x.1.1, x.2.1), (x.1.2, x.2.2)) := hf.comp m
  rw [lintegral_map hf m, lintegral_prod _ h1.aemeasurable, lintegral_prod _ h1.lintegral_prod_right'.aemeasurable,
    lintegral_prod _ hf.aemeasurable, lintegral_prod _ hf.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun x => ?_
  have h2 : ∀ u, ∫⁻ y, f ((x, y.1), (u, y.2)) ∂(b.prod t) = ∫⁻ y, ∫⁻ v, f ((x, y), (u, v)) ∂t ∂b := fun u =>
    lintegral_prod _ (hf.comp (by fun_prop : Measurable fun y : B × V => ((x, y.1), (u, y.2)))).aemeasurable
  have h3 : ∀ y, ∫⁻ u, f ((x, y), u) ∂(s.prod t) = ∫⁻ u, ∫⁻ v, f ((x, y), (u, v)) ∂t ∂s := fun y =>
    lintegral_prod _ (hf.comp (by fun_prop : Measurable fun u : U × V => ((x, y), u))).aemeasurable
  simp only [h2, h3]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact Measurable.lintegral_prod_right' (f := fun q : (U × B) × V => f ((x, q.1.2), (q.1.1, q.2))) (hf.comp (by fun_prop))

/-- The law of the code with seeds, at fixed perimeters. -/
def cellLaw (p : ℕ × ℕ) : Measure (CutCode × (Bool → I01.Seeds)) :=
  ((ringFillings p.1 p.2).map (Sigma.mk p)).prod (Measure.pi fun _ : Bool => I01.seedsLaw)

instance seeds_prob : IsProbabilityMeasure I01.seedsLaw := P659.seeds_probability

instance ring_prob (k l : ℕ) : IsProbabilityMeasure (ringFillings k l) := by unfold ringFillings independentDisks; infer_instance

theorem measurable_cellMk (p : ℕ × ℕ) : Measurable (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) p) := .of_discrete

instance cell_prob (p : ℕ × ℕ) : IsProbabilityMeasure (cellLaw p) := by
  have : IsProbabilityMeasure ((ringFillings p.1 p.2).map (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) p)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_cellMk p).aemeasurable).2 inferInstance
  unfold cellLaw; infer_instance

theorem fan_eq (k : ℕ) : fanLaw k = (P494.fillLaw k).prod I01.seedsLaw := rfl

instance fan_prob (k : ℕ) : IsProbabilityMeasure (fanLaw k) := by rw [fan_eq]; infer_instance

theorem code_law (k l : ℕ) : ((ringWordLaw k l).prod ((P494.fillLaw k).prod (P494.fillLaw l))).map (fun q => P494.codeOf k l q.1 q.2.1 q.2.2) =
    (ringFillings k l).map (Sigma.mk (k, l)) := by
  have mk := P494.measurable_toFilling k
  have ml := P494.measurable_toFilling l
  have e : (ringWordLaw k l).prod ((P494.fillLaw k).prod (P494.fillLaw l)) =
      (ringFillings k l).map (Prod.map id (Prod.map (Sigma.mk k) (Sigma.mk l))) := by
    unfold ringFillings independentDisks P494.fillLaw
    rw [Measure.map_prod_map _ _ mk ml]
    conv_lhs => rw [← Measure.map_id (μ := ringWordLaw k l)]
    rw [Measure.map_prod_map _ _ measurable_id (mk.prodMap ml)]
  rw [e, Measure.map_map (P494.measurable_codeOf k l) (measurable_id.prodMap (mk.prodMap ml))]
  congr 1
  funext ⟨w, D, E⟩
  change P494.codeOf k l w ⟨k, D⟩ ⟨l, E⟩ = _
  rw [P494.codeOf, P494.asDisk_mk, P494.asDisk_mk]

/-- The code of a word and two seeded disks. -/
def packed (k l : ℕ) (q : RingWord k l × (FanInput × FanInput)) : CutCode × (Bool → I01.Seeds) :=
  (P494.codeOf k l q.1 q.2.1.1 q.2.2.1, sides (q.2.1.2, q.2.2.2))

theorem measurable_packed (k l : ℕ) : Measurable (packed k l) :=
  ((P494.measurable_codeOf k l).comp (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst))).prodMk
    (measurable_sides.comp (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd))

theorem packed_law (k l : ℕ) : ((ringWordLaw k l).prod ((fanLaw k).prod (fanLaw l))).map (packed k l) = cellLaw (k, l) := by
  have m1 : Measurable fun x : (S08.Filling × I01.Seeds) × (S08.Filling × I01.Seeds) => ((x.1.1, x.2.1), (x.1.2, x.2.2)) := by fun_prop
  have m2 := P494.measurable_codeOf k l
  have e1 : packed k l = (Prod.map (fun q : RingWord k l × (S08.Filling × S08.Filling) => P494.codeOf k l q.1 q.2.1 q.2.2) sides) ∘
      (MeasurableEquiv.prodAssoc.symm : RingWord k l × ((S08.Filling × S08.Filling) × (I01.Seeds × I01.Seeds)) ≃ᵐ _) ∘
      (Prod.map id fun x : FanInput × FanInput => ((x.1.1, x.2.1), (x.1.2, x.2.2))) := rfl
  rw [e1, ← Measure.map_map (m2.prodMap measurable_sides) ((MeasurableEquiv.measurable _).comp (measurable_id.prodMap m1)),
    ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_id.prodMap m1),
    ← Measure.map_prod_map _ _ measurable_id m1, Measure.map_id, fan_eq, fan_eq, exchange,
    (measurePreserving_prodAssoc (ringWordLaw k l) ((P494.fillLaw k).prod (P494.fillLaw l)) (I01.seedsLaw.prod I01.seedsLaw)).symm.map_eq,
    ← Measure.map_prod_map _ _ m2 measurable_sides, code_law, pi_bool]
  rfl

theorem fan_perimeter (k : ℕ) : ∀ᵐ x ∂fanLaw k, x.1.1 = k := by
  have h : ∀ᵐ D ∂(fanLaw k).map Prod.fst, D.1 = k := by
    rw [fan_eq, Measure.map_fst_prod, measure_univ, one_smul]; exact P494.fill_perimeter k
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- **The coupling at fixed perimeters.** -/
theorem cell_coupled {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {N : Measure Z} [IsProbabilityMeasure N]
    {G : FanInput → Z → Prop} {k l : ℕ} {e ε : ℝ} (he : 0 ≤ e) (hk : CoupledUpTo e (fanLaw k) N G) (hl : CoupledUpTo e (fanLaw l) N G)
    (hw : ringWordLaw k l {w | ¬ P494.WordNear ε w} ≤ ENNReal.ofReal e) :
    CoupledUpTo (e + (e + e)) (cellLaw (k, l)) (Measure.pi fun _ : Bool => N) (fun x zz => x.1.1 = (k, l) ∧ P494.WordNear ε x.1.2.1 ∧
      ∀ side, G (codeDisk x.1 side, x.2 side) (zz side)) := by
  obtain ⟨C, a1, a2, a3, a4⟩ := hk
  obtain ⟨C', b1, b2, b3, b4⟩ := hl
  let R := (ringWordLaw k l).prod (C.prod C')
  let u : RingWord k l × ((FanInput × Z) × (FanInput × Z)) → RingWord k l × (FanInput × FanInput) := Prod.map id (Prod.map Prod.fst Prod.fst)
  let f : RingWord k l × ((FanInput × Z) × (FanInput × Z)) → (CutCode × (Bool → I01.Seeds)) × (Bool → Z) :=
    fun x => (packed k l (u x), sides (x.2.1.2, x.2.2.2))
  have mu : Measurable u := measurable_id.prodMap (measurable_fst.prodMap measurable_fst)
  have ms : Measurable (Prod.map Prod.snd Prod.snd : (FanInput × Z) × (FanInput × Z) → Z × Z) := measurable_snd.prodMap measurable_snd
  have mv : Measurable fun x : RingWord k l × ((FanInput × Z) × (FanInput × Z)) => sides (x.2.1.2, x.2.2.2) :=
    measurable_sides.comp (ms.comp measurable_snd)
  have hf : Measurable f := ((measurable_packed k l).comp mu).prodMk mv
  have hR2 : R.map Prod.snd = C.prod C' := by
    change ((ringWordLaw k l).prod (C.prod C')).map Prod.snd = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hC : (C.prod C').map Prod.fst = C := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hC' : (C.prod C').map Prod.snd = C' := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨R.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hf, ← packed_law, ← a2, ← b2, Measure.map_prod_map _ _ measurable_fst measurable_fst]
    conv_rhs => rw [← Measure.map_id (μ := ringWordLaw k l)]
    rw [Measure.map_prod_map _ _ measurable_id (measurable_fst.prodMap measurable_fst), Measure.map_map (measurable_packed k l) mu]
    rfl
  · rw [Measure.map_map measurable_snd hf, ← pi_bool]
    have : Prod.snd ∘ f = sides ∘ (Prod.map Prod.snd Prod.snd) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map measurable_sides (ms.comp measurable_snd), ← Measure.map_map ms measurable_snd, hR2,
      ← Measure.map_prod_map _ _ measurable_snd measurable_snd, a3, b3]
  · let B := toMeasurable C {z | ¬ G z.1 z.2}
    let B' := toMeasurable C' {z | ¬ G z.1 z.2}
    let S₁ : Set (RingWord k l × ((FanInput × Z) × (FanInput × Z))) := Prod.fst ⁻¹' {w | ¬ P494.WordNear ε w}
    let S₂ : Set (RingWord k l × ((FanInput × Z) × (FanInput × Z))) := Prod.snd ⁻¹' (Prod.fst ⁻¹' B)
    let S₃ : Set (RingWord k l × ((FanInput × Z) × (FanInput × Z))) := Prod.snd ⁻¹' (Prod.snd ⁻¹' B')
    have mW : MeasurableSet {w : RingWord k l | ¬ P494.WordNear ε w} := trivial
    have mB : MeasurableSet B := measurableSet_toMeasurable _ _
    have mB' : MeasurableSet B' := measurableSet_toMeasurable _ _
    refine P494.push_bad hf (N := S₁ ∪ (S₂ ∪ S₃))
      ((measurable_fst mW).union ((measurable_snd (measurable_fst mB)).union (measurable_snd (measurable_snd mB')))) ?_ ?_
    · rw [ENNReal.ofReal_add he (by positivity), ENNReal.ofReal_add he he]
      refine (measure_union_le _ _).trans (add_le_add ?_ ((measure_union_le _ _).trans (add_le_add ?_ ?_)))
      · have h : R.map Prod.fst = ringWordLaw k l := by
          change ((ringWordLaw k l).prod (C.prod C')).map Prod.fst = _
          rw [Measure.map_fst_prod, measure_univ, one_smul]
        rw [← Measure.map_apply measurable_fst mW, h]; exact hw
      · rw [← Measure.map_apply measurable_snd (measurable_fst mB), hR2, ← Measure.map_apply measurable_fst mB, hC, measure_toMeasurable]
        exact a4
      · rw [← Measure.map_apply measurable_snd (measurable_snd mB'), hR2, ← Measure.map_apply measurable_snd mB', hC', measure_toMeasurable]
        exact b4
    · have p1 : ∀ᵐ x ∂(R), x.2.1.1.1.1 = k := by
        have h1 : ∀ᵐ z ∂C, z.1.1.1 = k := ae_of_ae_map measurable_fst.aemeasurable (by rw [a2]; exact fan_perimeter k)
        have h2 : ∀ᵐ z ∂C.prod C', z.1.1.1.1 = k := ae_of_ae_map measurable_fst.aemeasurable (by rw [hC]; exact h1)
        exact ae_of_ae_map measurable_snd.aemeasurable (by rw [hR2]; exact h2)
      have p2 : ∀ᵐ x ∂(R), x.2.2.1.1.1 = l := by
        have h1 : ∀ᵐ z ∂C', z.1.1.1 = l := ae_of_ae_map measurable_fst.aemeasurable (by rw [b2]; exact fan_perimeter l)
        have h2 : ∀ᵐ z ∂C.prod C', z.2.1.1.1 = l := ae_of_ae_map measurable_snd.aemeasurable (by rw [hC']; exact h1)
        exact ae_of_ae_map measurable_snd.aemeasurable (by rw [hR2]; exact h2)
      filter_upwards [p1, p2] with x h1 h2 hx
      simp only [mem_union, not_or] at hx
      obtain ⟨h3, h4, h5⟩ := hx
      refine ⟨rfl, not_not.1 h3, fun side => ?_⟩
      cases side
      · have h6 : G x.2.1.1 x.2.1.2 := by
          by_contra hn; exact h4 (subset_toMeasurable _ _ hn)
        have h7 : codeDisk (f x).1.1 false = x.2.1.1.1 := P494.asDisk_spec h1
        rw [h7]; exact h6
      · have h6 : G x.2.2.1 x.2.2.2 := by
          by_contra hn; exact h5 (subset_toMeasurable _ _ hn)
        have h7 : codeDisk (f x).1.1 true = x.2.2.1.1 := P494.asDisk_spec h2
        rw [h7]; exact h6

end CriticalFK.P660
#print axioms CriticalFK.P660.cell_coupled
