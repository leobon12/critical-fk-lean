import CriticalFK.P1645Equal
import CriticalFK.P912Rim
import CriticalFK.P488Space

/-! P1679: absolute continuity against a product passes to the own first marginal; paths, sources and length above an address of a
pair of fans as a function of the length of the root and of what `FanChain` reads. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1679

/-- If `κ` is absolutely continuous to the image of a product under a map which keeps the first coordinate, then the first factor may be replaced
by the first marginal of `κ`. -/
theorem ac_marginal {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {κ : Measure (A × C)} [IsFiniteMeasure κ]
    {μ : Measure A} [SFinite μ] {ν : Measure B} [SFinite ν] {g : A × B → C} (hg : Measurable g)
    (h : κ ≪ (μ.prod ν).map fun q => (q.1, g q)) : κ ≪ ((κ.map Prod.fst).prod ν).map fun q => (q.1, g q) := by
  have mg : Measurable fun q : A × B => (q.1, g q) := measurable_fst.prodMk hg
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  rw [Measure.map_apply mg hS, Measure.measure_prod_null (mg hS)] at h0
  -- the points of the first factor with a big section
  let D : Set A := {a | ν (Prod.mk a ⁻¹' ((fun q : A × B => (q.1, g q)) ⁻¹' S)) ≠ 0}
  have mD : MeasurableSet D := (measurable_measure_prodMk_left (mg hS)) (measurableSet_singleton 0).compl
  have h1 : κ (Prod.fst ⁻¹' D) = 0 := by
    rw [← Measure.map_apply measurable_fst mD]
    exact h0
  have h2 : κ (S ∩ (Prod.fst ⁻¹' D)ᶜ) = 0 := by
    apply h
    have m2 : MeasurableSet (S ∩ (Prod.fst ⁻¹' D)ᶜ) := hS.inter (measurable_fst mD).compl
    rw [Measure.map_apply mg m2, Measure.measure_prod_null (mg m2)]
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ D
    · refine measure_mono_null (t := ∅) (fun b hb => absurd ha hb.2) measure_empty
    · refine measure_mono_null (fun b hb => hb.1) (not_not.1 ha)
  refine measure_mono_null (fun x hx => ?_) (measure_union_null h1 h2)
  by_cases hd : x ∈ Prod.fst ⁻¹' D
  · exact .inl hd
  · exact .inr ⟨hx, hd⟩

theorem ac_marginal_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {κ : Measure (A × B)} [IsFiniteMeasure κ]
    {μ : Measure A} [SFinite μ] {ν : Measure B} [SFinite ν] (h : κ ≪ μ.prod ν) : κ ≪ (κ.map Prod.fst).prod ν := by
  have e : (fun q : A × B => (q.1, q.2)) = id := rfl
  have := ac_marginal (κ := κ) (μ := μ) (ν := ν) (g := Prod.snd) measurable_snd (by rw [e, Measure.map_id]; exact h)
  rwa [e, Measure.map_id] at this

section fan
open S48 S07 P1645
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- What `FanChain` reads strictly above an address. -/
abbrev Past (n : ℕ) := (Fin n → CornerPath) × (Fin n → ℝ)
/-- The values of `P1645.above`. -/
abbrev Up (n : ℕ) := (Fin n → S12.SidePath) × (Fin n → ℝ) × ℝ

/-- Relative length of the ancestor at depth `k`, from the paths above. -/
def sz (a : List ℕ) (k : ℕ) (w : Fin a.length → CornerPath) : ℝ :=
  ∏ i : Fin a.length, if (i : ℕ) < k then jumpSize (w i) (P912.rankM (w i) (a.get i)) else 1

theorem sz_measurable (a : List ℕ) (k : ℕ) : Measurable (sz a k) := by
  unfold sz
  refine Finset.measurable_prod _ fun i _ => ?_
  split_ifs
  · have h : Measurable fun v : CornerPath => jumpSize v (P912.rankM v (a.get i)) := by
      have h1 : Measurable fun q : CornerPath × ℕ => jumpSize q.1 q.2 :=
        measurable_from_prod_countable_left fun n => P156.measurable_jumpSize n
      exact h1.comp (measurable_id.prodMk (P912.measurable_rankM _))
    exact h.comp (measurable_pi_apply i)
  · exact measurable_const

theorem size_snoc (Φ : FanSpace T Z) (z : Z) (i : ℕ) : ∀ (a b : List ℕ), Φ.sizeFrom z b (a ++ [i]) =
    Φ.sizeFrom z b a * jumpSize (Φ.path z (b ++ a)) (bySize (Φ.path z (b ++ a)) i)
  | [], b => by simp [FanSpace.sizeFrom]
  | j :: a, b => by
    simp only [List.cons_append, FanSpace.sizeFrom]
    rw [size_snoc Φ z i a (b ++ [j]), mul_assoc]
    simp

theorem sz_eq (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (hr : ∀ b, Φ.path z b ∈ P660.RankSet) : ∀ k ≤ a.length,
    sz a k (fun i => Φ.path z (a.take i)) = Φ.size z (a.take k)
  | 0, _ => by simp [sz, FanSpace.size, FanSpace.sizeFrom]
  | k + 1, hk => by
    have hk' : k < a.length := hk
    rw [← List.take_append_getElem hk']
    change _ = Φ.sizeFrom z [] _
    rw [size_snoc, List.nil_append]
    have ih := sz_eq Φ z a hr k hk'.le
    rw [show Φ.sizeFrom z [] (a.take k) = Φ.size z (a.take k) from rfl, ← ih]
    unfold sz
    simp only [← P912.bySize_eq (hr _)]
    have e : ∀ i : Fin a.length, (if (i : ℕ) < k + 1 then jumpSize (Φ.path z (a.take i)) (bySize (Φ.path z (a.take i)) (a.get i)) else 1) =
        (if (i : ℕ) < k then jumpSize (Φ.path z (a.take i)) (bySize (Φ.path z (a.take i)) (a.get i)) else 1) *
          if i = ⟨k, hk'⟩ then jumpSize (Φ.path z (a.take k)) (bySize (Φ.path z (a.take k)) a[k]) else 1 := by
      intro i
      rcases lt_trichotomy (i : ℕ) k with h | h | h
      · have h' : i ≠ ⟨k, hk'⟩ := fun e => h.ne (congrArg Fin.val e)
        simp [h, h', Nat.lt_succ_of_lt h]
      · obtain rfl : i = ⟨k, hk'⟩ := Fin.ext h
        simp
      · have h' : i ≠ ⟨k, hk'⟩ := fun e => h.ne' (congrArg Fin.val e)
        simp [h', not_lt.2 h.le, show ¬ (i : ℕ) < k + 1 by omega]
    simp only [e, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- Everything above, in the unit of the scale. -/
def upOf (a : List ℕ) (q : ℝ × Past a.length) : Up a.length :=
  (fun i => P661.limPath (q.2.1 i) (q.1 * sz a i q.2.1), q.2.2, q.1 * sz a a.length q.2.1)

theorem upOf_measurable (a : List ℕ) : Measurable (upOf a) := by
  have m1 : ∀ k, Measurable fun q : ℝ × Past a.length => q.1 * sz a k q.2.1 := fun k =>
    measurable_fst.mul ((sz_measurable a k).comp measurable_snd.fst)
  refine (measurable_pi_iff.2 fun i => ?_).prodMk (measurable_snd.snd.prodMk (m1 _))
  exact limPath_measurable.comp (((measurable_pi_apply i).comp measurable_snd.fst).prodMk (m1 i))

def pastOf (Φ : FanSpace T Z) (a : List ℕ) (z : Z) : Past a.length := (fun i => Φ.path z (a.take i), fun i => Φ.marks z (a.take i) 0)

/-- Scaled reading of one fan (with the measurable version `sz` of the length). -/
def scaled (Φ : FanSpace T Z) (a : List ℕ) (q : ℝ × Z) : (Up a.length × ℝ) × S12.SidePath :=
  ((upOf a (q.1, pastOf Φ a q.2), Φ.marks q.2 a 0), P661.limPath (Φ.path q.2 a) (q.1 * sz a a.length (pastOf Φ a q.2).1))

/-- The image map of `ChainLaw`. -/
def putPath (n : ℕ) (q : (Up n × ℝ) × CornerPath) : (Up n × ℝ) × S12.SidePath := (q.1, P661.limPath q.2 q.1.1.2.2)

theorem read_measurable (n : ℕ) : Measurable fun q : (Up n × ℝ) × CornerPath => P661.limPath q.2 q.1.1.2.2 :=
  limPath_measurable.comp (measurable_snd.prodMk measurable_fst.fst.snd.snd)
theorem putPath_measurable (n : ℕ) : Measurable (putPath n) := measurable_fst.prodMk (read_measurable n)

/-- **The two chains for one scaled fan.** -/
theorem scaled_chain (hC : FanChain) {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) (a : List ℕ) (m : Measure ℝ) [SFinite m] :
    Measurable (scaled Φ a) ∧
    (∃ μ : Measure (Up a.length), SFinite μ ∧ (m.prod Φ.law).map (fun q => (scaled Φ a q).1) ≪ μ.prod I01.seedLaw) ∧
    ∃ μ : Measure (Up a.length × ℝ), SFinite μ ∧ (m.prod Φ.law).map (scaled Φ a) ≪ (μ.prod (uniformSplitLaw 1)).map (putPath a.length) := by
  have hp := h.2.2.2.1
  have mp : ∀ b, Measurable fun z => Φ.path z b := fun b => h.1.2.2.1.comp (h.2.2.2.2.1 b)
  have mm : ∀ b, Measurable fun z => Φ.marks z b 0 := fun b =>
    (measurable_pi_apply 0).comp ((measurable_pi_apply b).comp h.2.2.2.2.2.1)
  have mu : Measurable (pastOf Φ a) := (measurable_pi_iff.2 fun i => mp _).prodMk (measurable_pi_iff.2 fun i => mm _)
  have mc : Measurable fun z => ((pastOf Φ a z, Φ.marks z a 0), Φ.path z a) := (mu.prodMk (mm a)).prodMk (mp a)
  obtain ⟨c1, c2⟩ := hC Ω Z T Φ h h0 a
  change Φ.law.map (fun z => (pastOf Φ a z, Φ.marks z a 0)) ≪ (Φ.law.map (pastOf Φ a)).prod I01.seedLaw at c1
  change Φ.law.map (fun z => ((pastOf Φ a z, Φ.marks z a 0), Φ.path z a)) ≪
    (Φ.law.map fun z => (pastOf Φ a z, Φ.marks z a 0)).prod (uniformSplitLaw 1) at c2
  have s1 : SFinite (uniformSplitLaw 1) := by
    have := P488.split_prob h.1
    infer_instance
  have s2 : SFinite I01.seedLaw := by unfold I01.seedLaw; infer_instance
  -- the maps
  let g1 : ℝ × Past a.length × ℝ → Up a.length × ℝ := fun q => (upOf a (q.1, q.2.1), q.2.2)
  have m1 : Measurable g1 := ((upOf_measurable a).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  let g2 : ℝ × (Past a.length × ℝ) × CornerPath → (Up a.length × ℝ) × S12.SidePath := fun q => putPath a.length (g1 (q.1, q.2.1), q.2.2)
  have m2 : Measurable g2 := (putPath_measurable _).comp ((m1.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  have e2 : scaled Φ a = g2 ∘ Prod.map id fun z => ((pastOf Φ a z, Φ.marks z a 0), Φ.path z a) := by
    rfl
  have e1 : (fun q => (scaled Φ a q).1) = g1 ∘ Prod.map id fun z => (pastOf Φ a z, Φ.marks z a 0) := rfl
  refine ⟨e2 ▸ m2.comp (measurable_id.prodMap mc), ⟨(m.prod (Φ.law.map (pastOf Φ a))).map (upOf a), inferInstance, ?_⟩,
    ⟨(m.prod (Φ.law.map fun z => (pastOf Φ a z, Φ.marks z a 0))).map g1, inferInstance, ?_⟩⟩
  · rw [e1, ← Measure.map_map m1 (measurable_id.prodMap (mu.prodMk (mm a))), ← Measure.map_prod_map _ _ measurable_id (mu.prodMk (mm a)), Measure.map_id]
    refine ((Measure.AbsolutelyContinuous.rfl.prod c1).map m1).trans ?_
    have e : g1 = Prod.map (upOf a) id ∘ MeasurableEquiv.prodAssoc.symm := rfl
    rw [e, ← Measure.map_map ((upOf_measurable a).prodMap measurable_id) MeasurableEquiv.prodAssoc.symm.measurable,
      (measurePreserving_prodAssoc _ _ _).symm.map_eq, ← Measure.map_prod_map _ _ (upOf_measurable a) measurable_id, Measure.map_id]
  · rw [e2, ← Measure.map_map m2 (measurable_id.prodMap mc), ← Measure.map_prod_map _ _ measurable_id mc, Measure.map_id]
    refine ((Measure.AbsolutelyContinuous.rfl.prod c2).map m2).trans ?_
    have e : g2 = putPath a.length ∘ Prod.map g1 id ∘ MeasurableEquiv.prodAssoc.symm := rfl
    rw [e, ← Measure.map_map (putPath_measurable _) ((m1.prodMap measurable_id).comp MeasurableEquiv.prodAssoc.symm.measurable),
      ← Measure.map_map (m1.prodMap measurable_id) MeasurableEquiv.prodAssoc.symm.measurable,
      (measurePreserving_prodAssoc _ _ _).symm.map_eq, ← Measure.map_prod_map _ _ m1 measurable_id, Measure.map_id]

end fan
end CriticalFK.P1679
