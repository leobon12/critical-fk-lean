import CriticalFK.P493Plan
import CriticalFK.P493UniformEvent

/-! P718: the probabilistic and numerical assembly of the reservoir theorem (gap 8 of the plan P493). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P718
open S48 P493
variable {Ω : Type} [MeasurableSpace Ω]

/-- Resolved children survive reindexing of the open step. -/
theorem planResolved_sub {O : OpenStep Ω} {T : TreeSpace Ω}
    {pick : S07.CornerPath → Option ℕ} (hO : planResolved O T pick)
    {r : ℕ → ℕ} (hr : StrictMono r) : planResolved (subOpenStep O r) T pick := by
  unfold planResolved at hO ⊢
  filter_upwards [hO] with z hz
  intro C hC
  obtain ⟨C', hp, he⟩ := extend_fillings (fun n => O.per n z.1) r hr.injective C hC
  obtain ⟨L, hLx, hL, hLate, hKids⟩ := hz C' hp
  refine ⟨L.sub r, fun n => ?_, level_sub hL hr.tendsto_atTop,
    lateSmall_sub hLate hr.tendsto_atTop, ?_⟩
  · change L.x (r n) = O.fill (r n) z.1 (C n)
    rw [hLx, he]
  · intro j hj
    have hj' := hKids j hj
    change (if pick (T.path (O.tree z.1 z.2)) = some j then
      T.shift j (O.tree z.1 z.2) = z.2 ∧
        ∀ᶠ n in atTop, L.child j (r n) = C n
      else ∀ ε > 0, ∀ᶠ n in atTop,
        FullNear T 0 ε (L.child j (r n)) (T.shift j (O.tree z.1 z.2)))
    by_cases heq : pick (T.path (O.tree z.1 z.2)) = some j
    · rw [ite_eq_left heq] at hj' ⊢
      refine ⟨hj'.1, ?_⟩
      filter_upwards [hr.tendsto_atTop.eventually hj'.2] with n hn
      exact hn.trans (he n)
    · rw [ite_eq_right heq] at hj' ⊢
      exact fun ε hε => hr.tendsto_atTop.eventually (hj' ε hε)

/-- An almost sure property of the tree sample holds for the sample of the open step. -/
theorem open_tree_ae {O : OpenStep Ω} {T : TreeSpace Ω} {d : ℕ}
    {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ} (hO : O.Valid T d pick k)
    {p : Ω → Prop} (hp : ∀ᵐ ω ∂T.law, p ω) :
    ∀ᵐ z ∂O.law.prod T.law, p (O.tree z.1 z.2) := by
  apply ae_of_ae_map (p := p) hO.2.2.2.2.1.aemeasurable
  rwa [hO.2.2.2.2.2.2.1]

/-- The outside area is the total area minus the area of the selected piece. -/
theorem exterior_area_eq {O : OpenStep Ω} {T : TreeSpace Ω} {d : ℕ}
    {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ} (hO : O.Valid T d pick k)
    (hgood : ∀ᵐ ω ∂T.law, ∃ j, pick (T.path ω) = some j ∧
      (T.piece ω j).isSome ∧ 0 < S07.jumpSize (T.path ω) j)
    {s a : O.Out → ℝ}
    (h : ∀ᵐ z ∂O.law.prod T.law,
      s z.1 = selectedSize (T.path (O.tree z.1 z.2)) (pick (T.path (O.tree z.1 z.2))) ∧
      (T.disk (O.tree z.1 z.2)).totalArea = a z.1 + s z.1 ^ 2 * (T.disk z.2).totalArea) :
    ∀ᵐ z ∂O.law.prod T.law, planExteriorArea T (O.tree z.1 z.2)
      ((pick (T.path (O.tree z.1 z.2))).getD 0) = a z.1 := by
  filter_upwards [h, open_tree_ae hO hgood, hO.2.2.2.2.2.2.2] with z hz hj hv
  obtain ⟨j, hj, hp, -⟩ := hj
  choose C hC using fun n => exists_finite_filling (O.per n z.1)
  obtain ⟨L, -, -, -, hL⟩ := hv C hC
  have hh := hL j hp
  rw [ite_eq_left hj] at hh
  have hs := hz.1
  rw [hj, selectedSize_some] at hs
  rw [hj, Option.getD_some, planExteriorArea, hh.1, hz.2, hs]
  ring

/-- Every bad event of the plan is an event up to null sets. -/
theorem planBad_nullMeasurable {O : OpenStep Ω} {T : TreeSpace Ω} (hT : IsDiskTree T)
    {d : ℕ} {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ} (hO : O.Valid T d pick k)
    (hp : Measurable pick) {ε : ℝ} (hε : 0 < ε) (n : ℕ) (C : S08.Filling) :
    NullMeasurableSet (planBad O T pick ε n C) ((O.law.prod tapeLaw).prod T.law) := by
  have := hO.2.1
  have := hT.1
  let g : (O.Out × Tape) × Ω → Ω := fun z => O.tree z.1.1 z.2
  have hπ : Measurable fun z : (O.Out × Tape) × Ω => (z.1.1, z.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have hg : Measurable g := hO.2.2.2.2.1.comp hπ
  have hl : ((O.law.prod tapeLaw).prod T.law).map g = T.law := by
    change ((O.law.prod tapeLaw).prod T.law).map
      (Function.uncurry O.tree ∘ fun z => (z.1.1, z.2)) = _
    rw [← Measure.map_map hO.2.2.2.2.1 hπ, forget_noise_law, hO.2.2.2.2.2.2.1]
  have hD : Measurable fun z : (O.Out × Tape) × Ω => (O.fill n z.1.1 (C, z.1.2)).1 :=
    ((hO.2.2.2.1 n).comp
      (measurable_fst.fst.prodMk (measurable_const.prodMk measurable_fst.snd))).fst
  have hj : Measurable fun z : (O.Out × Tape) × Ω => (pick (T.path (g z))).getD 0 :=
    (measurable_of_countable (fun j : Option ℕ => j.getD 0)).comp
      (hp.comp (hT.2.2.1.comp hg))
  have ha : MeasurableSet {z : (O.Out × Tape) × Ω | C.1 = O.per n z.1.1} :=
    measurableSet_eq_fun measurable_const ((hO.2.2.1 n).comp measurable_fst.fst)
  exact ha.nullMeasurableSet.inter
    (nullMeasurable_variable_nearOff _ T hT g hg hl _ hD _ hj hε).compl

/-- One index at which all three small bounds hold gives a good outside. -/
theorem good_of_bounds {O : OpenStep Ω} {T : TreeSpace Ω} (hT : IsDiskTree T)
    (h1 : S07.L5_1) {m : ℕ} {k : ℕ → ℕ} {ε c δ : ℝ} (hε : 0 < ε)
    (hO : O.Valid T 0 (smallPick m ε) k) (n : ℕ)
    (N : O.Out → ℕ) (s a : O.Out → ℝ)
    (hN : Measurable N) (hs : Measurable s) (ha : Measurable a)
    (hv : ∀ᵐ o ∂O.law, (N o + O.per n o) % 2 = k n % 2 ∧
      ∀ C : FDisk, C.1.1 = O.per n o → (O.fill n o C).1.1 = k n ∧
        S03.diskVolume (O.fill n o C).1.2 = N o + S03.diskVolume C.1.2)
    (harea : ∀ᵐ z ∂O.law.prod T.law,
      (T.disk (O.tree z.1 z.2)).totalArea = a z.1 + s z.1 ^ 2 * (T.disk z.2).totalArea)
    {η : ℝ≥0∞} (hη : 4 * η ≤ ENNReal.ofReal ε)
    (hnum : O.law {o | ¬ (c ≤ s o ∧ s o ≤ ε ∧ |(O.per n o : ℝ) / k n - s o| < δ ∧
      |N o * areaUnit (k n) - a o| < δ)} ≤ 2 * η)
    (hhole : T.law (largeSelected T m ε) ≤ η)
    (hbad : ∀ Q : Measure ((((O.Out × Tape) × Ω) × S08.Filling)), IsProbabilityMeasure Q →
      Q.map Prod.fst = (O.law.prod tapeLaw).prod T.law →
      Q.map (fun z => (z.1.1, z.2)) =
        filled (O.law.prod tapeLaw) (fun z => O.per n z.1) →
      Q (kernelBad (planBad O T (smallPick m ε) ε n)) ≤ η) :
    (tapedOutside O T n N s a (fun o ω => selectedHole T m ε (O.tree o ω))).Good T ε c δ (k n) := by
  have := hO.2.1
  have := hT.1
  have h24 : 2 * η ≤ ENNReal.ofReal ε :=
    (mul_le_mul_left (by norm_num : (2 : ℝ≥0∞) ≤ 4) η).trans hη
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := tapedOutside_measurable hO hT n
    (fun o ω => selectedHole T m ε (O.tree o ω)) hN hs ha
  refine ⟨b1, b2, b3, b4, b5, b6, b7, b8, tapedOutside_finite_law hO n N s a _,
    tapedOutside_limit_law hO hT n N s a _, tapedOutside_volume n (k n) N s a _ hv,
    tapedOutside_area n N s a _ harea, ?_, ?_⟩
  · change (O.law.prod tapeLaw) (Prod.fst ⁻¹' {o | ¬ (c ≤ s o ∧ s o ≤ ε ∧
      |(O.per n o : ℝ) / k n - s o| < δ ∧ |N o * areaUnit (k n) - a o| < δ)}) ≤ _
    refine ((Measure.le_map_apply measurable_fst.aemeasurable _).trans ?_).trans h24
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact hnum
  · obtain ⟨U, W, hU, hW, hUm, hWm, hcov⟩ := filling_exceptional_cover
      (O.law.prod tapeLaw) T.law ((hO.2.2.1 n).comp measurable_fst)
      (planBad_nullMeasurable hT hO (measurable_smallPick m ε) hε n) hbad
    obtain ⟨V, hV, hVm, hVgood⟩ := open_selectedHole_hull h1 hT m hε hO
    have hπ : Measurable fun z : (O.Out × Tape) × Ω => (z.1.1, z.2) :=
      measurable_fst.fst.prodMk measurable_snd
    refine ⟨U ∪ (fun z => (z.1.1, z.2)) ⁻¹' V, W, hU.union (hπ hV), hW, ?_,
      hWm.trans h24, ?_⟩
    · have hV' : ((O.law.prod tapeLaw).prod T.law) ((fun z => (z.1.1, z.2)) ⁻¹' V) ≤ η := by
        rw [← Measure.map_apply hπ hV, forget_noise_law, hVm]
        exact hhole
      refine (measure_union_le _ _).trans ((add_le_add hUm hV').trans (le_trans ?_ hη))
      calc 2 * η + η = 3 * η := by ring
        _ ≤ 4 * η := mul_le_mul_left (by norm_num) η
    · intro o ω C hC hu hw
      have hu' := not_or.mp hu
      have hg := hVgood (o.1, ω) hu'.2
      refine ⟨hg.1, hg.2, ?_⟩
      by_contra hn
      rcases hcov o ω C ⟨hC, hn⟩ with h | h
      · exact hu'.1 h
      · exact hw h

theorem Gap8_of : CriticalFK.P493.Gap8 := by
  intro hD hA h1 hC hU Ω _ _ T hT ε hε
  have := hT.1
  let η : ℝ≥0∞ := ENNReal.ofReal (ε / 4)
  have hη : 0 < η := ENNReal.ofReal_pos.mpr (by positivity)
  have h4 : 4 * η ≤ ENNReal.ofReal ε := by
    have h : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [h, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨m, c, hc, hfloor, hhole, hsel⟩ := selection_bounds h1 hT hε hη
  refine ⟨c, hc, fun δ hδ => ?_⟩
  by_contra hcon
  obtain ⟨k, hk, hkbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hcon)
  let pick := smallPick m ε
  have hp : Measurable pick := measurable_smallPick m ε
  have hval : ∀ v j, pick v = some j → (S07.jumpEnumeration v j).isSome := smallPick_valid m ε
  obtain ⟨r, hr, O, hO, hE, hR⟩ := hC Ω T hT pick hp
    (Eventually.of_forall hval) k hk.tendsto_atTop
  have hk' : Tendsto (k ∘ r) atTop atTop := hk.tendsto_atTop.comp hr.tendsto_atTop
  have := hO.2.1
  obtain ⟨s, a, hs, ha, -, hsa⟩ := open_area_functions hT hp hval hO hE
  have hgood : ∀ᵐ ω ∂T.law, ∃ j, pick (T.path ω) = some j ∧
      (T.piece ω j).isSome ∧ 0 < S07.jumpSize (T.path ω) j := by
    filter_upwards [hsel, hT.2.2.2.2.2.2.2] with ω hω hg
    obtain ⟨j, hj, hpos, -, -⟩ := hω
    exact ⟨j, hj, hg.2.2.2.2.2.2.2.2.1 j (hval _ j hj), hpos⟩
  have hper := open_perimeter_ae hT hk' hO hE s (hsa.mono fun _ h => h.1) (by
    filter_upwards [hsel] with ω hω
    obtain ⟨j, hj, hpos, -, -⟩ := hω
    exact ⟨j, hj, hval _ j hj, hpos⟩)
  have hmax : ∀ᵐ o ∂O.law, s o ≤ ε := by
    have hh : ∀ᵐ z ∂O.law.prod T.law, s z.1 ≤ ε := by
      filter_upwards [hsa, open_tree_ae hO hsel] with z hz hj
      obtain ⟨j, hj, -, hlt, -⟩ := hj
      rw [hz.1, show pick (T.path (O.tree z.1 z.2)) = some j from hj, selectedSize_some]
      exact hlt.le
    exact (Measure.ae_ae_of_ae_prod hh).mono fun o ho => ho.exists.choose_spec
  have hE' := hE
  obtain ⟨⟨N, hN, hv⟩, -⟩ := hE'
  obtain ⟨q, hq, hvol⟩ := open_outside_area_subseq hD hA hT hO hk' N s a
    (hv.mono fun o ho n => (ho n).2) (hper.mono fun o ho => ⟨ho.1, ho.2.1⟩)
    (hsa.mono fun _ h => h.2)
  let O' := subOpenStep O q
  have hO' : O'.Valid T 0 pick ((k ∘ r) ∘ q) := subOpenStep_valid hO hq
  have hkq : Tendsto ((k ∘ r) ∘ q) atTop atTop := hk'.comp hq.tendsto_atTop
  have hnear := hU Ω T hT O' pick ((k ∘ r) ∘ q) hO' (subOpenStep_exterior hE q)
    (planResolved_sub hR hq) hp hkq hgood (fun n => N (q n)) (fun n => hN (q n))
    (hv.mono fun o ho n C hC => ((ho (q n)).2 C hC).2)
    (by
      have hvol' : ∀ᵐ z ∂O.law.prod T.law, Tendsto
          (fun n => (N (q n) z.1 : ℝ) * areaUnit ((k ∘ r) (q n))) atTop (𝓝 (a z.1)) :=
        Measure.quasiMeasurePreserving_fst.ae hvol
      change ∀ᵐ z ∂O.law.prod T.law, _
      filter_upwards [hvol', exterior_area_eq hO hgood hsa] with z hz he
      change Tendsto _ _ (𝓝 (planExteriorArea T (O.tree z.1 z.2)
        ((pick (T.path (O.tree z.1 z.2))).getD 0)))
      rw [he]
      exact hz) ε hε η hη
  have hnum := number_bounds O.law (fun n => O.per (q n)) (fun n => N (q n))
    ((k ∘ r) ∘ q) s a (fun n => hO.2.2.1 (q n)) (fun n => hN (q n)) hs ha
    (ε := ε) (c := c) hδ hmax
    (hper.mono fun o ho => ho.2.1.comp hq.tendsto_atTop) hvol hη
  obtain ⟨n, hn1, hn2⟩ := (hnear.and hnum).exists
  refine hkbad (r (q n)) ⟨tapedOutside O' T n (N (q n)) s a
    (fun o ω => selectedHole T m ε (O'.tree o ω)), ?_⟩
  refine good_of_bounds (k := (k ∘ r) ∘ q) hT h1 hε hO' n (N (q n)) s a (hN (q n)) hs ha
    (hv.mono fun o ho => ho (q n)) (hsa.mono fun _ h => h.2) h4 ?_ hhole.le hn1
  refine hn2.trans ?_
  rw [open_selected_size_floor hT hO hp s hs (hsa.mono fun _ h => h.1) c, two_mul]
  exact add_le_add hfloor.le le_rfl

#print axioms Gap8_of
end CriticalFK.P718
