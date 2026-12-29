import CriticalFK.P1306Mean

/-! P1306: the counted samples of the selected cells are a restriction of the product intensity of
the two systems over one field. The restriction is a null measurable set of triples (field, inner
wall, outer wall); neither system is kept. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1306
open S10 P801 P1080 P202 P1171 P1304
open P1081 (countedKernel)

/-- A set of values which is Borel when read on the source is null measurable. -/
theorem null_of_factor {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableEq Y] {Λ : Measure X} [SFinite Λ] {π : X → Y}
    (hπ : Measurable π) {G : Set X} (hG : MeasurableSet G) {G₀ : Set Y}
    (h : ∀ᵐ x ∂Λ, x ∈ G ↔ π x ∈ G₀) : NullMeasurableSet G₀ (Λ.map π) := by
  have h' : ∀ᵐ x ∂Λ.toFinite, x ∈ G ↔ π x ∈ G₀ := (toFinite_absolutelyContinuous Λ).ae_le h
  suffices hs : NullMeasurableSet G₀ (Λ.toFinite.map π) from
    hs.mono_ac ((absolutelyContinuous_toFinite Λ).map hπ)
  have : IsFiniteMeasure (Λ.toFinite.map π) := Measure.isFiniteMeasure_map _ _
  obtain ⟨M, hMk, hM⟩ := P206.exists_record_kernel Λ.toFinite π id hπ aemeasurable_id
  have hm : Measurable fun x : X => (π x, id x) := hπ.prodMk measurable_id
  have hq : Measure.QuasiMeasurePreserving Prod.snd (Λ.toFinite.map fun x => (π x, id x)) Λ.toFinite := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd hm]
    exact (Measure.map_id (μ := Λ.toFinite)).le.absolutelyContinuous
  have hd : ∀ᵐ w ∂Λ.toFinite.map (fun x => (π x, id x)), π w.2 = w.1 := by
    have hs : MeasurableSet {w : Y × X | π w.2 = w.1} :=
      measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst
    exact (ae_map_iff hm.aemeasurable hs).2 (ae_of_all _ fun _ => rfl)
  have ha := hd.and (hq.ae h')
  rw [hM] at ha
  have hb := Measure.ae_ae_of_ae_compProd ha
  have hG1 : MeasurableSet {y | M y G ≠ 0} := (M.measurable_coe hG) (measurableSet_singleton 0).compl
  refine NullMeasurableSet.congr hG1.nullMeasurableSet ?_
  filter_upwards [hb] with y hy
  refine propext ⟨fun hne => ?_, fun hy0 => ?_⟩
  · by_contra hn
    refine hne (measure_eq_zero_iff_ae_notMem.2 (hy.mono fun x hx hxG => hn ?_))
    exact hx.1 ▸ hx.2.1 hxG
  · intro h0
    have h1 : ∀ᵐ x ∂M y, x ∈ G := hy.mono fun x hx => hx.2.2 (hx.1.symm ▸ hy0)
    obtain ⟨x, h2, h3⟩ := (h1.and (measure_eq_zero_iff_ae_notMem.1 h0)).exists
    exact h3 h2

/-- A field, an inner wall and an outer wall. -/
abbrev Triple := AuxiliaryField × (S10.Wall × S10.Wall)

/-- The triple of slot `n`. -/
def tri (n : ℕ) (y : Marked) : Triple := (y.1.1, (inn n y, y.2))

theorem measurable_tri (n : ℕ) : Measurable (tri n) :=
  measurable_fst.fst.prodMk ((measurable_inn n).prodMk measurable_snd)

/-- The product intensity. -/
def pairInt (K L : Kernel AuxiliaryField WallSystem) : Measure Triple :=
  auxiliaryLaw.compProd (countedKernel K ×ₖ countedKernel L)

theorem lintegral_counted (K : Kernel AuxiliaryField WallSystem) (J : AuxiliaryField)
    {g : S10.Wall → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ W, g W ∂countedKernel K J =
      ∑' n, ∫⁻ S in {S : WallSystem | (S n).isSome}, g (selectedWall S n) ∂K J := by
  unfold countedKernel
  rw [Kernel.sum_apply, lintegral_sum_measure]
  congr 1
  funext n
  rw [Kernel.map_apply _ (P203.measurable_selectedWall n), Kernel.restrict_apply,
    lintegral_map hg (P203.measurable_selectedWall n)]

theorem lintegral_mark {P : Measure PairSample} {F : Marked → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂outerMark P =
      ∑' m, ∫⁻ x in {x : PairSample | (x.2.2 m).isSome}, F (x, selectedWall x.2.2 m) ∂P := by
  unfold outerMark
  rw [lintegral_sum_measure]
  congr 1
  funext m
  rw [lintegral_map hF (measurable_mark m)]

/-- **The slots of the inner system fill the product intensity.** -/
theorem pairInt_eq (K L : Kernel AuxiliaryField WallSystem) [IsMarkovKernel K] [IsMarkovKernel L] :
    pairInt K L = Measure.sum fun n => ((pairMark K L).restrict {y | (y.1.2.1 n).isSome}).map (tri n) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hS : ∀ n, MeasurableSet {S : WallSystem | (S n).isSome} := P203.measurableSet_wallSlot
  rw [lintegral_sum_measure]
  have e1 : ∀ n, ∫⁻ y, F y ∂((pairMark K L).restrict {y | (y.1.2.1 n).isSome}).map (tri n) =
      ∑' m, ∫⁻ J, ∫⁻ S in {S : WallSystem | (S n).isSome}, ∫⁻ T in {T : WallSystem | (T m).isSome},
        F (J, (selectedWall S n, selectedWall T m)) ∂L J ∂K J ∂auxiliaryLaw := by
    intro n
    have hFn : Measurable fun y => F (tri n y) := hF.comp (measurable_tri n)
    rw [lintegral_map hF (measurable_tri n), ← lintegral_indicator (measurableSet_occ n)]
    unfold pairMark
    rw [lintegral_mark (hFn.indicator (measurableSet_occ n))]
    congr 1
    funext m
    have hms : MeasurableSet ({S : WallSystem | (S n).isSome} ×ˢ {T : WallSystem | (T m).isSome}) :=
      (hS n).prod (hS m)
    have hg : Measurable fun x : PairSample => F (x.1, (selectedWall x.2.1 n, selectedWall x.2.2 m)) :=
      hF.comp (measurable_fst.prodMk (((P203.measurable_selectedWall n).comp measurable_snd.fst).prodMk
        ((P203.measurable_selectedWall m).comp measurable_snd.snd)))
    have e2 : ∫⁻ x in {x : PairSample | (x.2.2 m).isSome},
        ({y : Marked | (y.1.2.1 n).isSome}.indicator fun y => F (tri n y)) (x, selectedWall x.2.2 m)
          ∂auxiliaryLaw.compProd (K ×ₖ L) =
        ∫⁻ x in univ ×ˢ ({S : WallSystem | (S n).isSome} ×ˢ {T : WallSystem | (T m).isSome}),
          F (x.1, (selectedWall x.2.1 n, selectedWall x.2.2 m)) ∂auxiliaryLaw.compProd (K ×ₖ L) := by
      rw [← lintegral_indicator (measurableSet_slot m), ← lintegral_indicator (MeasurableSet.univ.prod hms)]
      refine lintegral_congr fun x => ?_
      by_cases h1 : (x.2.2 m).isSome <;> by_cases h2 : (x.2.1 n).isSome <;>
        simp [indicator, h1, h2, tri, inn]
    rw [e2, Measure.setLIntegral_compProd hg MeasurableSet.univ hms, Measure.restrict_univ]
    refine lintegral_congr fun J => ?_
    have hgJ : Measurable fun q : WallSystem × WallSystem => F (J, (selectedWall q.1 n, selectedWall q.2 m)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    rw [Kernel.prod_apply, ← Measure.prod_restrict, lintegral_prod _ hgJ.aemeasurable]
  simp_rw [e1]
  have hin : ∀ n m, Measurable fun q : AuxiliaryField × WallSystem =>
      ∫⁻ T in {T : WallSystem | (T m).isSome}, F (q.1, (selectedWall q.2 n, selectedWall T m)) ∂L q.1 := by
    intro n m
    have h1 : Measurable fun q : (AuxiliaryField × WallSystem) × WallSystem =>
        F (q.1.1, (selectedWall q.1.2 n, selectedWall q.2 m)) :=
      hF.comp (measurable_fst.fst.prodMk (((P203.measurable_selectedWall n).comp measurable_fst.snd).prodMk
        ((P203.measurable_selectedWall m).comp measurable_snd)))
    have h2 := h1.lintegral_kernel_prod_right' (κ := (L.restrict (hS m)).comap Prod.fst measurable_fst)
    simpa only [Kernel.comap_apply, Kernel.restrict_apply] using h2
  have hout : ∀ n m, Measurable fun J => ∫⁻ S in {S : WallSystem | (S n).isSome},
      ∫⁻ T in {T : WallSystem | (T m).isSome}, F (J, (selectedWall S n, selectedWall T m)) ∂L J ∂K J := by
    intro n m
    have h2 := (hin n m).lintegral_kernel_prod_right' (κ := K.restrict (hS n))
    simpa only [Kernel.restrict_apply] using h2
  unfold pairInt
  rw [Measure.lintegral_compProd hF]
  have hsw := fun n => (lintegral_tsum (μ := auxiliaryLaw) fun m => (hout n m).aemeasurable).symm
  rw [tsum_congr hsw, ← lintegral_tsum fun n => (Measurable.tsum fun m => hout n m).aemeasurable]
  refine lintegral_congr fun J => ?_
  have hFJ : Measurable fun q : S10.Wall × S10.Wall => F (J, q) := hF.comp (measurable_const.prodMk measurable_id)
  rw [Kernel.prod_apply, lintegral_prod _ hFJ.aemeasurable, lintegral_counted K J hFJ.lintegral_prod_right']
  congr 1
  funext n
  have hsw2 := (lintegral_tsum (μ := (K J).restrict {S : WallSystem | (S n).isSome}) fun m =>
    ((hin n m).comp (measurable_prodMk_left (x := J))).aemeasurable).symm
  refine Eq.trans ?_ hsw2.symm
  refine lintegral_congr fun S => ?_
  exact lintegral_counted L J (hFJ.comp (measurable_const.prodMk measurable_id))

/-- Sample properties of all slots are properties of almost every triple. -/
theorem ae_pairInt {K L : Kernel AuxiliaryField WallSystem} [IsMarkovKernel K] [IsMarkovKernel L]
    [SigmaFinite (pairMark K L)] {A : Triple → Prop}
    (h : ∀ᵐ y ∂pairMark K L, ∀ n, (y.1.2.1 n).isSome → A (tri n y)) : ∀ᵐ x ∂pairInt K L, A x := by
  let := marked_standardBorel
  let := P204.wall_measurableEq
  have := marked_nonempty
  have := P206.auxiliary_standardBorel
  have := P206.wall_standardBorel
  rw [pairInt_eq, Measure.ae_sum_iff]
  intro n
  refine Lib.N22_1.ae_map_pred_source_sigmaFinite (measurable_tri n) ?_
  rw [ae_restrict_iff' (measurableSet_occ n)]
  exact h.mono fun y hy => hy n

end CriticalFK.P1306
