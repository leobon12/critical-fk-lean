import CriticalFK.P220LocalWalls
import CriticalFK.P1855Assemble
import CriticalFK.P1855Like
import CriticalFK.P1863

/-! P1855: two facts for almost every sample. `loopsNear_of`: equal fields in a window show the same loops there, for all pairs in one full set
(the proof of `P220.exists_reference_walls`, with the sample itself as copy 0). `SizesLocal_of`: charts of one region with one field ON THIS REGION. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1855
section Near
open S11 S10 P220

theorem seed_near (h : S10.P6_1_local) (U : Window) : ∃ f : LocalAuxiliaryField U → unitInterval → AuxiliaryField,
    ∀ᵐ w ∂(auxiliaryLaw.map (fun J : AuxiliaryField => (localField U J, J))).prod P220.seedLaw,
      ∀ p, SameLocalWalls (onSphere U) (walls p w.1.2) (walls p (f w.1.1 (w.2 0))) := by
  have hk : IsExteriorKernel U (exteriorKernel U) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  let : IsMarkovKernel (exteriorKernel U) := hk.1
  have hμ : IsProbabilityMeasure (auxiliaryLaw.map (localField U)) :=
    (Measure.isProbabilityMeasure_map_iff (P200.Aux.measurable_part U).aemeasurable).2 inferInstance
  have hb : StandardBorelSpace AuxiliaryField := by
    have := localAuxiliary_standardBorel ⊤
    infer_instance
  have hne : Nonempty AuxiliaryField := ⟨reduceField commonPeriod 0⟩
  set μ := auxiliaryLaw.map (localField U) with hμd
  set K := exteriorKernel U with hK
  obtain ⟨f, hf, hlaw⟩ := Kernel.exists_measurable_map_eq_unitInterval K
  have hu : Measurable (localField U) := P200.Aux.measurable_part U
  have hsnd : (μ.compProd K).map Prod.snd = auxiliaryLaw := by
    have hg : Measurable (fun J : AuxiliaryField => (localField U J, J)) := hu.prodMk measurable_id
    rw [← hk.2, Measure.map_map measurable_snd hg]
    exact Measure.map_id
  have hfib : ∀ᵐ z ∂μ.compProd K, localField U z.2 = z.1 := by
    let := localAuxiliary_standardBorel U
    rw [← hk.2]
    exact (ae_map_iff (hu.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hu.comp measurable_snd)
        measurable_fst)).mpr (Filter.Eventually.of_forall fun _ => rfl)
  let P := (μ.compProd K).prod seedLaw
  let J : ℕ → (LocalAuxiliaryField U × AuxiliaryField) × Seeds → AuxiliaryField :=
    fun n w => Nat.casesOn n w.1.2 (fun k => f w.1.1 (w.2 k))
  have hs (i : ℕ) : Measurable
      (fun w : (LocalAuxiliaryField U × AuxiliaryField) × Seeds => f w.1.1 (w.2 i)) :=
    hf.comp (measurable_fst.fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hJ (n : ℕ) : Measurable (J n) := by
    cases n with
    | zero => exact measurable_fst.snd
    | succ k => exact hs k
  have hx : Measurable
      (fun w : (LocalAuxiliaryField U × AuxiliaryField) × Seeds => w.1.1) := measurable_fst.fst
  have hswap : (μ.compProd (K.prod K)).map (fun z => (z.1, (z.2.2, z.2.1))) =
      μ.compProd (K.prod K) := by
    have hm : Measurable (fun z : LocalAuxiliaryField U × (AuxiliaryField × AuxiliaryField) =>
      (z.1, (z.2.2, z.2.1))) := measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
    ext S hS
    rw [Measure.map_apply hm hS, Measure.compProd_apply (hS.preimage hm),
      Measure.compProd_apply hS]
    apply lintegral_congr
    intro x
    rw [Kernel.prod_apply]
    conv_rhs => rw [← Measure.prod_swap,
      Measure.map_apply measurable_swap (hS.preimage measurable_prodMk_left)]
    rfl
  have hpair (m n : ℕ) (hmn : m ≠ n) :
      P.map (fun w => (w.1.1, (J m w, J n w))) = μ.compProd (K.prod K) := by
    cases m with
    | zero =>
      cases n with
      | zero => exact absurd rfl hmn
      | succ n => exact anchored_seed_law μ K hf hlaw n
    | succ m =>
      cases n with
      | zero =>
        rw [← hswap, ← anchored_seed_law μ K hf hlaw m, Measure.map_map
          (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
          (hx.prodMk (measurable_fst.snd.prodMk (hs m)))]
        rfl
      | succ n =>
        rw [← seeded_pair_law μ K hf hlaw (fun he : m = n => hmn (he ▸ rfl))]
        have hq : P.map (fun w => (w.1.1, w.2)) = μ.prod seedLaw := by
          have h1 := Measure.map_prod_map (μ.compProd K) seedLaw measurable_fst measurable_id
          rw [Measure.map_id] at h1
          have h2 : (μ.compProd K).map Prod.fst = μ := Measure.fst_compProd μ K
          rw [h2] at h1
          exact h1.symm
        have hg : Measurable (fun w : LocalAuxiliaryField U × Seeds =>
            (w.1, (f w.1 (w.2 m), f w.1 (w.2 n)))) := measurable_fst.prodMk
          ((hf.comp (measurable_fst.prodMk ((measurable_pi_apply m).comp measurable_snd))).prodMk
          (hf.comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))))
        rw [← hq, Measure.map_map hg (hx.prodMk measurable_snd)]
        rfl
  have hfst (n : ℕ) : P.map (fun w => (w.1.1, J n w)) = μ.compProd K := by
    have hm : Measurable (fun z : LocalAuxiliaryField U ×
      (AuxiliaryField × AuxiliaryField) => (z.1, z.2.1)) :=
      measurable_fst.prodMk measurable_snd.fst
    have h1 := congrArg (fun ν => ν.map (fun z : LocalAuxiliaryField U ×
      (AuxiliaryField × AuxiliaryField) => (z.1, z.2.1))) (hpair n (n+1) (by omega))
    simp only [Measure.map_map hm (hx.prodMk ((hJ n).prodMk (hJ (n+1))))] at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · ext S hS
      rw [Measure.map_apply hm hS, Measure.compProd_apply (hS.preimage hm),
        Measure.compProd_apply hS]
      apply lintegral_congr
      intro x
      have he : Prod.mk x ⁻¹' ((fun z : LocalAuxiliaryField U ×
          (AuxiliaryField × AuxiliaryField) => (z.1, z.2.1)) ⁻¹' S) =
          (Prod.mk x ⁻¹' S) ×ˢ univ := by ext y; simp
      rw [he, Kernel.prod_apply, Measure.prod_prod, measure_univ, mul_one]
  have hext : CountableExtensions P U J := by
    refine ⟨fun n => ⟨hJ n, ?_⟩, fun m n hmn => ?_⟩
    · rw [← hsnd, ← hfst n, Measure.map_map measurable_snd (hx.prodMk (hJ n))]
      rfl
    · rw [← hpair m n hmn]
      apply Measure.map_congr
      have h2 := hfib
      rw [← hfst m] at h2
      filter_upwards [ae_of_ae_map (hx.prodMk (hJ m)).aemeasurable h2] with w hw
      rw [hw]
  have hl := h _ P inferInstance U J hext
  refine ⟨f, ?_⟩
  rw [hk.2]
  filter_upwards [hl] with w hw p
  exact hw 0 1 p

/-- The samples whose walls near U are those of the copy built from their field in U, for almost every seed. -/
def seedSet (U : Window) (f : LocalAuxiliaryField U → unitInterval → AuxiliaryField) : Set AuxiliaryField :=
  {J | ∀ᵐ u ∂P220.seedLaw, ∀ p, SameLocalWalls (onSphere U) (walls p J) (walls p (f (localField U J) (u 0)))}

theorem seedSet_pair {U : Window} {f : LocalAuxiliaryField U → unitInterval → AuxiliaryField} {J J' : AuxiliaryField} (h1 : J ∈ seedSet U f)
    (h2 : J' ∈ seedSet U f) (e : localField U J = localField U J') (p : Bool) : SameLocalWalls (onSphere U) (walls p J) (walls p J') := by
  unfold seedSet at h1 h2
  rw [mem_ofPred_eq] at h1 h2
  rw [e] at h1
  obtain ⟨u,h5,h6⟩ := (h1.and h2).exists
  exact sameLocalWalls_trans (h5 p) (sameLocalWalls_symm (h6 p))

theorem seedSet_ae {U : Window} {f : LocalAuxiliaryField U → unitInterval → AuxiliaryField}
    (h : ∀ᵐ w ∂(auxiliaryLaw.map (fun J : AuxiliaryField => (localField U J, J))).prod P220.seedLaw,
      ∀ p, SameLocalWalls (onSphere U) (walls p w.1.2) (walls p (f w.1.1 (w.2 0)))) : ∀ᵐ J ∂auxiliaryLaw, J ∈ seedSet U f := by
  have hg : Measurable (fun J : AuxiliaryField => (localField U J, J)) := (P200.Aux.measurable_part U).prodMk measurable_id
  have h4 : ∀ᵐ x ∂(auxiliaryLaw.map (fun J : AuxiliaryField => (localField U J, J))), ∀ᵐ u ∂P220.seedLaw,
    ∀ p, SameLocalWalls (onSphere U) (walls p x.2) (walls p (f x.1 (u 0))) := Measure.ae_ae_of_ae_prod h
  exact ae_of_ae_map hg.aemeasurable h4

theorem pairs_near (h : S10.P6_1_local) (U : Window) : ∃ G : Set AuxiliaryField, (∀ᵐ J ∂auxiliaryLaw, J ∈ G) ∧
    ∀ J ∈ G, ∀ J' ∈ G, localField U J = localField U J' → ∀ p, SameLocalWalls (onSphere U) (walls p J) (walls p J') := by
  obtain ⟨f, h3⟩ := seed_near h U
  exact ⟨seedSet U f, seedSet_ae h3, fun _ h1 _ h2 e p => seedSet_pair h1 h2 e p⟩

end Near
section
open I01 K13 P1832 S10

theorem loopsNear_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    (hx : IsSurface .free x) : LoopsNear (inputLaw x) := fun U => by
  obtain ⟨G,h1,h2⟩ := pairs_near h6.2.2.1 U
  refine ⟨{X | X.2.1 ∈ G},P1761.painted_aux hC h6.1 hx h1,fun X hX X1 hX1 e => h2 _ hX _ hX1 (congrArg Prod.snd e) false⟩

open P1863 in
/-- The automorphism between two charts of one region, from the field on this region. -/
theorem exists_move' {r r' : Tour} {n n' : ℕ} (h : GoodCharts r) (h' : GoodCharts r')
    (e : restrictField (onRegion (region r n)) (realField r.1) = restrictField (onRegion (region r n)) (realField r'.1)) (hc : SameCaller r r' n n') :
    ∃ A : S04.DiskAut, (∀ z ∈ Metric.closedBall (0 : ℂ) 1, (quantum r'.2.1 n').embed z = (quantum r.2.1 n).embed (S04.autMap A z)) ∧
      (rim r.2.1 n = (rim r'.2.1 n').map (S04.autMap A)) ∧
      (((quantum r.2.1 n).disk.2.1 : Measure ℂ) = ((quantum r'.2.1 n').disk.2.1 : Measure ℂ).map (S04.autMap A)) := by
  obtain ⟨m, m', hR, -⟩ := hc
  have v := h.charts n m
  have v' := h'.charts n' m'
  have f := P231.fits_slot v
  have f' := P231.fits_slot v'
  have hD : (S11.slotCaller depth (alone r.2.1).1 0 n).node.domain = (S11.slotCaller depth (alone r'.2.1).1 0 n').node.domain := by
    have hR' : ((alone r.2.1).1.quantum 0 n).embed '' IGBlueprint.D = ((alone r'.2.1).1.quantum 0 n').embed '' IGBlueprint.D := hR
    refine SetLike.coe_injective (Set.ext fun z => ?_)
    exact (f.mem_iff (z := z)).symm.trans ((by rw [hR'] : _ ↔ _).trans (f'.mem_iff (z := z)))
  have hW : (S11.slotCaller depth (alone r.2.1).1 0 n).node.domain ≤ onRegion (region r n) := by
    intro z hz
    refine interior_maximal (fun w hw => ?_) (S11.slotCaller depth (alone r.2.1).1 0 n).node.domain.isOpen hz
    exact (f.mem_iff (z := w)).2 hw
  rw [← hD] at f'
  obtain ⟨A, hA⟩ := P231.exists_relative f' f
  have hL : restrictField (S11.slotCaller depth (alone r.2.1).1 0 n).node.domain ((alone r'.2.1).1.liouville 0) =
      restrictField (S11.slotCaller depth (alone r.2.1).1 0 n).node.domain ((alone r.2.1).1.liouville 0) := by
    show restrictField _ r'.2.1.1.2.1 = restrictField _ r.2.1.1.2.1
    rw [h.real, h'.real, ← P207.restrictField_trans hW le_top, ← P207.restrictField_trans hW le_top, e]
  have hf : S05.unitField 2 (quantum r'.2.1 n').disk = MoT.chg 2 dWin (S04.autMap A) (S05.unitField 2 (quantum r.2.1 n).disk) := by
    have := P231.reading_eq f f' hA 2 le_top le_top (c := 0) (by rw [P231.Q_two]; exact v.2.2) (by rw [P231.Q_two]; exact v'.2.2)
      (by rw [IGBlueprint.Lib.N25_2Pin.shift_zero, hL])
    rwa [IGBlueprint.Lib.N25_2Pin.shift_zero] at this
  have g := h.disks n m
  have g' := h'.disks n' m'
  exact ⟨A, fun z hz => hA.2.2 z hz, g.intr.boundary g'.intr hf, (P475.fine_move g.fine g'.read hf).2⟩

open P1863 in
theorem sized_of {r r' : Tour} {n n' : ℕ} (h : GoodCharts r) (h' : GoodCharts r')
    (e : restrictField (onRegion (region r n)) (realField r.1) = restrictField (onRegion (region r n)) (realField r'.1)) (hc : SameCaller r r' n n') :
    Sized r r' n n' := by
  obtain ⟨A, hA, hr, ha⟩ := exists_move' h h' e hc
  have hν : rim r'.2.1 n' S04.boundaryCircleᶜ = 0 := (h'.disks n' hc.2.1).rim.1
  have hm := P88.measurable_autMap A
  have hmass : rim r.2.1 n univ = rim r'.2.1 n' univ := by rw [hr, Measure.map_apply hm .univ, preimage_univ]
  have hp : 0 < rim r'.2.1 n' univ ∧ rim r'.2.1 n' univ < ⊤ := ⟨(h'.disks n' hc.2.1).pos,measure_lt_top ((quantum r'.2.1 n').disk.2.2 : Measure ℂ) _⟩
  refine ⟨⟨fun x y x' y' hx hy => ?_, fun B B' hB hB' hE => ?_⟩,hmass,S04.autMap A,hm,?_,?_⟩
  · rw [P1863.point_move h hc.1 hA hx, P1863.point_move h hc.1 hA hy, arc_val, arc_val, arc_move hr hν hx.2.1 hy.2.1]
  · have hb : ∀ {C : Set ℂ}, C ⊆ Metric.ball 0 1 → C ⊆ Metric.closedBall 0 1 := fun h => h.trans Metric.ball_subset_closedBall
    have e1 : B = S04.autMap A '' B' := by
      have : (quantum r.2.1 n).embed '' B = (quantum r.2.1 n).embed '' (S04.autMap A '' B') := by
        rw [hE, image_image]
        exact image_congr fun z hz => hA z (hb hB' hz)
      refine (embed_inj h hc.1).image_eq_image_iff (hb hB) ?_ |>.1 this
      rintro _ ⟨z, hz, rfl⟩
      exact aut_closed A (hb hB' hz)
    rw [e1]
    refine area_move ha ?_ hB'
    rw [(h'.disks n' hc.2.1).fine.2]
    have := P99.chaos_off (S05.unitField 2 (quantum r'.2.1 n').disk)
    rwa [show points dWin = Metric.ball (0 : ℂ) 1 from IGBlueprint.Lib.N21_1Pair.points_diskWin] at this
  · unfold S11.seedLaw S11.lengthSampling
    rw [hmass, ite_eq_left hp, ite_eq_left hp, Measure.map_smul, ← hr]
    exact hm.aemeasurable
  · have h1 : ∀ᵐ x ∂S11.seedLaw 0 (rim r'.2.1 n'), x ∈ S04.boundaryCircle := by
      unfold S11.seedLaw S11.lengthSampling
      rw [ite_eq_left hp]
      exact Measure.ae_smul_measure (ae_iff.2 hν) _
    exact h1.mono fun x hx => ⟨P88.autMap_circle A hx,hx,(hA x (P1863.circle_closed hx)).symm⟩

/-- **Local sizes.** -/
theorem SizesLocal_of (h5 : CriticalFK.S44.P5_3) (hl : CriticalFK.S44.Q13_loops) (hm : CriticalFK.S44.Q13_meet) (hd : CriticalFK.S44.Q13_dense)
    (hc : CriticalFK.S44.Q17_clock) : SizesLocal := by
  intro Λ q hΛ _ hq
  have h1 : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n k, Met r.2.1 n → P1863.Fair (P1863.seen r.2.1 n k) := ae_all_iff.2 fun n => ae_all_iff.2 fun k => by
    obtain ⟨Y, -, hY⟩ := P1863.exists_version hq n k (P1863.ae_fair h5 hl hm hd hc)
    exact hY.mono fun r h m => (h m).2
  refine ⟨{r | P1863.GoodCharts r},?_,fun r hr r' hr' n n' h e => sized_of hr hr' e h⟩
  filter_upwards [hq.shown, h1] with r a b using P1863.GoodTour.charts ⟨a, b⟩

end
end CriticalFK.P1855
#print axioms CriticalFK.P1855.loopsNear_of
#print axioms CriticalFK.P1855.SizesLocal_of
