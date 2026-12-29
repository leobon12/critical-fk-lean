import CriticalFK.P493RandomFill
import CriticalFK.P493Subsequence
import CriticalFK.P493AreaScale

/-! Identify the exterior area by sampling an area-convergent independent child. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P493
open S48

theorem forget_right_noise_law {X A B : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure X) (ν : Measure A)
    (ρ : Measure B) [SFinite μ] [SFinite ν] [IsProbabilityMeasure ρ] :
    (μ.prod (ν.prod ρ)).map (fun z => (z.1, z.2.1)) = μ.prod ν := by
  have h := Measure.map_prod_map μ (ν.prod ρ) measurable_id measurable_fst
  simpa only [Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul,
    Prod.map_def, id_eq] using h.symm

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]

theorem open_outside_area_subseq (hD : DiskTheorem) (hA : StepArea)
    {O : OpenStep Ω} {T : TreeSpace Ω} (hT : IsDiskTree T)
    {d : ℕ} {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ}
    (hO : O.Valid T d pick k) (hk : Tendsto k atTop atTop)
    (N : ℕ → O.Out → ℕ) (s a : O.Out → ℝ)
    (hv : ∀ᵐ o ∂O.law, ∀ n C, C.1.1 = O.per n o →
      (O.fill n o C).1.1 = k n ∧
      S03.diskVolume (O.fill n o C).1.2 = N n o + S03.diskVolume C.1.2)
    (hs : ∀ᵐ o ∂O.law, 0 < s o ∧
      Tendsto (fun n => (O.per n o : ℝ) / k n) atTop (𝓝 (s o)))
    (ha : ∀ᵐ z ∂O.law.prod T.law,
      (T.disk (O.tree z.1 z.2)).totalArea = a z.1 + s z.1 ^ 2 * (T.disk z.2).totalArea) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ o ∂O.law,
      Tendsto (fun n => (N (r n) o : ℝ) * areaUnit (k (r n))) atTop (𝓝 (a o)) := by
  haveI := hT.1
  haveI := hO.1
  haveI := hO.2.1
  let ν := T.law.prod (volume : Measure I)
  let μ := O.law.prod ν
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  obtain ⟨H, hH, hHlaw, hHlim⟩ := area_sampler hD hT
  let C : ℕ → O.Out × (Ω × I) → FDisk := fun n z => H (O.per n z.1) z.2.1 z.2.2
  have hC (n : ℕ) : Measurable (C n) :=
    measurable_nat_choice (O.per n) (fun p => Function.uncurry (H p)) (hO.2.2.1 n) hH
  have hper : ∀ᵐ z ∂μ, ∀ n, (C n z).1.1 = O.per n z.1 := by
    have hh : ∀ᵐ u ∂ν, ∀ p, (H p u.1 u.2).1.1 = p := by
      apply ae_all_iff.mpr
      intro p
      have hq : Measure.QuasiMeasurePreserving (Function.uncurry (H p)) ν (finiteLaw p) :=
        ⟨hH p, by change ν.map (Function.uncurry (H p)) ≪ finiteLaw p; rw [hHlaw p]⟩
      exact hq.ae (finiteLaw_perimeter p)
    exact (Measure.quasiMeasurePreserving_snd.ae hh).mono fun z hz n => hz _
  have hcLim : TendstoInMeasure μ (fun n z => finiteArea (C n z)) atTop
      (fun z => (T.disk z.2.1).totalArea) := by
    apply random_index_inMeasure O.law ν O.per hO.2.2.1
      (hs.mono fun o ho => positive_ratio_diverges hk ho.2 ho.1)
      (fun p u => finiteArea (H p u.1 u.2)) (fun u => (T.disk u.1).totalArea)
      (fun p => measurable_finiteArea.comp (hH p))
      (measurable_totalArea.comp (hT.2.1.comp measurable_fst))
    rw [tendstoInMeasure_iff_dist]
    simpa only [Real.dist_eq] using hHlim
  obtain ⟨r, hr, hcLim⟩ := hcLim.exists_seq_tendsto_ae
  let π : O.Out × (Ω × I) → O.Out × Ω := fun z => (z.1, z.2.1)
  have hπ : Measurable π := measurable_fst.prodMk measurable_snd.fst
  have hπlaw : μ.map π = O.law.prod T.law :=
    forget_right_noise_law O.law T.law volume
  have hπq : Measure.QuasiMeasurePreserving π μ (O.law.prod T.law) :=
    ⟨hπ, by rw [hπlaw]⟩
  let y := fun z : O.Out × (Ω × I) => O.tree z.1 z.2.1
  have hy : Measurable y := hO.2.2.2.2.1.comp hπ
  have hylaw : μ.map y = T.law := by
    have he := congrArg (Measure.map (Function.uncurry O.tree)) hπlaw
    rw [Measure.map_map hO.2.2.2.2.1 hπ, hO.2.2.2.2.2.2.1] at he
    exact he
  let x : ℕ → O.Out × (Ω × I) → FDisk := fun n z => O.fill n z.1 (C n z)
  have hx (n : ℕ) : Measurable (x n) :=
    (hO.2.2.2.1 n).comp (measurable_fst.prodMk (hC n))
  have hxlaw (n : ℕ) : μ.map (x n) = finiteLaw (k n) :=
    open_random_finite_law hO ν (fun p => Function.uncurry (H p)) hH hHlaw n
  have hlevel : ∀ᵐ z ∂μ, ∀ C' : ℕ → FDisk, (∀ n, (C' n).1.1 = O.per n z.1) →
      ∃ L : LevelData, (∀ n, L.x n = O.fill n z.1 (C' n)) ∧ Level T (y z) L ∧
        LateSmall T (y z) L ∧ ∀ j, (T.piece (y z) j).isSome →
          if pick (T.path (y z)) = some j then
            T.shift j (y z) = z.2.1 ∧ ∀ᶠ n in atTop, L.child j n = C' n
          else ∀ ε > 0, ∀ᶠ n in atTop, Near T d ε (L.child j n) (T.shift j (y z)) := by
    exact hπq.ae hO.2.2.2.2.2.2.2
  have hlevels : ∀ᵐ z ∂μ, ∃ L : LevelData, L.x = (fun n => x (r n) z) ∧
      Level T (y z) L ∧ ∀ j, (T.piece (y z) j).isSome →
        Tendsto (fun n => finiteArea (L.child j n)) atTop
          (𝓝 (T.disk (T.shift j (y z))).totalArea) := by
    filter_upwards [hlevel, hper, hcLim] with z hz hp hc
    obtain ⟨L, hLx, hL, -, hkids⟩ := hz (fun n => C n z) hp
    refine ⟨L.sub r, funext fun n => hLx (r n), level_sub hL hr.tendsto_atTop, ?_⟩
    intro j hj
    have hh := hkids j hj
    split_ifs at hh with he
    · rw [hh.1]
      apply hc.congr'
      filter_upwards [hr.tendsto_atTop.eventually hh.2] with n hn
      exact congrArg finiteArea hn.symm
    · exact (near_area_tendsto hh).comp hr.tendsto_atTop
  obtain ⟨q, hq, hpLim⟩ := stepArea_on hA μ hT (fun n => x (r n)) y
    (fun n => hx (r n)) hy (hk.comp hr.tendsto_atTop) (fun n => hxlaw (r n)) hylaw hlevels
  refine ⟨r ∘ q, hr.comp hq, ?_⟩
  have ha' : ∀ᵐ z ∂μ,
      (T.disk (y z)).totalArea = a z.1 + s z.1 ^ 2 * (T.disk z.2.1).totalArea := by
    exact hπq.ae ha
  have hall : ∀ᵐ z ∂μ,
      Tendsto (fun n => (N (r (q n)) z.1 : ℝ) * areaUnit (k (r (q n)))) atTop (𝓝 (a z.1)) := by
    filter_upwards [hpLim, hcLim, hper, ha', Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_fst.ae hv] with z hp hc hper ha hs hv
    rw [ha] at hp
    apply exterior_area_tendsto (x := fun n => x (r (q n)) z)
      (C := fun n => C (r (q n)) z) (hk.comp (hr.comp hq).tendsto_atTop) hs.1
      (fun n => (hv _ _ (hper _)).1) (fun n => (hv _ _ (hper _)).2)
    · simpa only [hper, Function.comp_def] using hs.2.comp (hr.comp hq).tendsto_atTop
    · exact hp
    · exact hc.comp hq.tendsto_atTop
  exact (Measure.ae_ae_of_ae_prod hall).mono fun o ho => ho.exists.choose_spec

#print axioms open_outside_area_subseq
end CriticalFK.P493
