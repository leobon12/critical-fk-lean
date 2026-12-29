import CriticalFK.P1207Out
import CriticalFK.P1207Cond
import CriticalFK.P205Palm
import CriticalFK.P206SideFullKernel

/-! Proof of the corrected `Gap3`: one experiment for every pair of windows,
on the ORIGINAL pair sample. The predicate `A` is never assumed measurable. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1207
open S10 P801 P1018 P1065

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel

theorem lifts_shift {J : AuxiliaryField} {h k : PlaneField} (hh : IsRealLift J h)
    (hk : IsRealLift J k) : ∃ m : ℤ, k = shift h ((m : ℝ) * commonPeriod) :=
  Lib.N21_2.reduce_eq_iff.1 (Eq.trans hh hk.symm)

def unit : PlaneTest := Classical.choose P205.exists_unit
theorem mass_unit : mass unit = 1 := Classical.choose_spec P205.exists_unit

theorem shift_unit (h : PlaneField) (c : ℝ) : shift h c unit = h unit + c := by
  rw [Lib.N21_2.shift_apply, mass_unit, mul_one]

def shiftNumber (h k : PlaneField) : ℤ := round ((h unit - k unit) / commonPeriod)

theorem shiftNumber_spec {J : AuxiliaryField} {h k : PlaneField} (hh : IsRealLift J h)
    (hk : IsRealLift J k) : h = shift k ((shiftNumber h k : ℝ) * commonPeriod) := by
  obtain ⟨m, hm⟩ := lifts_shift hk hh
  have h1 : (h unit - k unit) / commonPeriod = m := by
    rw [hm, shift_unit, add_sub_cancel_left, mul_div_cancel_right₀ _ commonPeriod_pos.ne']
  rw [shiftNumber, h1, round_intCast]
  exact hm

theorem measurable_test (φ : PlaneTest) : Measurable fun h : PlaneField => h φ :=
  LQGMetric.measurable_distOn_apply φ

theorem measurable_cis : Measurable cis := by
  have : Continuous cis := by unfold cis; fun_prop
  exact this.measurable

theorem measurable_char {X : Type} [MeasurableSpace X] {g : X → PlaneField} {O : X → Window}
    (hg : Measurable g) (hO : Measurable O) (φ : PlaneTest) :
    Measurable fun x => charGaussian (g x φ) (greenCov (points (O x)) φ φ) := by
  have hc : Continuous fun x : ℝ × ℝ => charGaussian x.1 x.2 := by
    unfold charGaussian; fun_prop
  exact hc.measurable.comp (((measurable_test φ).comp hg).prodMk
    ((Lib.N25_4Fin.measurable_gc φ).comp hO))

section Pairing
variable {ρ σ : Measure WallSample} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
  {s t : Side}

/-- The experiment of two halves. -/
def overlap (H : Half ρ s) (H' : Half σ t) : Overlap where
  Ω := Pair
  K := fun y => H.K (fstS y)
  K' := fun y => H'.K (sndS y)
  system := fun y => y.2.1
  wall := fun y => H.wall (fstS y)
  side := s
  other := fun y => H'.cut H'.wall defaultWall (sndS y)
  oside := t
  shifts := fun y => shiftNumber (H.K (fstS y)) (H'.K (sndS y))
  heights := fun y => H.κ (fstS y)
  G := sndS ⁻¹' H'.B
  base := H.𝓑.comap fstS
  child := H.𝓒.comap fstS
  baseMean := fun y => H.gB (fstS y)
  childMean := fun y => H.gC (fstS y)
  childOpen := fun y => H.OC (fstS y)

theorem ae_cond_of {μ : Measure Pair} {B : Set Pair} (hB : MeasurableSet B) {p : Pair → Prop}
    (h : ∀ᵐ y ∂μ, y ∈ B → p y) : ∀ᵐ y ∂ProbabilityTheory.cond μ B, p y :=
  Measure.ae_smul_measure ((ae_restrict_iff' hB).2 h) _

theorem ae_of_cond {μ : Measure Pair} [IsProbabilityMeasure μ] {B : Set Pair}
    (hB : MeasurableSet B) {p : Pair → Prop}
    (h : ∀ᵐ y ∂ProbabilityTheory.cond μ B, p y) : ∀ᵐ y ∂μ, y ∈ B → p y :=
  (ae_restrict_iff' hB).1 ((Measure.ae_ennreal_smul_measure_iff
    (ENNReal.inv_ne_zero.2 (measure_ne_top μ B))).1 h)

theorem integral_cond {μ : Measure Pair} {B E : Set Pair} (hE : MeasurableSet E) (f : Pair → ℂ) :
    ∫ y in E, f y ∂ProbabilityTheory.cond μ B = ((μ B)⁻¹).toReal • ∫ y in E ∩ B, f y ∂μ := by
  unfold ProbabilityTheory.cond
  rw [Measure.restrict_smul, Measure.restrict_restrict hE, integral_smul_measure]

theorem integral_read {π : Pair → WallSample} (hπ : Measurable π) {τ : Measure WallSample}
    (hl : (fullPair ρ σ).map π = τ) {E : Set WallSample} (hE : MeasurableSet E)
    {f : WallSample → ℂ} (hf : Measurable f) :
    ∫ y in π ⁻¹' E, f (π y) ∂fullPair ρ σ = ∫ x in E, f x ∂τ := by
  rw [← hl, setIntegral_map hE hf.aestronglyMeasurable hπ.aemeasurable]

theorem base_record (h : ρ.map Prod.fst = auxiliaryLaw) (H : Half ρ s)
    (𝔊 : Unit → MeasurableSpace WallSample) (h𝒢 : 𝔊 () ≤ Prod.instMeasurableSpace)
    (hB : MeasurableSet[𝔊 ()] H.B) {g : WallSample → PlaneField} {O : WallSample → Window}
    (hg : Measurable[𝔊 ()] g) (hO : Measurable[𝔊 ()] O)
    (hc : ∀ E, MeasurableSet[𝔊 ()] E → E ⊆ H.B → ∀ φ : PlaneTest,
      (∫ x in E, cis (H.K x φ) ∂ρ) =
        ∫ x in E, charGaussian (g x φ) (greenCov (points (O x)) φ φ) ∂ρ) :
    FullRecord ((𝔊 ()).comap fstS) (ProbabilityTheory.cond (fullPair ρ σ) (fstS ⁻¹' H.B)) ⊤
      (fun y => H.K (fstS y)) (fun y => g (fstS y)) (fun y => O (fstS y)) where
  le := (MeasurableSpace.comap_mono h𝒢).trans measurable_fstS.comap_le
  hm := H.mK.comp measurable_fstS
  gm := hg.comp (comap_measurable _)
  om := hO.comp (comap_measurable _)
  sub := ae_of_all _ fun _ => le_top
  cond := by
    rintro _ ⟨E, hE, rfl⟩ φ
    have hl := fullPair_fst (σ := σ) h
    have hEB : MeasurableSet[𝔊 ()] (E ∩ H.B) := @MeasurableSet.inter _ (𝔊 ()) _ _ hE hB
    rw [integral_cond (measurable_fstS (h𝒢 _ hE)), integral_cond (measurable_fstS (h𝒢 _ hE)),
      ← preimage_inter]
    congr 1
    rw [integral_read measurable_fstS hl (h𝒢 _ hEB)
        (f := fun x => cis (H.K x φ)) (measurable_cis.comp ((measurable_test φ).comp H.mK)),
      integral_read measurable_fstS hl (h𝒢 _ hEB)
        (f := fun x => charGaussian (g x φ) (greenCov (points (O x)) φ φ))
        (measurable_char (hg.mono h𝒢 le_rfl) (hO.mono h𝒢 le_rfl) φ)]
    exact hc _ hEB inter_subset_right φ

theorem sndS_surjective : Function.Surjective sndS := fun x => ⟨(x.1, (x.2, x.2)), rfl⟩

theorem other_record (h : σ.map Prod.fst = auxiliaryLaw) (H : Half σ t) :
    FullRecordOn (H.out.comap sndS) (fullPair ρ σ) ⊤ (sndS ⁻¹' H.B)
      (fun y => H.K (sndS y)) (fun y => H.cut H.gB 0 (sndS y))
      (fun y => sideWindow (H.cut H.wall defaultWall (sndS y)) t) where
  le := (MeasurableSpace.comap_mono H.out_le).trans measurable_sndS.comap_le
  hm := H.mK.comp measurable_sndS
  gm := (H.mcut H.mgB 0).comp (comap_measurable _)
  om := (P206.measurable_sideWindow t).comp
    ((H.mcut H.mwall defaultWall).comp (comap_measurable _))
  success := ⟨_, H.mB_out, rfl⟩
  sub := ae_of_all _ fun _ _ => le_top
  cond := by
    rintro _ ⟨E, hE, rfl⟩ hsub φ
    have hs : E ⊆ H.B := fun x hx => by
      obtain ⟨y, rfl⟩ := sndS_surjective x
      exact hsub hx
    have hl := fullPair_snd (ρ := ρ) h
    have hEm := H.out_le _ hE
    rw [integral_read measurable_sndS hl hEm
        (f := fun x => cis (H.K x φ)) (measurable_cis.comp ((measurable_test φ).comp H.mK)),
      integral_read measurable_sndS hl hEm
        (f := fun x => charGaussian (H.cut H.gB 0 x φ)
          (greenCov (points (sideWindow (H.cut H.wall defaultWall x) t)) φ φ))
        (measurable_char ((H.mcut H.mgB 0).mono H.out_le le_rfl)
          ((P206.measurable_sideWindow t).comp ((H.mcut H.mwall defaultWall).mono H.out_le le_rfl)) φ),
      H.condB E (H.out_success hE hs) hs φ]
    refine setIntegral_congr_fun hEm fun x hx => ?_
    simp only [Half.cut, if_pos (hs hx)]

theorem overlap_isOverlap {a b : ST3.Sphere} (hρ : RootLaw a ρ) (hσ : RootLaw b σ)
    (H : Half ρ s) (H' : Half σ t) (h0 : fullPair ρ σ (fstS ⁻¹' H.B) ≠ 0) :
    IsOverlap (overlap H H') (ProbabilityTheory.cond (fullPair ρ σ) (fstS ⁻¹' H.B)) := by
  have hBm : MeasurableSet (fstS ⁻¹' H.B) := measurable_fstS (H.leB _ H.mB)
  have r1 : ∀ {p : WallSample → Prop}, (∀ᵐ x ∂ρ, p x) → ∀ᵐ y ∂fullPair ρ σ, p (fstS y) :=
    fun hp => ae_of_ae_map measurable_fstS.aemeasurable (by rwa [fullPair_fst hρ.field])
  have r2 : ∀ {p : WallSample → Prop}, (∀ᵐ x ∂σ, p x) → ∀ᵐ y ∂fullPair ρ σ, p (sndS y) :=
    fun hp => ae_of_ae_map measurable_sndS.aemeasurable (by rwa [fullPair_snd hσ.field])
  have hlift : ∀ y : Pair, H.K (fstS y) = shift (H'.K (sndS y))
      ((shiftNumber (H.K (fstS y)) (H'.K (sndS y)) : ℝ) * commonPeriod) :=
    fun y => shiftNumber_spec (H.lift (fstS y)) (H'.lift (sndS y))
  have hred : (fun y : Pair => reduceField commonPeriod (H.K (fstS y))) = Prod.fst :=
    funext fun y => H.lift (fstS y)
  have hP : IsProbabilityMeasure (ProbabilityTheory.cond (fullPair ρ σ) (fstS ⁻¹' H.B)) :=
    ProbabilityTheory.cond_isProbabilityMeasure h0
  refine ⟨?_, ae_of_all _ hlift, ?_, fullPair ρ σ, fstS ⁻¹' H.B, fullPair_probability, ⟨_, H.mB, rfl⟩,
    rfl, ?_, ae_of_all _ hlift, H'.out.comap sndS, fun y => H'.cut H'.gB 0 (sndS y), ?_, ?_,
    other_record hσ.field H', ?_, ?_, ?_⟩
  · exact {
      probability := hP
      measurable_system := measurable_snd.fst
      measurable_heights := H.mκ.comp measurable_fstS
      measurable_wall := H.mwall.comp (comap_measurable _)
      base_le := MeasurableSpace.comap_mono H.le
      base_generated := @MeasurableSpace.CountablyGenerated.comap _ _ H.𝓑 H.genB _
      child_generated := @MeasurableSpace.CountablyGenerated.comap _ _ H.𝓒 H.genC _
      valid := ae_cond_of hBm ((r1 hρ.valid).mono fun y hy hB => ⟨hy, H.occurs _ hB⟩)
      full_base := base_record hρ.field H (fun _ => H.𝓑) H.leB H.mB H.mgB
        ((P206.measurable_sideWindow s).comp H.mwall) H.condB
      full_child := base_record hρ.field H (fun _ => H.𝓒) H.leC (H.le _ H.mB) H.mgC H.mOC H.condC
      mean := ae_cond_of hBm (r1 H.mean)
      layer := ae_cond_of hBm ((r1 H.layer).mono fun y hy hB => by
        obtain ⟨h1, h2, h3⟩ := hy hB
        refine ⟨h1, ?_, h3⟩
        show volume (points (sideWindow (H.wall (fstS y)) s) \ points (H.OC (fstS y))) = 0
        rw [h1]
        exact h2) }
  · have h1 : Measurable fun y : Pair => (H.K (fstS y) unit - H'.K (sndS y) unit) / commonPeriod :=
      (((measurable_test unit).comp (H.mK.comp measurable_fstS)).sub
        ((measurable_test unit).comp (H'.mK.comp measurable_sndS))).div_const _
    show Measurable fun y : Pair =>
      round ((H.K (fstS y) unit - H'.K (sndS y) unit) / commonPeriod)
    simp only [round_eq]
    exact (h1.add_const (1 / 2)).floor
  · show (fullPair ρ σ).map (fun y : Pair => reduceField commonPeriod (H.K (fstS y))) = _
    rw [hred, fullPair_field]
  · exact @MeasurableSpace.CountablyGenerated.comap _ _ H'.out H'.out_generated _
  · exact (H'.mcut H'.mwall defaultWall).comp (comap_measurable _)
  · exact H'.mrest.comp (comap_measurable _)
  · filter_upwards [r2 hσ.valid, r2 H'.mean] with y hv hm hG
    have hG' : sndS y ∈ H'.B := hG
    have e1 : (overlap H H').other y = H'.wall (sndS y) := if_pos hG'
    have e2 : H'.cut H'.gB 0 (sndS y) = H'.gB (sndS y) := if_pos hG'
    rw [e1, e2]
    refine ⟨(hv.1 _ (H'.occurs _ hG')).1, fun φ hφ => (hm hG' φ ?_).1⟩
    unfold Overlap.V at hφ
    rwa [e1] at hφ
  · show LQGMetric.CondIndepEv (MeasurableSpace.comap
      (fun y : Pair => reduceField commonPeriod (H.K (fstS y))) inferInstance) _ _ _
    rw [hred]
    refine fullPair_condIndep.mono (sup_le (MeasurableSpace.comap_mono H.leC) ?_)
      (sup_le (MeasurableSpace.comap_mono H'.out_le) ?_)
    · exact (H.mK.comp (comap_measurable fstS)).comap_le
    · exact (H'.mK.comp (comap_measurable sndS)).comap_le

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] in
/-- The configuration of the experiment is the prescribed one, in every lift. -/
theorem overlap_config {H : Half ρ s} {H' : Half σ t} {y : Pair} {h : PlaneField} {c e : ℝ}
    (hv : ValidSystem false y.2.1) (hv' : ValidSystem false y.2.2)
    (hB : fstS y ∈ H.B) (hB' : sndS y ∈ H'.B)
    (ht : ∀ c : ℝ, AngularTrace (H.K (fstS y)) (sideChart (H.wall (fstS y)) s) c →
      c = (H.wall (fstS y)).datum s)
    (ht' : ∀ c : ℝ, AngularTrace (H'.K (sndS y)) (sideChart (H'.wall (sndS y)) t) c →
      c = (H'.wall (sndS y)).datum t)
    (hh : IsRealLift y.1 h) (hc : AngularTrace h (sideChart (H.wall (fstS y)) s) c)
    (he : AngularTrace h (sideChart (H'.wall (sndS y)) t) e) :
    (overlap H H').config y =
      ⟨y.2.1, H.wall (fstS y), s, H'.wall (sndS y), t, e - c⟩ := by
  have e1 : (overlap H H').other y = H'.wall (sndS y) := if_pos hB'
  have hW := (hv.1 _ (H.occurs _ hB)).1
  have hV := (hv'.1 _ (H'.occurs _ hB')).1
  obtain ⟨m, hm⟩ := lifts_shift hh (H.lift (fstS y))
  obtain ⟨n, hn⟩ := lifts_shift hh (H'.lift (sndS y))
  have h1 := ht _ (hm ▸ P205.trace_shift (P205.sideChart_spec hW s).1 hc _)
  have h2 := ht' _ (hn ▸ P205.trace_shift (P205.sideChart_spec hV t).1 he _)
  have h3 := congrArg (fun k : PlaneField => k unit)
    (shiftNumber_spec (H.lift (fstS y)) (H'.lift (sndS y)))
  have h4 : H.K (fstS y) unit = h unit + m * commonPeriod := by rw [hm, shift_unit]
  have h5 : H'.K (sndS y) unit = h unit + n * commonPeriod := by rw [hn, shift_unit]
  simp only [shift_unit] at h3
  have hg : (overlap H H').gap y = e - c := by
    show ((overlap H H').other y).datum t +
      (shiftNumber (H.K (fstS y)) (H'.K (sndS y)) : ℝ) * commonPeriod -
        (H.wall (fstS y)).datum s = e - c
    rw [e1, ← h1, ← h2]
    linarith
  unfold Overlap.config
  rw [hg, e1]
  rfl
end Pairing

instance side_countable : Countable Side :=
  Function.Surjective.countable (f := fun b : Bool => if b then Side.left else Side.right)
    fun s => by cases s; exacts [⟨true, rfl⟩, ⟨false, rfl⟩]

/-- The corrected statement. -/
theorem Gap3_corrected : Gap3 := by
  intro a b ρ σ _ _ hρ hσ
  choose H hH using fun s => exists_half hρ s
  choose H' hH' using fun t => exists_half hσ t
  let I := (Side × (ℕ × ℕ × ℕ)) × (Side × (ℕ × ℕ × ℕ))
  let B : I → Set Pair := fun i => fstS ⁻¹' (H i.1.1 i.1.2).B
  have hB : ∀ i, MeasurableSet (B i) := fun i =>
    measurable_fstS ((H i.1.1 i.1.2).leB _ (H i.1.1 i.1.2).mB)
  refine ⟨{i : I // fullPair ρ σ (B i) ≠ 0}, inferInstance,
    fun i => overlap (H i.1.1.1 i.1.1.2) (H' i.1.2.1 i.1.2.2),
    fun i => ProbabilityTheory.cond (fullPair ρ σ) (B i.1),
    fun i => overlap_isOverlap hρ hσ _ _ i.2, fun A hA => ?_⟩
  have r1 : ∀ {p : WallSample → Prop}, (∀ᵐ x ∂ρ, p x) → ∀ᵐ y ∂fullPair ρ σ, p (fstS y) :=
    fun hp => ae_of_ae_map measurable_fstS.aemeasurable (by rwa [fullPair_fst hρ.field])
  have r2 : ∀ {p : WallSample → Prop}, (∀ᵐ x ∂σ, p x) → ∀ᵐ y ∂fullPair ρ σ, p (sndS y) :=
    fun hp => ae_of_ae_map measurable_sndS.aemeasurable (by rwa [fullPair_snd hσ.field])
  have hgood : ∀ᵐ y ∂fullPair ρ σ, ∀ i : I, y ∈ B i → sndS y ∈ (H' i.2.1 i.2.2).B →
      A ((overlap (H i.1.1 i.1.2) (H' i.2.1 i.2.2)).config y) := by
    refine ae_all_iff.2 fun i => ?_
    by_cases h0 : fullPair ρ σ (B i) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy h using (hy h).elim
    · exact ae_of_cond (hB i) (hA ⟨i, h0⟩)
  filter_upwards [hgood, r1 hρ.valid, r2 hσ.valid, r1 (ae_all_iff.2 hH), r2 (ae_all_iff.2 hH'),
    r1 (ae_all_iff.2 fun s => ae_all_iff.2 fun i => (H s i).trace),
    r2 (ae_all_iff.2 fun t => ae_all_iff.2 fun i => (H' t i).trace)]
    with y hy hv hv' h1 h2 ht ht' W V s t h c e hW hV ha hb hh hc he
  obtain ⟨i, hi, rfl⟩ := h1 s W hW ha
  obtain ⟨j, hj, rfl⟩ := h2 t V hV hb
  have h3 := hy ((s, i), (t, j)) hi hj
  rwa [overlap_config hv hv' hi hj (ht s i hi) (ht' t j hj) hh hc he] at h3

#print axioms Gap3_corrected

end CriticalFK.P1207
