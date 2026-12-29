import CriticalFK.P1587Glue
import CriticalFK.P1587Size
import CriticalFK.P1587Schedule
import CriticalFK.P867Plan
import CriticalFK.P551Stability

/-! P1587: at almost every sample every disk around K is shown by a chart with positive mass of marks. The schedule
comes from `sched_exists`; the code is constant from some size on by the two halves of `P551`; it is independent
outside of a null set by the two facts of `P867`. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1587
open I01 P865 P872 P873

variable {Ω : Type} [MeasurableSpace Ω]

/-- Marks of an admissible mosaic are separate in the sense of P867. -/
theorem separate_of_shape {q : MosaicRequests} {m : MosaicMarks} (h : marksHaveShape q m) :
    P867.MarksSeparate q m := by
  have ht : ∀ a : MosaicRequest, P867.times a = a.times := fun a => by cases a <;> rfl
  have hx : ∀ k a, P867.markAxis k a = markAxis k a := fun k a => by cases a <;> rfl
  intro i j a b ha hb lo hi lo' hi' k h1 h2
  rw [ht] at h1 h2
  rw [hx, hx]
  exact h.2.2 i j a b ha hb lo hi lo' hi' k h1 h2

/-- The facts which hold at almost every pair of a sample and marks. -/
structure Usual (x : RawSurfaceData Ω) (L : BlockLimits Ω) (z : Ω × MosaicMarks) : Prop where
  keys : ∀ h, eventuallyAdmissible x.primary z.1 h z.2 →
    ∃ k, ∀ᶠ j in atTop, chartMarkKeys (x.primary.finite j z.1) h = k
  types : ∀ h groups, eventuallyAdmissible x.primary z.1 h z.2 → ∃ t, ∀ᶠ j in atTop,
    P551.boundaryType (finiteChartCode (x.primary.finite j z.1) (x.primary.scale j) h z.2 groups) = t
  independent : ∀ c, (P867.Rows c ∧ P867.NoTwins c) → ∀ bound, z ∈ stableChartEvent x.primary c bound → c.Independent
  entries : ∀ (c : FiniteChartCode) (i : ℕ) (n n' : S12.Address) (i₀ : ℕ), Sched (P865.reqs c) i n n' i₀ →
    c.rows = [[.terminal i]] → c.groups = [[i]] → c.Independent → ∀ (bound : ℕ), z ∈ stableChartEvent x.primary c bound →
      ∀ (b : Fin c.blocks) a v, Follow x.primary z.1 n a → Follow x.primary z.1 n' a.dropLast →
        (x.primary.limit z.1).tree a = .inr v → v.2.1 = true → P598.sourceOf v ≠ 0 →
          entryData c b (L.cut c z) = diskEntry (surfaceInput x z.1) a

theorem usual_ae (k0 : P551.MarkKeysStable) (k1 : P551.BoundaryTypesStable) (k2 : P867.Gap2) (k3 : P867.Gap3)
    (g1 : P599.Gap1) (g2 : P599.Gap2) (hC : I01.ChartCutBorel) (hB : I01.BlockReadoutBorel)
    {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
    (hb : IsSurfaceBlocks .free x T F L) : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, Usual x L z := by
  have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hb.1
  have hN : P867.Null (fun c => P867.Rows c ∧ P867.NoTwins c) x.primary := by
    refine P867.null_of _ x.primary (k2 Ω x.primary (.inl hp.1) hp.2)
      (fun c hc => k3 Ω x.primary (.inl hp.1) hp.2 c hc.1) fun c _ bound h0 => absurd ?_ h0
    refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro z ⟨h1,h2⟩
    obtain ⟨j,hj⟩ := (show ∀ᶠ j in atTop, z ∈ finiteChartEvent x.primary c bound j from h1).exists
    exact h2 (separate_of_shape hj.1.1)
  have h1 := ae_all_iff.2 (k0 Ω x.primary (.inl hp.1) hp.2)
  have h2 := ae_all_iff.2 fun h => ae_all_iff.2 (k1 Ω x.primary (.inl hp.1) hp.2 h)
  have h3 : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, ∀ c bound,
      (P867.Rows c ∧ P867.NoTwins c) → z ∈ stableChartEvent x.primary c bound → c.Independent := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun bound => ?_
    by_cases hc : (P867.Rows c ∧ P867.NoTwins c) ∧ ¬ c.Independent
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hN c hc.1 hc.2 bound)] with z hz _ h
      exact absurd h hz
    · exact .of_forall fun z h _ => by by_contra hn; exact hc ⟨h,hn⟩
  have h4 : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw,
      ∀ (c : FiniteChartCode) (i : ℕ) (n n' : S12.Address) (i₀ : ℕ), Sched (P865.reqs c) i n n' i₀ →
        c.rows = [[.terminal i]] → c.groups = [[i]] → c.Independent → ∀ b : Fin c.blocks,
          z ∈ ⋃ bound, stableChartEvent x.primary c bound →
          ∀ a v, Follow x.primary z.1 n a → Follow x.primary z.1 n' a.dropLast →
          (x.primary.limit z.1).tree a = .inr v → v.2.1 = true → P598.sourceOf v ≠ 0 →
            entryData c b (L.cut c z) = diskEntry (surfaceInput x z.1) a := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun i => ae_all_iff.2 fun n => ae_all_iff.2 fun n' =>
      ae_all_iff.2 fun i₀ => ?_
    by_cases hc : Sched (P865.reqs c) i n n' i₀ ∧ c.rows = [[.terminal i]] ∧ c.groups = [[i]] ∧ c.Independent
    swap
    · exact .of_forall fun z h h' hg h'' => absurd ⟨h,h',hg,h''⟩ hc
    have hm : NullMeasurableSet (⋃ bound, stableChartEvent x.primary c bound)
        (x.primary.law.prod mosaicMarkLaw) :=
      NullMeasurableSet.iUnion fun bound => (hb.2.2.2.2.2.1.2.2 c bound).1
    have := ae_all_iff.2 fun b => (ae_restrict_iff'₀ hm).1 (entries_eq g1 g2 hC hB hb hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 b)
    filter_upwards [this] with z hz _ _ _ _ b hs
    exact hz b hs
  filter_upwards [h1,h2,h3,h4] with z h1 h2 h3 h4
  refine ⟨h1,fun h groups ha => ?_,fun c hc bound => h3 c bound hc,
    fun c i n n' i₀ hS hr hg hI bound hz b => h4 c i n n' i₀ hS hr hg hI b (mem_iUnion.2 ⟨bound,hz⟩)⟩
  rcases h2 h groups with h | h
  · exact h.2
  · obtain ⟨j,h5,h6⟩ := (h.and ha).exists
    exact absurd h6 h5

/-- **The colour of the disk is the colour of its name in the mosaic** (K45): the signs of the callers above it are those of the limit tree. -/
theorem blue_follow {x : RawSurfaceData Ω} {ω : Ω}
    (hl : ∀ a, Tendsto (fun j => finitePrimary (x.primary.finite j ω) (x.primary.scale j)
      (pairAreaUnit (x.primary.scale j)) a) atTop (𝓝 ((x.primary.limit ω).tree a)))
    {a n : S12.Address} (hF : Follow x.primary ω n a) : addressBlue n = P598.blueAt (surfaceInput x ω) a := by
  -- signs of all callers above a, from some size on
  have key : ∀ e, ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) e = some d →
      d.positive = P598.posAt (surfaceInput x ω) e := by
    intro e
    cases he : (x.primary.limit ω).tree e with
    | inr v =>
      refine (signs_ev he (hl e)).mono fun j hj d hd => (hj d hd).1.trans ?_
      unfold P598.posAt P598.nodeAt
      rw [show (surfaceInput x ω).1 e = .inr v from he]; rfl
    | inl u =>
      have h1 := hl e
      rw [he] at h1
      filter_upwards [h1.eventually (isOpen_range_inl.mem_nhds ⟨u,rfl⟩)] with j ⟨w,hw⟩ d hd
      simp [finitePrimary, hd] at hw
  have hall : ∀ᶠ j in atTop, ∀ k ∈ Finset.range (a.length+1), ∀ d, finiteCaller (x.primary.finite j ω) (a.take k) = some d →
      d.positive = P598.posAt (surfaceInput x ω) (a.take k) := (Finset.eventually_all _).2 fun k _ => key _
  obtain ⟨j,⟨d,h1,h2⟩,h3⟩ := (hF.and hall).exists
  have h3' : ∀ e, e <+: a → ∀ d, finiteCaller (x.primary.finite j ω) e = some d → d.positive = P598.posAt (surfaceInput x ω) e := by
    intro e he
    have := h3 e.length (Finset.mem_range.2 (Nat.lt_succ_of_le he.length_le))
    rwa [← List.prefix_iff_eq_take.1 he] at this
  rw [← P595.mosaic_blue h2]
  unfold finiteCaller at h1 h3'
  obtain ⟨pair,hp,h1⟩ := Option.bind_eq_some_iff.1 h1
  have hb : pair.1.blue = true ∧ pair.2.blue = false := by
    have hp' := hp
    unfold embeddedCut at hp'
    obtain ⟨q,_,hp'⟩ := Option.bind_eq_some_iff.1 hp'
    split_ifs at hp'
    cases hp'
    exact ⟨rfl,rfl⟩
  match a, h1, h3' with
  | [], h1, _ => cases h1; exact hb.1
  | 0 :: l, h1, h3' =>
    rw [P598.descend_blue (x.primary.finite j ω).2.1 (surfaceInput x ω) l [0] _ _ h1 fun e _ he d' hd' =>
      h3' (0 :: e) (by simpa using he) d' (by rw [hp]; exact hd')]
    simp only [freshCaller, hb.2]
    rfl
  | (i+1) :: l, h1, h3' =>
    have h1' := h1
    dsimp only at h1'
    rw [descendCaller] at h1'
    obtain ⟨c',hc',h1'⟩ := Option.bind_eq_some_iff.1 h1'
    have g1 := h3' [i+1] (by simp) c' (by
      rw [hp]; change descendCaller _ _ [i] = _; rw [descendCaller, hc']; rfl)
    rw [P598.descend_blue (x.primary.finite j ω).2.1 (surfaceInput x ω) l [i+1] c' _ h1' fun e _ he d' hd' =>
      h3' ((i+1) :: e) (by simpa using he) d' (by
        rw [hp]; change descendCaller _ _ (i :: e) = _; rw [descendCaller, hc']; exact hd'),
      P598.children_blue _ _ c' (List.mem_of_getElem? hc'), g1]
    simp only [freshCaller, hb.1]
    rfl

/-- One sample and marks: a disk chart. -/
theorem shows {x : RawSurfaceData Ω} {L : BlockLimits Ω} {ω : Ω} {m : MosaicMarks} (hU : Usual x L (ω,m))
    (hc : ∀ a, spatialUpperLimit (fun j => finitePrimaryCell x.primary ω j a) = rawCore (surfaceInput x ω) a)
    (hl : ∀ a, Tendsto (fun j => finitePrimary (x.primary.finite j ω) (x.primary.scale j)
      (pairAreaUnit (x.primary.scale j)) a) atTop (𝓝 ((x.primary.limit ω).tree a)))
    {K : Set ℂ} (hK : IsCompact K) {U : Window} {a : S12.Address} (hD : P1432.DiskAround K U (surfaceInput x ω) a)
    (hout : Disjoint (interior (rawCore (surfaceInput x ω) a))
      (spatialUpperLimit fun j => x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a))
    {h i : ℕ} {n n' : S12.Address} {i₀ : ℕ} (hS : Sched (mosaicRequests h) i n n' i₀)
    (ha : eventuallyAdmissible x.primary ω h m) (hF : Follow x.primary ω n a)
    (hF' : Follow x.primary ω n' a.dropLast)
    (hfl : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t q q', dist (x.primary.placement ω j (ST1.flagInclusion _ t q))
      (x.primary.placement ω j (ST1.flagInclusion _ t q')) < ε) :
    ∃ q, IsDisk (P598.blueAt (surfaceInput x ω) a) q ∧ ShowsDisk x L K U ω a q m := by
  obtain ⟨-,-,v,hv,hpos,-,hsrc,hin,hroom⟩ := hD
  have hv' : (x.primary.limit ω).tree a = .inr v := by
    unfold P598.nodeAt at hv
    change (match (x.primary.limit ω).tree a with | .inl _ => none | .inr p => some p) = some v at hv
    cases h : (x.primary.limit ω).tree a with
    | inl u => simp [h] at hv
    | inr w => simp only [h, Option.some.injEq] at hv; rw [hv]
  obtain ⟨k,hk⟩ := hU.keys h ha
  obtain ⟨t,ht⟩ := hU.types h [[i]] ha
  obtain ⟨j₀,hj1,hj2⟩ := (hk.and ht).exists
  set c := finiteChartCode (x.primary.finite j₀ ω) (x.primary.scale j₀) h m [[i]] with hcdef
  have hS' : Sched (P865.reqs c) i n n' i₀ := hS
  have hr : c.rows = [[.terminal i]] := code_rows hS.terminal
  have hg : c.groups = [[i]] := rfl
  have hst : (ω,m) ∈ stableChartEvent x.primary c m.2.sum := by
    change ∀ᶠ j in atTop, _
    filter_upwards [hk,ht,ha] with j h1 h2 h3
    exact ⟨⟨h3.1,fun i hi => List.le_sum_of_mem hi⟩,h3,
      P551.code_eq_of_parts (h1.trans hj1.symm) (h2.trans hj2.symm)⟩
  have hI : c.Independent := hU.independent c (rows_ok hS' hr) _ hst
  have hb : 0 < c.blocks := by change 0 < c.rows.length; rw [hr]; exact one_pos
  let b : Fin c.blocks := ⟨0,hb⟩
  have hsign : ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d → d.positive = true :=
    (signs_ev hv' (hl a)).mono fun j hj d hd => (hj d hd).1.trans hpos
  have hpl := places_eq hc hr hg hS'.terminal hF hsign b m
  refine ⟨⟨c,b⟩,blue_follow hl hF ▸ isDisk hS' hr hg hI (hst.exists.elim fun j hj => ⟨_,_,_,hj.2⟩) b,⟨⟨separable hS' hr hg hI,⟨_,hst⟩,?_⟩,reservoir hS' hg,?_⟩,?_,hpl⟩
  · exact protects hK hout hroom hr hg hfl hS' hF b m ha
  · rw [hpl]; exact places_inside hc hin
  · exact hU.entries c i n n' i₀ hS' hr hg hI _ hst b a v hF hF' hv' hpos hsrc

theorem disksShown (h1 : LimitCells) (h2 : OutsideStaysOut)
    (k0 : P551.MarkKeysStable) (k1 : P551.BoundaryTypesStable) (k2 : P867.Gap2) (k3 : P867.Gap3)
    (g1 : P599.Gap1) (g2 : P599.Gap2) (hC : I01.ChartCutBorel) (hB : I01.BlockReadoutBorel)
    {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
    (hb : IsSurfaceBlocks .free x T F L) {K : Set ℂ} (hK : IsCompact K) (U : Window) : DisksShown x L K U := by
  have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hb.1
  have := P599.marks_sfinite
  have hlab := hp.1.2.2.2.2.2.2.2.1
  filter_upwards [Measure.ae_ae_of_ae_prod (usual_ae k0 k1 k2 k3 g1 g2 hC hB hb), core_subset hp.1,
    h1 Ω x hb.1, h2 Ω x hb.1, sched_exists hp, hlab, hp.1.2.2.2.2.2.2.1] with ω hU hc1 hc2 hout hsch hlab hflag a hD
  obtain ⟨ha,ha',v,hv,hpos,hper,-⟩ := id hD
  have hv' : (x.primary.limit ω).tree a = .inr v := by
    unfold P598.nodeAt at hv
    change (match (x.primary.limit ω).tree a with | .inl _ => none | .inr p => some p) = some v at hv
    cases h : (x.primary.limit ω).tree a with
    | inl u => simp [h] at hv
    | inr w => simp only [h, Option.some.injEq] at hv; rw [hv]
  have hper' : 0 < (x.primary.limit ω).perimeter a := by
    have : (x.primary.limit ω).perimeter a = P598.perimOf v := by
      simp only [P598.perimOf, P598.sideOf]
      simp [PrimaryLimit.perimeter, PrimaryLimit.node, hv']
    rw [this]; exact hper
  obtain ⟨h,i,n,n',i₀,l,hS,hadm,hF,hF'⟩ := hsch a ha ha' v hv' hpos hper'
  by_contra hn
  push Not at hn
  have h0 : mosaicMarkLaw (⋃ q : LocalChartType, {m | IsDisk (P598.blueAt (surfaceInput x ω) a) q ∧ ShowsDisk x L K U ω a q m}) = 0 := by
    refine measure_iUnion_null fun q => ?_
    by_cases hq : IsDisk (P598.blueAt (surfaceInput x ω) a) q
    · exact measure_mono_null (fun m hm => hm.2) (hn q hq)
    · exact measure_mono_null (fun m hm => hq hm.1) measure_empty
  refine (P874.mark_support l).2.1.ne' ?_
  refine measure_mono_null_ae ?_ h0
  filter_upwards [hU] with m hm hml
  obtain ⟨q,hq,hq'⟩ := shows hm (fun a => (hc2 a).antisymm (hc1 a)) (fun a => (hlab a).2.2.2) hK hD
    (hout a v ha ha' hv' hpos hper') hS (hadm m hml) hF hF'
    fun ε hε => hflag.2 ε hε
  exact mem_iUnion.2 ⟨q,hq,hq'⟩

end CriticalFK.P1587
#print axioms CriticalFK.P1587.blue_follow
#print axioms CriticalFK.P1587.disksShown
