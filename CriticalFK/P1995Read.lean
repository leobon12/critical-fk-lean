import CriticalFK.P1995Defs
import CriticalFK.P1994Borel
import CriticalFK.P1639Cells
import CriticalFK.P1625Defs

/-! P1995: tools of the assembly. The pairs of points with twin charts are a Borel set (`charts_measurable`); the pieces of the block read only the marks of the block (`block_piece`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1995
open I01 P701 P1621 P1622 P598 P1998

/-- Closed sets are read from their places. -/
theorem places_inj {A B : Set ST1.Sphere} (hA : IsClosed A) (hB : IsClosed B) (h : P591.placesOf A = P591.placesOf B) : A = B := by
  have key : ∀ {A B : Set ST1.Sphere}, IsClosed B → P591.placesOf A = P591.placesOf B → A ⊆ B := by
    intro A B hB h p hp
    by_contra hn
    obtain ⟨i,h1,h2⟩ := P1625.ballUnion_basis hB.isOpen_compl hn
    have h3 := congrFun h i
    simp only [P591.placesOf, decide_eq_decide] at h3
    obtain ⟨w,h4,h5⟩ := h3.1 ⟨p,hp,h1⟩
    exact h2 h5 h4
  exact (key hB h).antisymm (key hA h.symm)

theorem limit_closed (A : ℕ → Set ST1.Sphere) : IsClosed (spatialUpperLimit A) := isClosed_iInter fun _ => isClosed_closure

section Borel
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {κ κ' : SurfaceKind} {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}

theorem whole_places (hx : IsSurface κ x) (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) : Measurable fun p : Ω × MosaicMarks => P591.placesOf (wholePiece x c b p k) := by
  obtain ⟨hf,hs,hc⟩ := P886.surface_borel κ x hx
  have e : (fun p : Ω × MosaicMarks => P591.placesOf (wholePiece x c b p k)) = fun p => P591.gaugeRead .marks ((x.sphere p.1).1,
      P591.placesOf (spatialUpperLimit fun j => x.primary.placement p.1 j '' ((blockPiece c b (x.primary.finite j p.1) (x.primary.scale j) p.2 k).map (·.cell)).getD ∅)) := by
    funext p
    unfold wholePiece
    rw [P591.gaugePlacement_image, P591.gaugeRead_eq]
  rw [e]
  refine (P591.gaugeRead_measurable .marks).comp ((measurable_fst.comp (hs.comp measurable_fst)).prodMk (P1994.places_measurable fun j _ C hC => ?_))
  unfold blockPiece
  cases (c.groups.getD b.val [])[k]? with
  | none => simp
  | some i =>
    convert P536.cell_hits x.primary j c.key.requests (hf j) (hc j).1 i C hC using 4 with p
    unfold retainedCell mosaicPieceAt
    dsimp only [Option.bind_eq_bind, Option.bind_some]
    cases (finiteMosaicPieces (x.primary.finite j p.1) (x.primary.scale j) c.key.requests p.2)[i]? with
    | none => simp
    | some q => rfl

/-- **Pairs of twin charts are a Borel set.** -/
theorem charts_measurable (R : LocalChartType → LocalChartType → Prop) (hx : IsSurface κ x) (hy : IsSurface κ' y) {z a : ℂ} (ha : a ≠ 0) {K : Set ℂ} (hK : IsCompact K) (W : Window)
    (e e' : LocalChartType) : MeasurableSet {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) | ChartsBy R x y z a K W e e' q} := by
  have h1 := P1994.good_measurable hx .marks (K := (fun w : ℂ => z + a * w) '' K) (hK.image (by fun_prop)) (points (seen z a W)) e
  have h2 := P1994.good_measurable hy .marks hK (points W) e'
  have h3 : ∀ k, MeasurableSet {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) | wholePiece y e'.1 e'.2 q.2 k = affineSphere z a ⁻¹' wholePiece x e.1 e.2 q.1 k} := fun k => by
    obtain ⟨B,hB⟩ := P1625.affine_homeo z ha
    have m1 : Measurable fun q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) => P591.placesOf (wholePiece y e'.1 e'.2 q.2 k) := (whole_places hy e'.1 e'.2 k).comp measurable_snd
    have m2 : Measurable fun q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) => P591.placesOf (affineSphere z a ⁻¹' wholePiece x e.1 e.2 q.1 k) := by
      refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
      have m3 : Measurable fun q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) => P591.placesOf (wholePiece x e.1 e.2 q.1 k) := (whole_places hx e.1 e.2 k).comp measurable_fst
      have : (fun q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) => P591.placesOf (affineSphere z a ⁻¹' wholePiece x e.1 e.2 q.1 k) i) ⁻¹' {true} =
          ⋃ i', {q | ballUnion i' ⊆ affineSphere z a '' ballUnion i} ∩ {q | P591.placesOf (wholePiece x e.1 e.2 q.1 k) i' = true} := by
        ext q
        simp only [mem_preimage, mem_singleton_iff, P591.placesOf, decide_eq_true_eq, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact P1625.meets_moved z ha _ i
      rw [this]
      exact .iUnion fun i' => (MeasurableSet.const _).inter (((measurable_pi_apply i').comp m3) (measurableSet_singleton true))
    convert measurableSet_eq_fun m1 m2 using 1
    ext q
    refine ⟨fun h => congrArg _ h,fun h => places_inj (limit_closed _) ?_ h⟩
    rw [← hB]; exact (limit_closed _).preimage B.continuous
  have : {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) | ChartsBy R x y z a K W e e' q} = (Prod.fst ⁻¹' {p | Good .marks x ((fun w : ℂ => z + a * w) '' K) (points (seen z a W)) e p}) ∩
      ((Prod.snd ⁻¹' {p | Good .marks y K (points W) e' p}) ∩ ({q | R e e'} ∩ ⋂ k, {q | wholePiece y e'.1 e'.2 q.2 k = affineSphere z a ⁻¹' wholePiece x e.1 e.2 q.1 k})) := by
    ext q; simp only [ChartsBy, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [this]
  exact (measurable_fst h1).inter ((measurable_snd h2).inter ((MeasurableSet.const _).inter (.iInter h3)))
end Borel

/-! The marks which a piece reads. -/

theorem step_congr (x : PalmSample) (P : ℝ) (q : MosaicRequests) {m m' : MosaicMarks} (h2 : m.2 = m'.2) (a : S12.Address) {t : MosaicTime} (ht : mosaicTime m t = mosaicTime m' t) :
    requestStep x P q m a t = requestStep x P q m' a t := by
  have hd : ∀ i, designatedStep x P q m a i = designatedStep x P q m' a i := fun i => by unfold designatedStep; rw [h2]
  cases t <;> simp only [requestStep, hd, ht]

theorem piece_congr (x : PalmSample) (P : ℝ) (q : MosaicRequests) {m m' : MosaicMarks} (h2 : m.2 = m'.2) (i : ℕ) {r : MosaicRequest} (ht : ∀ t ∈ r.times, mosaicTime m t = mosaicTime m' t) :
    readMosaicPiece x P q m i r = readMosaicPiece x P q m' i r := by
  cases r with
  | fresh a => rfl
  | sweep a t u =>
    have e1 := step_congr x P q h2 a (ht t (by simp [MosaicRequest.times]))
    have e2 := step_congr x P q h2 a (ht u (by simp [MosaicRequest.times]))
    simp only [readMosaicPiece, MosaicRequest.address, e1, e2]
  | terminal a t =>
    have e1 := step_congr x P q h2 a (ht t (by simp [MosaicRequest.times]))
    simp only [readMosaicPiece, MosaicRequest.address, e1]
  | bridge a ε => simp only [readMosaicPiece, h2]
  | face a ε => simp only [readMosaicPiece, h2]
  | chunk a ε t u =>
    have e1 := ht t (by simp [MosaicRequest.times])
    have e2 := ht u (by simp [MosaicRequest.times])
    simp only [readMosaicPiece, h2, e1, e2]
  | central t u =>
    have e1 := ht t (by simp [MosaicRequest.times])
    have e2 := ht u (by simp [MosaicRequest.times])
    simp only [readMosaicPiece, e1, e2]

theorem same_marks {r r' : MosaicRequest} (h : SameRequest r r') {lo hi : ℚ} {k : ℕ} (hk : MosaicTime.mark lo hi k ∈ r'.times) : ∃ lo' hi', MosaicTime.mark lo' hi' k ∈ r.times := by
  have key : ∀ {s s' : MosaicTime}, SameTime s s' → MosaicTime.mark lo hi k = s' → ∃ lo' hi', s = .mark lo' hi' k := by
    rintro s s' h rfl
    cases s <;> simp only [SameTime] at h
    subst h; exact ⟨_,_,rfl⟩
  cases r <;> cases r' <;> simp only [SameRequest] at h <;> simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  case terminal.terminal => obtain ⟨u,v,e⟩ := key h hk; exact ⟨u,v,e.symm⟩
  all_goals
    rcases hk with hk | hk
    · obtain ⟨u,v,e⟩ := key h.1 hk; exact ⟨u,v,.inl e.symm⟩
    · obtain ⟨u,v,e⟩ := key h.2 hk; exact ⟨u,v,.inr e.symm⟩

/-- A piece of the block does not read the seeds outside of the marks of the block. -/
theorem block_piece {Ω' : Type} [MeasurableSpace Ω'] (y : RawSurfaceData Ω') {e : LocalChartType} {h' : ℕ} (hf : SameForm (mosaicRequests e.1.key.requests) (mosaicRequests h')) (ω' : Ω') (l' : List ℕ)
    (w₀ w : Seeds) {i : ℕ} (hi : i ∈ e.1.groups.getD e.2.val []) : pieceAt y h' (mixed e ω' l' w₀ w) i = pieceAt y h' (ω',(w₀,l')) i := by
  unfold pieceAt mixed
  congr 1; funext j
  suffices h : (finiteMosaicPieces (y.primary.finite j ω') (y.primary.scale j) h' (mix (blockMarks e) w₀ w,l'))[i]? =
      (finiteMosaicPieces (y.primary.finite j ω') (y.primary.scale j) h' (w₀,l'))[i]? by dsimp only; rw [h]
  unfold finiteMosaicPieces
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_zipIdx]
  cases hq : (mosaicRequests h')[i]? with
  | none => rfl
  | some r' =>
    simp only [Option.map_some, zero_add]
    refine congrArg some (piece_congr (m := (mix (blockMarks e) w₀ w,l')) (m' := (w₀,l')) _ _ _ rfl _ fun t ht => ?_)
    cases t with
    | mark lo up k =>
      have hl : i < (mosaicRequests e.1.key.requests).length := by rw [← hf.length]; exact (List.getElem?_eq_some_iff.1 hq).1
      obtain ⟨lo',hi',hk⟩ := same_marks (hf.form i _ _ (List.getElem?_eq_getElem hl) hq).1 ht
      have : k ∈ blockMarks e := ⟨i,hi,_,List.getElem?_eq_getElem hl,lo',hi',hk⟩
      simp only [mosaicTime, mix, this, and_true, ite_true]
    | _ => rfl

/-- Whole pieces of a block are pieces of the list. -/
theorem whole_piece {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (p : Ω × MosaicMarks) (k : ℕ) :
    wholePiece x c b p k = (((c.groups.getD b.val [])[k]?).map (pieceAt x c.key.requests p)).getD ∅ := by
  unfold wholePiece blockPiece
  cases (c.groups.getD b.val [])[k]? with
  | none =>
    simp only [spatialUpperLimit, Option.bind_eq_bind, Option.bind_none, Option.map_none, Option.getD_none, image_empty, iUnion_empty, closure_empty]
    exact iInter_const ∅
  | some i => rfl

/-! Seeds near a point of the open cube have positive mass. -/

theorem near_pos {w₀ : Seeds} (h : ∀ key, w₀ key ∈ Ioo (0 : ℝ) 1) {V : Set Seeds} (hV : V ∈ 𝓝 w₀) : seedsLaw V ≠ 0 := by
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨I,t,ht,hI⟩ := hV
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  refine fun h0 => ?_
  have h1 := measure_mono_null hI h0
  unfold seedsLaw at h1
  have h2 : ∀ i, ∃ O, IsOpen O ∧ w₀ i ∈ O ∧ O ⊆ t i ∩ Ioo 0 1 := fun i => by
    obtain ⟨O,o1,o2,o3⟩ := mem_nhds_iff.1 (Filter.inter_mem (ht i) (isOpen_Ioo.mem_nhds (h i)))
    exact ⟨O,o2,o3,o1⟩
  choose O o1 o2 o3 using h2
  have h3 := measure_mono_null (pi_mono fun i _ => (o3 i).trans inter_subset_left : (I : Set SeedKey).pi O ⊆ (I : Set SeedKey).pi t) h1
  rw [Measure.infinitePi_pi _ fun i _ => (o1 i).measurableSet, Finset.prod_eq_zero_iff] at h3
  obtain ⟨i,-,hi⟩ := h3
  unfold seedLaw at hi
  rw [Measure.restrict_eq_self _ ((o3 i).trans (inter_subset_right.trans Ioo_subset_Ico_self))] at hi
  exact (o1 i).measure_pos volume ⟨_,o2 i⟩ |>.ne' hi

/-- Null sets of a product with two inner factors. -/
theorem triple_null {R A B : Type} [MeasurableSpace R] [MeasurableSpace A] [MeasurableSpace B] {μ : Measure R} {ν : Measure A} {π : Measure B} [SFinite ν] [SFinite π]
    {M : Set (R × (A × B))} (hM : MeasurableSet M) : (μ.prod (ν.prod π)) M = 0 ↔ ∀ᵐ r ∂μ, ∀ᵐ u ∂ν, ∀ᵐ w ∂π, (r,(u,w)) ∉ M := by
  rw [Measure.measure_prod_null hM]
  refine eventually_congr (.of_forall fun r => ?_)
  rw [Pi.zero_apply, Measure.measure_prod_null (measurable_prodMk_left hM)]
  exact eventually_congr (.of_forall fun u => measure_eq_zero_iff_ae_notMem)

end CriticalFK.P1995
