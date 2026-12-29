import CriticalFK.P1761Assemble
import CriticalFK.P1587Glue
import CriticalFK.P1702Area
import CriticalFK.P910Walk

/-! P1761: `Nested` from `P1587.OutsideStaysOut`. A small limit cell c inside both disks a, b (`PrimaryCellsFill`) lies below both: if c
were not comparable to a, the flags of the finite cells of c would lie outside of a and come into the interior of the core of a. -/
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1761
open I01 S48 P1587

theorem side_prefix {A B : S12.Address} (hA : A ≠ []) (hs : (P661.sideOf A).1 = (P661.sideOf B).1)
    (h : (P661.sideOf A).2 <+: (P661.sideOf B).2) : A <+: B := by
  match A, B with
  | [], _ => exact absurd rfl hA
  | 0 :: a, [] => cases hs
  | 0 :: a, 0 :: b => exact List.cons_prefix_cons.2 ⟨rfl, h⟩
  | 0 :: a, (j + 1) :: b => cases hs
  | (i + 1) :: a, [] => simp [P661.sideOf] at h
  | (i + 1) :: a, 0 :: b => cases hs
  | (i + 1) :: a, (j + 1) :: b =>
    obtain ⟨h1, h2⟩ := List.cons_prefix_cons.1 h
    exact List.cons_prefix_cons.2 ⟨by rw [h1], h2⟩

/-- The flags at a truncated address contain those of the address. -/
theorem flags_take (x : PalmSample) (s : Bool) (a : List ℕ) (m : ℕ) :
    P1160.flags x (sideAddress s a) ⊆ P1160.flags x (sideAddress s (a.take m)) := by
  intro t ht
  simp only [P1160.flags, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  obtain ⟨c, hc, ht⟩ := ht
  obtain ⟨pair, hp, hc'⟩ := P1702.side_caller hc
  rw [← List.take_append_drop m a, P910.descend_append] at hc'
  obtain ⟨d, hd, hdc⟩ := Option.bind_eq_some_iff.1 hc'
  refine ⟨d, ?_, P913.descend_subset _ hdc ht⟩
  unfold finiteCaller
  simp only [Bind.bind, Option.bind_eq_some_iff]
  refine ⟨pair, hp, ?_⟩
  cases s <;> cases h : a.take m <;> (rw [h] at hd; exact hd)

/-- Callers at addresses which are not comparable have different flags. -/
theorem flags_incomparable (x : PalmSample) {A B : S12.Address} (hA : A ≠ []) (hB : B ≠ []) (h1 : ¬A <+: B) (h2 : ¬B <+: A) :
    Disjoint (P1160.flags x A) (P1160.flags x B) := by
  obtain ⟨s, a, rfl⟩ : ∃ s a, A = sideAddress s a := ⟨_, _, (P661.sideAddress_sideOf A).symm⟩
  obtain ⟨s', b, rfl⟩ : ∃ s a, B = sideAddress s a := ⟨_, _, (P661.sideAddress_sideOf B).symm⟩
  let m := min a.length b.length
  refine Disjoint.mono (flags_take x s a m) (flags_take x s' b m) (P1702.flags_apart x (by simp [m]) fun e => ?_)
  obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
  simp only at e
  rcases le_total a.length b.length with h | h
  · refine h1 (side_prefix hA (by simp only [P1702.sideOf_side]) ?_)
    simp only [P1702.sideOf_side]
    have : a = b.take m := by rw [← e]; simp [m, h]
    rw [this]; exact List.take_prefix _ _
  · refine h2 (side_prefix hB (by simp only [P1702.sideOf_side]) ?_)
    simp only [P1702.sideOf_side]
    have : b = a.take m := by rw [e]; simp [m, h]
    rw [this]; exact List.take_prefix _ _

theorem corner_ne (i : Fin 3) : ST1.triangleCorner i ≠ P874.centre := by
  intro h
  have h0 := P874.centre_pos (i + 1)
  rw [← h] at h0
  fin_cases i <;> simp [ST1.triangleCorner, ST1.barycentric] at h0

/-- A flag of c is outside of a. -/
theorem outside_centre {x : PalmSample} {a : S12.Address} {d} (hd : finiteCaller x a = some d) {t : ST1.Flag (ST4.size x.1)}
    (ht : t ∉ P1160.flags x a) :
    ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre ∈ flagsOutside x a := by
  refine mem_iUnion₂.2 ⟨t, ⟨d, hd, fun hsub => ht ?_⟩, _, rfl⟩
  have h1 := hsub ⟨P874.centre, rfl⟩
  have hf : t ∈ d.disk.flags := by
    rcases h1 with (h1 | h1) | ⟨h0, h1⟩
    · obtain ⟨u, hu, q, hq⟩ := mem_iUnion₂.1 h1
      obtain ⟨-, rfl⟩ := P874.centre_flag hq.symm
      exact hu
    · obtain ⟨e, he⟩ := mem_iUnion.1 h1
      exact absurd he P874.trace_centre
    · obtain ⟨h2, -⟩ := P874.centre_flag h1
      exact absurd h2 (corner_ne _)
  simp only [P1160.flags, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨d, hd, ((P873.good_caller hd).flags_iff t).1 hf⟩

section Sample
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The finite disks of an address of positive area have flags. -/
theorem flags_nonempty {c : S12.Address} {v : S12.PrimaryNode} (hv : (x.primary.limit ω).tree c = .inr v) (ha : 0 < v.2.2.2.2.2.1)
    (hn : Tendsto (fun j => finitePrimary (x.primary.finite j ω) (x.primary.scale j) (pairAreaUnit (x.primary.scale j)) c) atTop
      (𝓝 ((x.primary.limit ω).tree c))) : ∀ᶠ j in atTop, (P1160.flags (x.primary.finite j ω) c).Nonempty := by
  obtain ⟨h1, h2⟩ := P873.node_limit hv hn
  have hc : Continuous fun u : S12.PrimaryNode => u.2.2.2.2.2.1 := by fun_prop
  have h3 := ((hc.tendsto v).comp h1).eventually (lt_mem_nhds ha)
  filter_upwards [h2, h3] with j ⟨d, hd⟩ h4
  simp only [Function.comp_apply, finitePrimary, hd, Sum.elim_inr, id, callerNode] at h4
  rw [← Finset.card_pos, P1160.flags_card, show P594.diskSize c (x.primary.finite j ω) = S03.diskVolume d.disk.filling.2 by
    unfold P594.diskSize; rw [hd]; rfl]
  by_contra h0
  have h5 : S03.diskVolume d.disk.filling.2 = 0 := by omega
  rw [h5] at h4
  simp at h4

/-- **Comparable.** A small limit cell in the interior of the core of a is comparable to a. -/
theorem comparable {a c : S12.Address} (ha : a ≠ []) (hc : c ≠ []) {va v : S12.PrimaryNode}
    (hva : (x.primary.limit ω).tree a = .inr va)
    (hv : (x.primary.limit ω).tree c = .inr v) (hv0 : 0 < v.2.2.2.2.2.1)
    (hn : ∀ a, Tendsto (fun j => finitePrimary (x.primary.finite j ω) (x.primary.scale j) (pairAreaUnit (x.primary.scale j)) a) atTop
      (𝓝 ((x.primary.limit ω).tree a)))
    (hcell : ∀ ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell x.primary ω j c, ∃ w ∈ (x.primary.limit ω).cell c, dist z w < ε)
    (hout : Disjoint (interior (rawCore (surfaceInput x ω) a))
      (spatialUpperLimit fun j => x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a))
    (hsub : closure ((x.primary.limit ω).cell c) ⊆ interior (rawCore (surfaceInput x ω) a)) : a <+: c ∨ c <+: a := by
  by_contra hno
  rw [not_or] at hno
  have hall : ∀ᶠ j in atTop, ∃ y ∈ finitePrimaryCell x.primary ω j c,
      y ∈ x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a := by
    filter_upwards [flags_nonempty hv hv0 (hn c), (P873.node_limit hva (hn a)).2, (P873.node_limit hv (hn c)).2]
      with j ⟨t, ht⟩ ⟨d, hd⟩ ⟨e, he⟩
    have ht' := Finset.disjoint_right.1 (flags_incomparable (x.primary.finite j ω) ha hc hno.1 hno.2) ht
    refine ⟨x.primary.placement ω j (ST1.flagInclusion _ t P874.centre), ?_, _, outside_centre hd ht', rfl⟩
    unfold finitePrimaryCell
    rw [he]
    exact ⟨_, P1702.flag_cell he ht _, rfl⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  choose! y hy1 hy2 using hN
  obtain ⟨u, -, φ, hφ, hu⟩ := (isCompact_univ (X := ST1.Sphere)).tendsto_subseq (x := fun n => y (N + n)) fun _ => mem_univ _
  have hφN : Tendsto (fun n => N + φ n) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_left _ _) hφ.tendsto_atTop
  have h1 : u ∈ closure ((x.primary.limit ω).cell c) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have h2 := hφN.eventually (hcell (ε / 2) (half_pos hε))
    have h3 := hu.eventually (Metric.ball_mem_nhds u (half_pos hε))
    obtain ⟨n, h2, h3⟩ := (h2.and h3).exists
    obtain ⟨w, hw, hd⟩ := h2 _ (hy1 _ (Nat.le_add_right _ _))
    refine ⟨w, hw, ?_⟩
    have h4 : dist (y (N + φ n)) u < ε / 2 := h3
    have := dist_triangle u (y (N + φ n)) w
    rw [dist_comm u (y (N + φ n))] at this
    linarith
  refine disjoint_left.1 hout (hsub h1) (mem_iInter.2 fun k => ?_)
  refine mem_closure_of_tendsto hu ((hφN.eventually (eventually_ge_atTop k)).mono fun n hn => ?_)
  exact mem_iUnion₂.2 ⟨N + φ n, hn, hy2 _ (Nat.le_add_right _ _)⟩

/-- The interior of the raw core contains a ball around z. -/
theorem interior_core {z : ℂ} {U : Window} {a : S12.Address} (h : DiskAt z U (surfaceInput x ω) a) :
    (gaugeMap .marks (x.sphere ω).1).symm (pt z) ∈ interior (rawCore (surfaceInput x ω) a) := by
  obtain ⟨-, -, p, -, -, -, -, -, δ, hδ, h⟩ := h
  have h1 : pt '' ball z δ ⊆ gaugeMap .marks (x.sphere ω).1 '' rawCore (surfaceInput x ω) a :=
    (image_mono ball_subset_closedBall).trans (h z rfl)
  have h2 : IsOpen (pt '' ball z δ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have h3 : pt z ∈ gaugeMap .marks (x.sphere ω).1 '' interior (rawCore (surfaceInput x ω) a) := by
    rw [Homeomorph.image_interior]
    exact interior_maximal h1 h2 ⟨z, mem_ball_self hδ, rfl⟩
  obtain ⟨w, hw, e⟩ := h3
  rw [← e, Homeomorph.symm_apply_apply]
  exact hw

theorem node_of {a : S12.Address} {p : S12.PrimaryNode} (h : P598.nodeAt (surfaceInput x ω) a = some p) :
    (x.primary.limit ω).tree a = .inr p := by
  unfold P598.nodeAt at h
  change (match (x.primary.limit ω).tree a with | .inl _ => none | .inr p => some p) = some p at h
  cases h1 : (x.primary.limit ω).tree a with
  | inl u => simp [h1] at h
  | inr w => simp only [h1, Option.some.injEq] at h; rw [h]

end Sample

/-- A finite set of points can be avoided in the sphere. -/
theorem avoid {U : Set ST1.Sphere} (hU : IsOpen U) (hne : U.Nonempty) {F : Set ST1.Sphere} (hF : F.Finite) :
    IsOpen (U \ F) ∧ (U \ F).Nonempty := by
  refine ⟨hU.sdiff hF.isClosed, ?_⟩
  by_contra h
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
  obtain ⟨u, hu⟩ := hne
  obtain ⟨w, hw⟩ := OnePoint.denseRange_coe.exists_mem_open hU ⟨u, hu⟩
  have h1 : ((fun z : ℂ => (z : ST1.Sphere)) ⁻¹' U).Finite := (hF.subset h).preimage OnePoint.coe_injective.injOn
  have h2 : IsOpen ((fun z : ℂ => (z : ST1.Sphere)) ⁻¹' U) := hU.preimage OnePoint.continuous_coe
  exact (infinite_of_mem_nhds w (h2.mem_nhds hw)) h1

/-- **`Nested`** from the piece `P1587.Gap2`. -/
theorem nested_of (h : OutsideStaysOut) : Nested := by
  intro Ω _ x hx
  refine .of_forall fun z => ?_
  have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hx
  have hlab := P872.labels_of_marked hp
  have hmeas := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  have hset : MeasurableSet {v : SurfaceInput | ∀ a b, DiskAt z ⊤ v a → DiskAt z ⊤ v b → a <+: b ∨ b <+: a} := by
    have e : {v : SurfaceInput | ∀ a b, DiskAt z ⊤ v a → DiskAt z ⊤ v b → a <+: b ∨ b <+: a} =
        ⋂ a, ⋂ b, ⋂ (_ : ¬(a <+: b ∨ b <+: a)), ({v | DiskAt z ⊤ v a} ∩ {v | DiskAt z ⊤ v b})ᶜ := by
      ext v
      simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_inter_iff, not_and]
      exact forall_congr' fun a => forall_congr' fun b => by tauto
    rw [e]
    exact .iInter fun a => .iInter fun b => .iInter fun _ => ((disk_meas z ⊤ a).inter (disk_meas z ⊤ b)).compl
  obtain ⟨-, -, -, -, -, -, hcell, -, -, hfill, -⟩ := hp.1
  refine (ae_map_iff hmeas hset).2 ?_
  filter_upwards [h Ω x hx, hlab, hcell, hfill] with ω hout hl hc hf a b hda hdb
  have hn := fun a => (hl a).2.2.2
  have hia := interior_core hda
  have hib := interior_core hdb
  obtain ⟨ha0, ha1, p, hp1, hp2, hp3, -⟩ := id hda
  obtain ⟨hb0, hb1, q, hq1, hq2, hq3, -⟩ := id hdb
  have hpt := node_of hp1
  have hqt := node_of hq1
  have perim {a : S12.Address} {p : S12.PrimaryNode} (h1 : (x.primary.limit ω).tree a = .inr p) (h2 : 0 < P598.perimOf p) :
      0 < (x.primary.limit ω).perimeter a := by
    simpa [PrimaryLimit.perimeter, PrimaryLimit.node, h1, P598.perimOf, P598.sideOf] using h2
  let U := interior (rawCore (surfaceInput x ω) a) ∩ interior (rawCore (surfaceInput x ω) b)
  let F : Set ST1.Sphere := ⋃ d ∈ (a.inits ++ b.inits).toFinset,
    if h : ((x.primary.limit ω).cell d).Nonempty then {h.some} else ∅
  have hF : F.Finite := by
    refine (Finset.finite_toSet _).biUnion fun d _ => ?_
    split_ifs
    · exact finite_singleton _
    · exact finite_empty
  obtain ⟨hU1, hU2⟩ := avoid (isOpen_interior.inter isOpen_interior : IsOpen U) ⟨_, hia, hib⟩ hF
  obtain ⟨c, ⟨v, hv⟩, hcU, -, hc2, -⟩ := hf _ hU1 hU2
  have hv0 : 0 < v.2.2.2.2.2.1 := by
    simpa [PrimaryLimit.area, PrimaryLimit.node, hv] using hc2
  -- the cell is not empty, so c is no prefix of a or b
  have hcne : ((x.primary.limit ω).cell c).Nonempty := by
    have h1 := flags_nonempty hv hv0 (hn c)
    obtain ⟨j, ⟨t, ht⟩, ⟨e, he⟩, h3⟩ := (h1.and ((P873.node_limit hv (hn c)).2.and (hc.1 c 1 one_pos))).exists
    obtain ⟨w, hw, -⟩ := h3 (x.primary.placement ω j (ST1.flagInclusion _ t P874.centre)) (by
      unfold finitePrimaryCell
      rw [he]
      exact ⟨_, P1702.flag_cell he ht _, rfl⟩)
    exact ⟨w, hw⟩
  have hcp : c ∉ (a.inits ++ b.inits).toFinset := fun hcm => by
    refine (hcU (subset_closure hcne.some_mem)).2 (mem_iUnion₂.2 ⟨c, hcm, ?_⟩)
    rw [dite_eq_left hcne]; exact mem_singleton _
  simp only [List.mem_toFinset, List.mem_append, List.mem_inits, not_or] at hcp
  have hc0 : c ≠ [] := fun e => hcp.1 (e ▸ List.nil_prefix)
  have k1 := comparable ha0 hc0 hpt hv hv0 hn (hc.1 c) (hout a p ha0 ha1 hpt hp2 (perim hpt hp3))
    (hcU.trans fun u hu => hu.1.1)
  have k2 := comparable hb0 hc0 hqt hv hv0 hn (hc.1 c) (hout b q hb0 hb1 hqt hq2 (perim hqt hq3))
    (hcU.trans fun u hu => hu.1.2)
  exact List.prefix_or_prefix_of_prefix (k1.resolve_right hcp.1) (k2.resolve_right hcp.2)

end CriticalFK.P1761
#print axioms CriticalFK.P1761.nested_of
