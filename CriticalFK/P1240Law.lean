import CriticalFK.P1240Flip
import CriticalFK.P223Standard

/-! The law of the directed walls of a disk is invariant under the reversal of the sign at
every single address. At depth one the enumerated signs of the first layer are independent fair
signs. Below a first cell the subtrees are independent directed systems of the cells, given the
first layer, and the shorter address is treated by induction. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1240
open S10 P38 P203

/-- The slots below a first cell are the slots of its subtree. -/
theorem directed_deep (U : Window) (c : ℝ) (h : Fld U) {t : List ℕ} (ht : t ≠ []) (j : ℕ) :
    directedDiskSystem U c h (Encodable.encode (t ++ [j])) =
      allDirectedSubtrees U c h j (Encodable.encode t) := by
  simp [directedDiskSystem, allDirectedSubtrees, eraseLevels, signedDiskSystem_encode,
    signedNode, signedSubtreeSystem, Encodable.decode₂_encode, ht]

/-- The slot of a first cell, in terms of the first layer. -/
theorem directed_root (U : Window) (c : ℝ) (h : Fld U) (j : ℕ) :
    directedDiskSystem U c h (Encodable.encode [j]) =
      if CellIndex U (rootLayer U c h) j then
        some ⟨compactJordanReader (windowBoundary (cell U (rootLayer U c h) j)),
          if layerSign c (rootLayer U c h) j = true then pole else pt (rationalPoint j), 0⟩
      else none := by
  have ha : ActiveNode U c h [j] ↔ CellIndex U (rootLayer U c h) j :=
    activeNode_singleton U c h j
  have hs : (layerSign c (rootLayer U c h) j = true) ↔ c < (rootLayer U c h).label j := by
    simp only [layerSign, decide_eq_true_eq]
  change (signedDiskSystem U c h (Encodable.encode [j])).map eraseWallLevel = _
  rw [signedDiskSystem_encode]
  unfold signedNode
  by_cases hi : CellIndex U (rootLayer U c h) j
  · rw [ite_eq_left ⟨List.cons_ne_nil _ _, ha.2 hi⟩, ite_eq_left hi]
    simp only [Option.map_some, eraseWallLevel, nodeWall, nestingLoopReader, nodeState,
      P202.restrict_self]
    change some (S10.Wall.mk (compactJordanReader (windowBoundary (cell U (rootLayer U c h) j)))
      (if c < (rootLayer U c h).label j then pole else pt (rationalPoint j)) 0) = _
    simp only [hs]
  · rw [ite_eq_right (fun hh => hi (ha.1 hh.2)), ite_eq_right hi]
    rfl

theorem directed_nil (U : Window) (c : ℝ) (h : Fld U) :
    directedDiskSystem U c h (Encodable.encode ([] : List ℕ)) = none := by
  change (signedDiskSystem U c h (Encodable.encode ([] : List ℕ))).map eraseWallLevel = none
  rw [signedDiskSystem_encode, signedNode, ite_eq_right (fun hh => hh.1 rfl)]
  rfl

/-- Two systems of the form of a disk agree when they agree at all addresses. -/
theorem directed_flip_ext {U : Window} {c : ℝ} {h k : Fld U} {s : List ℕ}
    (hh : ∀ t : List ℕ, directedDiskSystem U c k (Encodable.encode t) =
      flipSlot s (directedDiskSystem U c h) (Encodable.encode t)) :
    directedDiskSystem U c k = flipSlot s (directedDiskSystem U c h) := by
  funext n
  cases hd : Encodable.decode₂ (List ℕ) n with
  | some t => rw [← Encodable.decode₂_eq_some.1 hd]; exact hh t
  | none =>
    have hn : n ≠ Encodable.encode s := by
      rintro rfl
      rw [Encodable.decode₂_encode] at hd
      cases hd
    have hf : flipSlot s (directedDiskSystem U c h) n = directedDiskSystem U c h n :=
      ite_eq_right hn
    rw [hf]
    simp [directedDiskSystem, eraseLevels, signedDiskSystem, hd]

/-- Reversal of any fixed set of fair signs. -/
theorem fairSequence_flip (g : ℕ → Bool) :
    fairSequenceLaw.map (fun a m => xor (g m) (a m)) = fairSequenceLaw := by
  unfold fairSequenceLaw
  rw [Measure.infinitePi_map_pi (fun _ => fairCoinLaw) (f := fun m b => xor (g m) b)
    (fun m => measurable_of_countable _)]
  congr 1
  funext m
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]
  have he : (fun x => xor (g m) x) ⁻¹' {b} = {xor (g m) b} := by
    ext x
    cases hg : g m <;> cases x <;> cases b <;> simp
  rw [he, fairCoinLaw_singleton, fairCoinLaw_singleton]

/-- The law of the directed system does not see the reversal at the address `s`. -/
def FlipInvariant (s : List ℕ) : Prop :=
  ∀ U : Window, S43.BoundedDisk U → ∀ c : ℝ,
    ((gffLaw U (fun _ => c)).map (directedDiskSystem U c)).map (flipSlot s) =
      (gffLaw U (fun _ => c)).map (directedDiskSystem U c)

theorem measurable_directed (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    Measurable (directedDiskSystem U c) :=
  (measurable_directedDiskSystem hF hU.2).comp (measurable_const.prodMk measurable_id)

/-- A first sign may be reversed. -/
theorem flipInvariant_root (hF : S43.U6_1a) (hS : S43.U6_1a_signs) (i : ℕ) :
    FlipInvariant [i] := by
  intro U hU c
  let _ : StandardBorelSpace S10.Wall := P206.wall_standardBorel
  let _ : IsProbabilityMeasure (gffLaw U (fun _ => c)) := P201.gff_prob hU.2 c
  have hm := measurable_rootLayer hF.1 U c
  let e : Fld U → ℕ → Bool := fun h m =>
    decide (activeCellEnumeration U (rootLayer U c h) m = i)
  have he : Measurable e := measurable_pi_iff.2 fun m => by
    have hem : Measurable (fun h => activeCellEnumeration U (rootLayer U c h) m) :=
      ((measurable_activeCellEnumeration U).eval (a := m)).comp hm
    exact (measurable_of_countable (fun n : ℕ => decide (n = i))).comp hem
  let _ : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  obtain ⟨_, g, hg, hge⟩ := Lib.N22_1.recovers_of_conull_fiber_unique
    (P := gffLaw U (fun _ => c)) (measurable_traceCode.comp hm) he (E := univ)
    (ae_of_all _ fun _ => mem_univ _) (fun h _ k _ hk => by
      funext m
      simp only [e, activeCellEnumeration_trace U ((traceCode_eq_iff _ _).1 hk)])
  obtain ⟨R, hR, hRA⟩ := disk_field_from_rootCoordinates hF hU c
  let Φ : RootCoordinates → RootCoordinates := fun x =>
    (x.1, fun m => xor (g x.1.1 m) (x.2 m))
  have hx : Measurable (Function.uncurry fun (y : (ℕ → Bool) × (ℕ → WallSystem))
      (a : ℕ → Bool) => fun m => xor (g y.1 m) (a m)) := by
    apply measurable_pi_iff.2
    intro m
    exact (measurable_of_countable (fun b : Bool × Bool => xor b.1 b.2)).comp
      (((measurable_pi_apply m).comp (hg.comp (measurable_fst.comp measurable_fst))).prodMk
        ((measurable_pi_apply m).comp measurable_snd))
  have hΦ : Measurable Φ := measurable_fst.prodMk hx
  refine map_invariant_of_coordinates (measurable_rootCoordinates hF hU.2 c) hR hRA hΦ ?_
    (measurable_directed hF hU c) (measurable_flipSlot [i]) hge ?_
  · change ((gffLaw U (fun _ => c)).map
      (fun h => (hierarchyFuture U c h, enumeratedSigns U c h))).map Φ = _
    let _ : IsProbabilityMeasure ((gffLaw U (fun _ => c)).map (hierarchyFuture U c)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_hierarchyFuture hF hU.2 c).aemeasurable).2 inferInstance
    change _ = (gffLaw U (fun _ => c)).map
      (fun h => (hierarchyFuture U c h, enumeratedSigns U c h))
    rw [enumeratedSigns_joint_law hF hU (hS U (Or.inl hU) c)]
    exact ((MeasurePreserving.id _).skew_product hx
      (ae_of_all _ fun y => fairSequence_flip (g y.1))).map_eq
  · intro h hh k hk
    have ht : (rootLayer U c k).trace = (rootLayer U c h).trace :=
      (traceCode_eq_iff _ _).1 (congrArg (fun x : RootCoordinates => x.1.1) hk)
    have hsub : allDirectedSubtrees U c k = allDirectedSubtrees U c h :=
      congrArg (fun x : RootCoordinates => x.1.2) hk
    have hsign : ∀ m, enumeratedSigns U c k m = xor (e h m) (enumeratedSigns U c h m) := by
      intro m
      have h1 := congrFun (congrArg Prod.snd hk) m
      have h2 := congrFun hh m
      change g (traceCode (rootLayer U c h)) m = e h m at h2
      change enumeratedSigns U c k m =
        xor (g (traceCode (rootLayer U c h)) m) (enumeratedSigns U c h m) at h1
      rw [h1, h2]
    apply directed_flip_ext
    intro t
    induction t using List.reverseRecOn with
    | nil =>
      simp only [flipSlot, directed_nil]
      split_ifs <;> rfl
    | append_singleton t j _ =>
      by_cases hn : t = []
      · subst t
        rw [List.nil_append]
        by_cases hj : CellIndex U (rootLayer U c h) j
        · obtain ⟨m, hmj⟩ := activeCellEnumeration_surjective hj
          have hs := hsign m
          change layerSign c (rootLayer U c k) (activeCellEnumeration U (rootLayer U c k) m) =
            xor (decide (activeCellEnumeration U (rootLayer U c h) m = i))
              (layerSign c (rootLayer U c h) (activeCellEnumeration U (rootLayer U c h) m)) at hs
          rw [activeCellEnumeration_trace U ht, hmj] at hs
          clear hmj
          have hjk := (cellIndex_of_trace_eq U ht j).2 hj
          have hk1 := directed_root U c k j
          have hh1 := directed_root U c h j
          rw [ite_eq_left hjk, cell_of_trace_eq U ht j, hs] at hk1
          rw [ite_eq_left hj] at hh1
          by_cases hji : j = i
          · subst j
            simp only [flipSlot, ite_true, hh1, hk1, Option.map_some, flipWall,
              List.headI_cons, decide_true, Bool.true_xor]
            have hq : pt (rationalPoint i) ≠ pole := OnePoint.coe_ne_infty _
            cases layerSign c (rootLayer U c h) i <;> simp [hq]
          · have hne : Encodable.encode [j] ≠ Encodable.encode [i] := fun hc =>
              hji (List.cons.inj (Encodable.encode_injective hc)).1
            simp only [flipSlot, ite_eq_right hne, hh1, hk1, hji, decide_false, Bool.false_xor]
        · have hjk : ¬ CellIndex U (rootLayer U c k) j :=
            fun hc => hj ((cellIndex_of_trace_eq U ht j).1 hc)
          have hk1 := directed_root U c k j
          have hh1 := directed_root U c h j
          rw [ite_eq_right hjk] at hk1
          rw [ite_eq_right hj] at hh1
          simp only [flipSlot, hh1, hk1]
          split_ifs <;> rfl
      · have hne : Encodable.encode (t ++ [j]) ≠ Encodable.encode [i] := by
          intro hc
          have hl := congrArg List.length (Encodable.encode_injective hc)
          simp only [List.length_append, List.length_cons, List.length_nil] at hl
          exact hn (List.length_eq_zero_iff.1 (by omega))
        simp only [flipSlot, ite_eq_right hne]
        rw [directed_deep U c k hn, directed_deep U c h hn, hsub]

/-- Reversal inside the subtree of the first cell `i`. -/
def flipSubtree (i : ℕ) (s : List ℕ) (T : ℕ → WallSystem) : ℕ → WallSystem :=
  fun j => (if j = i then flipSlot s else id) (T j)

theorem measurable_flip_at (i : ℕ) (s : List ℕ) (j : ℕ) :
    Measurable (if j = i then flipSlot s else id) := by
  split_ifs
  · exact measurable_flipSlot s
  · exact measurable_id

theorem measurable_flipSubtree (i : ℕ) (s : List ℕ) : Measurable (flipSubtree i s) :=
  measurable_pi_iff.2 fun j => (measurable_flip_at i s j).comp (measurable_pi_apply j)

theorem directedCellLaw_flip {s : List ℕ} (hs : FlipInvariant s)
    {U : Window} {A : Layer} {i : ℕ}
    (hC : CellIndex U A i → S43.BoundedDisk (cell U A i)) :
    (directedCellLaw U A i).map (flipSlot s) = directedCellLaw U A i := by
  unfold directedCellLaw
  split_ifs with hi
  · exact hs _ (hC hi) 0
  · rw [Measure.map_dirac' (measurable_flipSlot s)]
    congr 1
    funext n
    simp only [flipSlot]
    split_ifs <;> rfl

/-- The first layer and the subtrees keep their joint law under a reversal in one subtree. -/
theorem layer_subtrees_flip (hF : S43.U6_1a) {s : List ℕ} (hs : FlipInvariant s) (i : ℕ)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ((gffLaw U (fun _ => c)).map (fun h => (rootLayer U c h, allDirectedSubtrees U c h))).map
      (fun x => (x.1, flipSubtree i s x.2)) =
    (gffLaw U (fun _ => c)).map (fun h => (rootLayer U c h, allDirectedSubtrees U c h)) := by
  have hP := (rootLayer_map hF.1 hU c).2
  let _ : IsProbabilityMeasure (signedRootCoupling U c) := hP.1
  let _ : IsProbabilityMeasure (gffLaw U (fun _ => c)) := P201.gff_prob hU.2 c
  have hm := measurable_rootLayer hF.1 U c
  have hD := measurable_allDirectedSubtrees hF hU.2 c
  have hA := hm.prodMk hD
  have hψ := measurable_flipSubtree i s
  have hΦ : Measurable (fun x : Layer × (ℕ → WallSystem) => (x.1, flipSubtree i s x.2)) :=
    measurable_fst.prodMk (hψ.comp measurable_snd)
  have hgeo := ae_of_ae_map (measurable_id.prodMk hm).aemeasurable hP.2.2.1
  let _ : IsFiniteMeasure (((gffLaw U (fun _ => c)).map
      (fun h => (rootLayer U c h, allDirectedSubtrees U c h))).map
        (fun x => (x.1, flipSubtree i s x.2))) := inferInstance
  apply Measure.ext_prod
  intro L D hL hDm
  rw [Measure.map_apply hΦ (hL.prod hDm), Measure.map_apply hA (hΦ (hL.prod hDm)),
    Measure.map_apply hA (hL.prod hDm)]
  have h1 := layer_field_event hm hL (hD (hψ hDm))
  have h2 := layer_field_event hm hL (hD hDm)
  refine Eq.trans h1 (Eq.trans ?_ h2.symm)
  apply lintegral_congr_ae
  apply ae_restrict_of_ae
  change ∀ᵐ A ∂(gffLaw U (fun _ => c)).map (rootLayer U c), _
  apply (ae_map_iff hm.aemeasurable (measurableSet_eq_fun
    (Kernel.measurable_coe _ (hD (hψ hDm))) (Kernel.measurable_coe _ (hD hDm)))).2
  filter_upwards [fibre_allDirectedSubtrees_product hF hU c, hgeo] with h hh hx
  have hf : (Measure.infinitePi (directedCellLaw U (rootLayer U c h))).map (flipSubtree i s) =
      Measure.infinitePi (directedCellLaw U (rootLayer U c h)) := by
    let _ : ∀ j, IsProbabilityMeasure (directedCellLaw U (rootLayer U c h) j) := by
      intro j
      unfold directedCellLaw
      split_ifs with hj
      · have hC := boundedDisk_cell hU hx.1 hx.2.2.1 hj
        let _ : IsProbabilityMeasure (gffLaw (cell U (rootLayer U c h) j) (fun _ => 0)) :=
          P201.gff_prob hC.2 0
        exact (Measure.isProbabilityMeasure_map_iff
          (measurable_directed hF hC 0).aemeasurable).2 inferInstance
      · infer_instance
    refine (Measure.infinitePi_map_pi _ (measurable_flip_at i s)).trans ?_
    congr 1
    funext j
    split_ifs with hj
    · exact directedCellLaw_flip hs (fun hj => boundedDisk_cell hU hx.1 hx.2.2.1 hj)
    · exact Measure.map_id
  rw [← hh] at hf
  have he := congrArg (fun ν : Measure (ℕ → WallSystem) => ν D) hf
  simp only [Measure.map_apply hψ hDm, Measure.map_apply hD hDm,
    Measure.map_apply hD (hψ hDm)] at he
  exact he

/-- Reversal at an address below the first cell `i`. -/
theorem flipInvariant_append (hF : S43.U6_1a) {s : List ℕ} (hn : s ≠ [])
    (hs : FlipInvariant s) (i : ℕ) : FlipInvariant (s ++ [i]) := by
  intro U hU c
  let _ : StandardBorelSpace S10.Wall := P206.wall_standardBorel
  let _ : StandardBorelSpace Layer := P223.layer_standardBorel
  let _ : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  let _ : IsProbabilityMeasure (gffLaw U (fun _ => c)) := P201.gff_prob hU.2 c
  have hm := measurable_rootLayer hF.1 U c
  have hA := hm.prodMk (measurable_allDirectedSubtrees hF hU.2 c)
  obtain ⟨R, _, hRe⟩ := disk_field_from_rootCoordinates hF hU c
  obtain ⟨_, F, hFm, hFe⟩ := Lib.N22_1.recovers_of_conull_fiber_unique hA
    (measurable_id : Measurable (id : Fld U → Fld U)) hRe
    (fun h hh k hk he => by
      have h1 : rootLayer U c h = rootLayer U c k := congrArg Prod.fst he
      have h2 : allDirectedSubtrees U c h = allDirectedSubtrees U c k := congrArg Prod.snd he
      have h3 : rootCoordinates U c h = rootCoordinates U c k := by
        have h4 : enumeratedSigns U c h = enumeratedSigns U c k := by
          unfold enumeratedSigns
          rw [h1]
        simp only [rootCoordinates, hierarchyFuture, h1, h2, h4]
      exact hh.symm.trans ((congrArg R h3).trans hk))
  refine map_invariant_of_coordinates hA hFm hFe
    (measurable_fst.prodMk ((measurable_flipSubtree i s).comp measurable_snd))
    (layer_subtrees_flip hF hs i hU c)
    (measurable_directed hF hU c) (measurable_flipSlot (s ++ [i])) (E := univ)
    (ae_of_all _ fun _ => mem_univ _) ?_
  intro h _ k hk
  have h1 : rootLayer U c k = rootLayer U c h := congrArg Prod.fst hk
  have h2 : allDirectedSubtrees U c k = flipSubtree i s (allDirectedSubtrees U c h) :=
    congrArg Prod.snd hk
  have hhead : (s ++ [i]).headI = s.headI := by
    cases s with
    | nil => exact (hn rfl).elim
    | cons a s => rfl
  apply directed_flip_ext
  intro t
  induction t using List.reverseRecOn with
  | nil =>
    simp only [flipSlot, directed_nil]
    split_ifs <;> rfl
  | append_singleton t j _ =>
    by_cases ht : t = []
    · subst t
      have hne : Encodable.encode ([] ++ [j]) ≠ Encodable.encode (s ++ [i]) := by
        intro hc
        have hl := congrArg List.length (Encodable.encode_injective hc)
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        exact hn (List.length_eq_zero_iff.1 (by omega))
      simp only [flipSlot, ite_eq_right hne]
      rw [List.nil_append, directed_root, directed_root, h1]
    · have hiff : Encodable.encode (t ++ [j]) = Encodable.encode (s ++ [i]) ↔
          j = i ∧ Encodable.encode t = Encodable.encode s := by
        rw [Encodable.encode_injective.eq_iff, Encodable.encode_injective.eq_iff,
          List.append_singleton_inj, and_comm]
      simp only [flipSlot, hiff, hhead]
      rw [directed_deep U c k ht, directed_deep U c h ht, h2]
      unfold flipSubtree
      by_cases hj : j = i
      · simp only [hj, ite_true, true_and, flipSlot]
      · simp only [hj, ite_false, false_and, id]

/-- Every single sign may be reversed. -/
theorem flipInvariant (hF : S43.U6_1a) (hS : S43.U6_1a_signs) {s : List ℕ} (hn : s ≠ []) :
    FlipInvariant s := by
  induction s using List.reverseRecOn with
  | nil => exact (hn rfl).elim
  | append_singleton s i ih =>
    by_cases hs : s = []
    · subst s
      exact flipInvariant_root hF hS i
    · exact flipInvariant_append hF hs (ih hs) i

end CriticalFK.P1240
