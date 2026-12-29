import CriticalFK.P1822Plan
import CriticalFK.P1473Side
import CriticalFK.P1702Area
import CriticalFK.P874Cell

/-! P1852: `P1822.Gap4`. The limit cell of a positive node is the closure of a side of a loop of the sphere, and this side has the area of
the node. The side comes from the rings of the finite cells (`P1761.ring_barrier`, `barrier_side`). The area: the mass of the finite cells
stays in the closed side, and the mass of the flags outside stays in the complement of its interior; the loop has no area. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1852
open I01 S03 S08 ST3 P84 P1587 P1761
open P1822 (Node limitCell nodeArea)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The placed area of stage j. -/
def placed (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) : Measure ST1.Sphere :=
  S09.placedArea (x.finiteMarked j ω).1 (x.primary.placement ω j)

theorem placed_univ (j : ℕ) : placed x ω j univ = 1 := by
  show ((ST1.area (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val).map (x.primary.placement ω j)) univ = 1
  rw [Measure.map_apply (x.primary.placement ω j).continuous.measurable MeasurableSet.univ, preimage_univ]
  exact measure_univ

/-- The flags of a list have their full mass in every set which contains them. -/
theorem flags_mass (j : ℕ) (F : Finset (ST1.Flag (ST4.size (x.primary.finite j ω).1))) {W : Set ST1.Sphere}
    (hW : ∀ t ∈ F, ∀ p, x.primary.placement ω j (ST1.flagInclusion _ t p) ∈ W) :
    (4 * ((ST4.size (x.primary.finite j ω).1 : ℕ+) : ℝ≥0∞))⁻¹ * F.card ≤ placed x ω j W := by
  let S : Set ST1.Sphere := ⋃ t ∈ F, x.primary.placement ω j ''
    range (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t)
  have hmeas : MeasurableSet S := F.measurableSet_biUnion fun t _ =>
    (((flag_closed _ t).isCompact).image (x.primary.placement ω j).continuous).isClosed.measurableSet
  have hSW : S ⊆ W := by
    refine iUnion₂_subset fun t ht => ?_
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact hW t ht p
  refine le_trans ?_ (measure_mono hSW)
  show _ ≤ ((ST1.area (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val).map (x.primary.placement ω j)) S
  rw [Measure.map_apply (x.primary.placement ω j).continuous.measurable hmeas]
  exact P1702.area_many _ ((x.primary.placement ω j).continuous.measurable hmeas) _ fun t ht p =>
    mem_iUnion₂.2 ⟨t, ht, mem_image_of_mem _ ⟨p, rfl⟩⟩

/-- All flags together have mass one. -/
theorem all_flags {n : ℕ+} (σ : ST1.Rotation n) : (4 * (n : ℝ≥0∞))⁻¹ * (Finset.univ : Finset (ST1.Flag n)).card = 1 := by
  have h := P84.area_apply σ (S := univ) MeasurableSet.univ
  rw [measure_univ] at h
  simpa using h.symm

theorem mass_in {a : S12.Address} {j : ℕ} {c} (hc : finiteCaller (x.primary.finite j ω) a = some c) :
    P1702.flagMass (x.primary.finite j ω) a ≤ placed x ω j (finitePrimaryCell x.primary ω j a) := by
  refine flags_mass j _ fun t ht p => ?_
  unfold finitePrimaryCell; rw [hc]
  exact mem_image_of_mem _ (P1702.flag_cell hc ht p)

theorem mass_out {a : S12.Address} {j : ℕ} {c} (hc : finiteCaller (x.primary.finite j ω) a = some c) :
    1 - P1702.flagMass (x.primary.finite j ω) a ≤
      placed x ω j (x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a) := by
  let P : ST1.Flag (ST4.size (x.primary.finite j ω).1) → Prop := fun t =>
    range (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t) ⊆ c.disk.cell
  have h1 : (Finset.univ.filter P).card = (P1160.flags (x.primary.finite j ω) a).card := by
    rw [P1160.flags_card, P594.diskSize, hc]
    exact (P873.good_caller hc).card_inside (P505.finiteCaller_injective _ a hc)
  have h2 := flags_mass (x := x) (ω := ω) j (Finset.univ.filter fun t => ¬ P t)
    (W := x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a) fun t ht p =>
      mem_image_of_mem _ (mem_iUnion₂.2 ⟨t, ⟨c, hc, (Finset.mem_filter.1 ht).2⟩, p, rfl⟩)
  refine le_trans (tsub_le_iff_left.2 ?_) h2
  rw [P1702.flagMass, ← h1, ← mul_add, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  exact (all_flags (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val).ge

/-- The mass of the flags in the finite cells converges to the area of the node, in the units of the sphere. -/
theorem flagMass_tendsto (H : Sound x ω) (a : S12.Address) : Tendsto (fun j => P1702.flagMass (x.primary.finite j ω) a) atTop
    (𝓝 (ENNReal.ofReal ((P1160.area (x.primary.limit ω) a).toReal / Real.exp (2 * x.height ω)))) := by
  have hunit := H.spatial.2.2.2.2.2.2.2
  have h1 := (ENNReal.tendsto_toReal (H.fine.good a).area_top).comp (P1160.area_tendsto H.fine.base H.fine.good a)
  simp only [P1702.flagMass_eq]
  refine (ENNReal.continuous_ofReal.tendsto _).comp ((h1.div hunit (Real.exp_pos _).ne').congr' ?_)
  filter_upwards [hunit.eventually (lt_mem_nhds (Real.exp_pos _))] with j hj
  have hu : pairAreaUnit (x.primary.scale j) ≠ 0 := by intro h0; rw [h0, zero_mul] at hj; exact lt_irrefl _ hj
  simp only [Pi.div_apply, Function.comp_apply]
  rw [ENNReal.toReal_ofReal (mul_nonneg (P594.pairAreaUnit_nonneg _) (Nat.cast_nonneg _)), mul_div_mul_left _ _ hu]

/-- Limits of mass stay in closed limits (`P1761.mass_stays`, with a limit instead of a lower bound). -/
theorem limit_stays {ν : Measure ST3.Sphere} (hw : S09.FiniteWeakly (placed x ω) ν) (h2 : ν univ = 1) {K : Set ST3.Sphere}
    (hK : IsClosed K) {W : ℕ → Set ST3.Sphere} (hWK : spatialUpperLimit W ⊆ K) {f : ℕ → ℝ≥0∞} {l : ℝ≥0∞} (hf : Tendsto f atTop (𝓝 l))
    (hc : ∀ᶠ j in atTop, f j ≤ placed x ω j (W j)) : l ≤ ν K :=
  le_of_forall_lt_imp_le_of_dense fun _ hb => mass_stays hw placed_univ h2 hK hWK
    (((hf.eventually (lt_mem_nhds hb)).and hc).mono fun _ h => h.1.le.trans h.2)

/-- **At one sample: the limit cell of a positive node is a closed side, with the area of the node.** -/
theorem node_side (H : Sound x ω) {a : S12.Address} (ha : Node (x.primary.limit ω).tree a) :
    ∃ (i : Occurrence (x.sphere ω).1.1.2) (b : Bool), limitCell x ω a = closure (S08.sideDomain (occurrenceLoop i) b) ∧
      ENNReal.ofReal (Real.exp (2 * x.height ω)) *
        ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) (S08.sideDomain (occurrenceLoop i) b) = nodeArea (x.primary.limit ω).tree a := by
  obtain ⟨h1, h2, v, hv, hv2⟩ := ha
  obtain ⟨-, -, hw, ⟨η, hη1, hη2'⟩, -⟩ := H.spatial
  have hη2 := fun ε (hε : ε > 0) => (hη2' ε hε).mono fun j ⟨A', B', e, h3, h4, _⟩ =>
    (⟨A', B', e, fun i => (h3 i).1, h4⟩ : ∃ (A : Set (S09.SourceLoop (x.finiteMarked j ω).1))
      (B : Set (Occurrence (x.sphere ω).1.1.2)) (e : A ≃ B),
      (∀ i : A, dLoop (loopOf (η j i.val)) (occurrenceLoop (e i).val) < ε) ∧ ∀ i, i ∉ A → (loopOf (η j i)).diameter ≤ ε)
  obtain ⟨i, -, B, -⟩ := ring_barrier H hη1 hη2 h1 h2 hv hv2 fun j => (markedLoop (x.primary.finite j ω)).loop
  have hKc : IsClosed (rawCore (surfaceInput x ω) a) := isClosed_iInter fun _ => isClosed_closure
  have hmass := core_mass H.fine H.spatial H.upper (fun a => isClosed_iInter fun _ => isClosed_closure) a
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  rcases loop_limits (y := (x.sphere ω).1) (η := η) hη2 i V hV with h | ⟨o, ho⟩
  · refine absurd h (barrier_big B hV fun hsub => hmass.ne' ?_)
    rcases hsub.eq_empty_or_singleton with e | ⟨z, e⟩
    · rw [e]; exact measure_empty
    · rw [e]; exact H.sphere.no_atoms z
  obtain ⟨⟨hs, hi⟩, h0⟩ := H.sphere.loops o
  obtain ⟨b, hb⟩ := barrier_side B hV hs hi ho hKc (fun hsub => hmass.ne' (measure_mono_null hsub h0))
    (fun y hy => far_of_upper (H.upper a) hy) (fun y ε hε => by
      filter_upwards [H.fine.full a] with j ⟨c, hc, _⟩
      obtain ⟨q, rfl⟩ := (x.primary.placement ω j).surjective y
      obtain ⟨t, ht⟩ := flags_cover _ q
      refine ⟨_, ?_, by rwa [dist_self]⟩
      by_cases h : range (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t) ⊆ c.disk.cell
      · left
        show _ ∈ finitePrimaryCell x.primary ω j a
        unfold finitePrimaryCell; rw [hc]
        exact mem_image_of_mem _ (h ht)
      · right
        exact mem_image_of_mem _ (mem_iUnion₂.2 ⟨t, ⟨c, hc, h⟩, ht⟩))
  refine ⟨o, b, (P1473.limit_core H a).trans hb, ?_⟩
  set ν : Measure ST1.Sphere := ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) with hν
  set K := rawCore (surfaceInput x ω) a with hK
  set D := S08.sideDomain (occurrenceLoop o) b with hD
  have h1ν : ν univ = 1 := by simp [hν]
  have hlim := flagMass_tendsto H a
  set l := ENNReal.ofReal ((P1160.area (x.primary.limit ω) a).toReal / Real.exp (2 * x.height ω)) with hl
  have hcall : ∀ᶠ j in atTop, ∃ c, finiteCaller (x.primary.finite j ω) a = some c := (H.fine.full a).mono fun j ⟨c, hc, _⟩ => ⟨c, hc⟩
  -- the cells
  have low : l ≤ ν K := limit_stays hw h1ν hKc (H.upper a) hlim (hcall.mono fun j ⟨c, hc⟩ => mass_in hc)
  -- the flags outside
  have high : 1 - l ≤ ν (interior K)ᶜ := by
    refine limit_stays hw h1ν isOpen_interior.isClosed_compl ?_ (ENNReal.Tendsto.sub tendsto_const_nhds hlim (.inl ENNReal.one_ne_top))
      (hcall.mono fun j ⟨c, hc⟩ => mass_out hc)
    exact fun z hz hz' => disjoint_left.1 (Barrier.disjoint B) hz' hz
  have hopen : IsOpen D := P495.sideDomain_open hs hi b
  have hDK : D ⊆ interior K := interior_maximal (hb ▸ subset_closure) hopen
  have up : ν D ≤ l := by
    refine (measure_mono hDK).trans ?_
    have hl1 : l ≤ 1 := low.trans ((measure_mono (subset_univ _)).trans h1ν.le)
    have hν1 : ν (interior K) ≤ 1 := (measure_mono (subset_univ _)).trans h1ν.le
    rw [measure_compl isOpen_interior.measurableSet (measure_ne_top _ _), h1ν] at high
    exact (ENNReal.sub_le_sub_iff_left hν1 ENNReal.one_ne_top).1 high
  have hKD : ν K ≤ ν D := by
    rw [hb, P495.sideDomain_closure hs hi]
    exact (measure_union_le _ _).trans (by rw [h0, add_zero])
  have e : ν D = l := le_antisymm up (low.trans hKD)
  have harea : nodeArea (x.primary.limit ω).tree a = P1160.area (x.primary.limit ω) a := by
    unfold nodeArea P1160.area P1160.val; rw [hv]; rfl
  rw [e, harea, hl, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  exact ENNReal.ofReal_toReal (H.fine.good a).area_top

/-- **`P1822.Gap4`**, from the existence of the tree and the fan theorem of Section 4.8, Theorem 1.1 of Section 2 and Proposition 5.9 of
Section 8. -/
theorem Gap4_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1)
    (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1822.Gap4 := by
  intro κ Ω _ x hx
  filter_upwards [P1473.sound_ae h1 h3 hC h9 hx] with ω H a ha using node_side H ha

end CriticalFK.P1852
#print axioms CriticalFK.P1852.Gap4_of
