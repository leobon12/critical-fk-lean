import CriticalFK.P208Children

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

theorem exists_inner_side {W V : Wall} (hW : W.Valid) (hV : V.Valid)
    {s : Side} (h : V.loop.trace ⊆ W.side s) : ∃ u, V.side u ⊆ W.side s := by
  obtain ⟨z, hz⟩ := (P209.sides hW s).connB.nonempty
  have hzt : z ∉ V.loop.trace := fun ht => (P209.sides hW s).disj.le_bot ⟨h ht, hz⟩
  have hv := P209.wall_sides hV
  rcases (hv.union ▸ hzt : z ∈ V.left ∪ V.right) with hl | hr
  · exact ⟨.right, inner_side_subset hW hV h ⟨z, hz, hl⟩⟩
  · exact ⟨.left, inner_side_subset hW hV h ⟨z, hz, hr⟩⟩

theorem sameWall_sideLayer {J : AuxiliaryField} {S T : WallSystem} {W V : Wall}
    (h : SameWall W V) (s : Side) : sideLayer ((J, S), W) s = sideLayer ((J, T), V) s := by
  unfold sideLayer
  have hw : sideWindow W s = sideWindow V s := by
    simp only [sideWindow, sameWall_side h s]
  simp only [sameWall_datum h s, sameWall_liftAtWall h J]
  rw [hw]

theorem preliminary_carpets (hb : S10.U6_1b) (p : Bool) :
    ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs x.2 W → ∀ s,
      pt '' (sideLayer (x, W) s).trace = sideCarpet x.2 W s \ {pole} :=
  (ae_wallCampbell_iff _ _).mp (hb p).1.2.2.2.2.2.2.2.2.1

/-- The canonical single-system carpet rule survives the independent
conditional experiment without any assertion of wall determination. -/
theorem conditional_pairs_carpets (hb : S10.U6_1b) (p q : Bool) :
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel q)),
      (∀ W, Occurs x.2.1 W → ∀ s,
        pt '' (sideLayer ((x.1, x.2.1), W) s).trace = sideCarpet x.2.1 W s \ {pole}) ∧
      (∀ V, Occurs x.2.2 V → ∀ t,
        pt '' (sideLayer ((x.1, x.2.2), V) t).trace = sideCarpet x.2.2 V t \ {pole}) := by
  let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  let : IsProbabilityMeasure auxiliaryLaw := by
    rw [← (hb p).1.2.1]
    infer_instance
  let : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  let : IsMarkovKernel (wallKernel q) := (hb q).2.1.1
  have hp := preliminary_carpets hb p
  have hq := preliminary_carpets hb q
  rw [← (hb p).2.1.2] at hp
  rw [← (hb q).2.1.2] at hq
  exact (P206.ae_conditional_product_left hp).and (P206.ae_conditional_product_right hq)

/-- Two copies sharing a physical parent share all its direct children.
The two occurrences may use different enumeration slots and side roots. -/
theorem conditional_shared_children (hb : S10.U6_1b) (p q : Bool) :
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel q)),
      ∀ W V, Occurs x.2.1 W → Occurs x.2.2 V → W.loop = V.loop →
        ∀ s X, DirectChild x.2.1 W s X →
          ∃ Y, DirectChild x.2.2 V s Y ∧ SameWall X Y := by
  filter_upwards [conditional_pairs_valid_lifts hb p q,
    conditional_pairs_carpets hb p q,
    conditional_sameWall_of_loop_eq hb p q] with x hx hc he
  intro W V hW hV hWV s X hX
  have hsame := he W V hW hV hWV
  have hcar : sideCarpet x.2.1 W s \ {pole} = sideCarpet x.2.2 V s \ {pole} := by
    rw [← hc.1 W hW s, ← hc.2 V hV s, sameWall_sideLayer hsame]
  obtain ⟨u, hu⟩ := exists_inner_side (hx.1.1.1 W hW).1 (hx.1.1.1 X hX.1).1 hX.2.1
  obtain ⟨Y, v, hY, -, hXY, -⟩ := child_match_of_carpet_eq hx.1.1 hx.2.1 hW hV hX hu
    (sameWall_side hsame s) hcar
  exact ⟨Y, hY, he X Y hX.1 hY.1 hXY⟩

end CriticalFK.P208
