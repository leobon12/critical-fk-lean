import CriticalFK.P1761Walls
import CriticalFK.P706Final
import CriticalFK.P614Whole
import CriticalFK.P1166Unsigned

/-! P1761: `SmallWalls` proved. The inversion at z carries loops around large balls to loops around z in small balls. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint Metric
open scoped Classical
namespace CriticalFK.P1761
open I01 S10
open ST3 (LoopCollection Occurrence occurrenceLoop mapCollection)

/-- A loop which separates z from the complement of the ball of radius r around z. -/
def Rings (z : ℂ) (r : ℝ) (Γ : LoopCollection) : Prop :=
  ∃ i : Occurrence Γ, pt z ∉ closure (connectedComponentIn (occurrenceLoop i).traceᶜ pole) ∧
    pole ∈ connectedComponentIn (occurrenceLoop i).traceᶜ pole ∧
    ∀ w : ℂ, r ≤ dist w z → pt w ∈ connectedComponentIn (occurrenceLoop i).traceᶜ pole

theorem rings_of_encloses {z : ℂ} {m : ℕ} (hm : 0 < m) {Γ : LoopCollection}
    (h : P706.Encloses (mapCollection (Lib.SphereTopology.toPole z) Γ) m) : Rings z (1 / m) Γ := by
  set f := Lib.SphereTopology.toPole z with hf
  obtain ⟨j, h1, h2⟩ := h
  obtain ⟨e, he⟩ := ST3.mapCollection_spec f Γ
  obtain ⟨i, rfl⟩ := e.surjective j
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hfp : f pole = pt 0 := rfl
  have hfz : f (pt z) = pole := Lib.SphereTopology.toPole_self z
  have h0 : pt 0 ∈ (occurrenceLoop (e i)).traceᶜ :=
    connectedComponentIn_subset _ _ (h2 ⟨0, mem_closedBall_self hm0.le, rfl⟩)
  have hp : pole ∈ (occurrenceLoop i).traceᶜ := by
    intro hp
    apply h0
    rw [he, P38.loop_map_trace, ← hfp]
    exact mem_image_of_mem f hp
  have hC : connectedComponentIn (occurrenceLoop (e i)).traceᶜ (pt 0) =
      f '' connectedComponentIn (occurrenceLoop i).traceᶜ pole := by
    rw [f.image_connectedComponentIn hp, image_compl_eq f.bijective, he, P38.loop_map_trace, hfp]
  rw [hC] at h1 h2
  refine ⟨i, fun hz => h1 ?_, mem_connectedComponentIn hp, fun w hw => ?_⟩
  · rw [← f.image_closure]
    exact ⟨pt z, hz, hfz⟩
  · have hd : 0 < dist w z := lt_of_lt_of_le (by positivity) hw
    have hne : w - z ≠ 0 := sub_ne_zero.2 (dist_pos.1 hd)
    have hfw : f (pt w) = pt (w - z)⁻¹ := by
      rw [hf, Lib.SphereTopology.toPole_apply_pt, Lib.SphereTopology.invert_pt_of_ne hne]
    have : pt (w - z)⁻¹ ∈ f '' connectedComponentIn (occurrenceLoop i).traceᶜ pole := by
      refine h2 ⟨_, ?_, rfl⟩
      rw [mem_closedBall_zero_iff, norm_inv, ← dist_eq_norm]
      calc (dist w z)⁻¹ ≤ (1 / (m : ℝ))⁻¹ := inv_anti₀ (by positivity) hw
        _ = m := by simp
    rw [← hfw] at this
    exact f.injective.mem_set_image.1 this

/-- A wall whose loop rings z is a whole wall around z in the open ball. -/
theorem around_of_ring {J : AuxiliaryField} {W : S10.Wall} {z : ℂ} {r : ℝ} {n : ℕ} (hr : r < 1 / ((n : ℝ) + 1))
    (hW : Occurs (walls false J) W) (hv : W.Valid)
    (h1 : pt z ∉ closure (connectedComponentIn W.loop.traceᶜ pole))
    (h2 : pole ∈ connectedComponentIn W.loop.traceᶜ pole)
    (h3 : ∀ w : ℂ, r ≤ dist w z → pt w ∈ connectedComponentIn W.loop.traceᶜ pole) :
    P545.Walled {z} (win z n) J := by
  have hs := P209.wall_sides hv
  obtain ⟨b, hb⟩ : ∃ b : Bool, connectedComponentIn W.loop.traceᶜ pole = W.side (if b then .right else .left) := by
    rcases (hs.union ▸ connectedComponentIn_subset _ _ h2 : pole ∈ W.left ∪ W.right) with hl | hr
    · exact ⟨false, hs.compA hl⟩
    · exact ⟨true, hs.symm.compA hr⟩
  have key : ∀ A B : Set Sph, P209.TwoSides W.loop.trace A B → connectedComponentIn W.loop.traceᶜ pole = A →
      pole ∉ closure B ∧ closure B ∪ W.loop.trace ⊆ pt '' points (win z n) ∧
        ∃ δ > (0 : ℝ), ∀ x ∈ ({z} : Set ℂ), pt '' closedBall x δ ⊆ B := by
    intro A B hAB hA
    rw [hA] at h1 h2 h3
    have hd : Disjoint A (closure B) := hAB.disj.closure_right hAB.openA
    have hsub : closure B ⊆ pt '' points (win z n) := by
      intro x hx
      have hxA : x ∉ A := fun h => disjoint_left.1 hd h hx
      induction x using OnePoint.rec with
      | infty => exact absurd h2 hxA
      | coe w =>
        refine ⟨w, ?_, rfl⟩
        have : dist w z < r := not_le.1 fun h => hxA (h3 w h)
        exact mem_ball.2 (this.trans hr)
    refine ⟨fun h => disjoint_left.1 hd h2 h, union_subset hsub (hAB.clB.trans hsub), ?_⟩
    have hz : pt z ∈ B := by
      have : pt z ∈ W.loop.traceᶜ := fun h => h1 (hAB.clA h)
      rw [← hAB.union] at this
      exact this.resolve_left fun h => h1 (subset_closure h)
    obtain ⟨δ, hδ, hB⟩ := nhds_basis_closedBall.mem_iff.1 ((hAB.openB.preimage OnePoint.continuous_coe).mem_nhds hz)
    refine ⟨δ, hδ, fun x hx => ?_⟩
    rw [mem_singleton_iff.1 hx]
    exact image_subset_iff.2 hB
  cases b with
  | false => exact ⟨W, false, hW, hv, key _ _ hs hb⟩
  | true => exact ⟨W, true, hW, hv, key _ _ hs.symm hb⟩

/-- **SmallWalls**, from Proposition 6.1 and the two whole-plane inputs. -/
theorem smallWalls (h6 : S10.P6_1) (hw : S43.WholePlane) (hm : S43.WholePlaneMobius) : SmallWalls := by
  obtain ⟨ν, hν, hlaw⟩ := P868.Gap1_of h6
  have hinv : P706.MobiusInvariant ν := hm ν hν
  have hs := (hw.2 ν hν).2.1
  have hn := (hw.2 ν hν).2.2
  have henc := P871.Gap4_of ν hinv (P870.Gap3_of ν hs hn (P869.Gap2_of ν hs hinv) hinv)
  intro z
  refine ae_all_iff.2 fun n => ?_
  have hring : ∀ᵐ Γ ∂(ν : Measure LoopCollection), Rings z (1 / ((n + 2 : ℕ) : ℝ)) Γ := by
    have he : (ν : Measure LoopCollection).map (mapCollection (Lib.SphereTopology.toPole z)) = ν :=
      congrArg (fun μ : ProbabilityMeasure LoopCollection => (μ : Measure LoopCollection)) (P614.toPole_law_invariant hm hν z)
    have ht := ae_of_ae_map (ST3.mapCollection_continuous (Lib.SphereTopology.toPole z)).measurable.aemeasurable
      (he.symm ▸ henc (n + 2))
    exact ht.mono fun Γ h => rings_of_encloses (by omega) h
  have hb := h6.1
  have hh := h6.2.1
  let : IsProbabilityMeasure (preliminaryLaw false) := (hb false).1.1
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let : Nonempty WallSample := ⟨(reduceField commonPeriod 0, fun _ => none)⟩
  have hpre := ae_of_ae_map (hb false).1.2.2.2.1.aemeasurable (hlaw.symm ▸ hring)
  have hgood : ∀ᵐ x ∂preliminaryLaw false, P545.Walled {z} (win z n) x.1 := by
    filter_upwards [hpre, (hb false).1.2.2.1, (hh false).1.2.1] with x ⟨i, h1, h2, h3⟩ hv hsame
    obtain ⟨W, hW, hWi⟩ := P706.occurrence_wall hv.2 i
    obtain ⟨V, hV, hWV⟩ := hsame.1 W hW
    have hl : occurrenceLoop i = V.loop := hWi.symm.trans hWV.1
    rw [hl] at h1 h2 h3
    have hvalid : V.Valid := by
      have := (hv.1.1 W hW).1
      exact P208.sameWall_valid hWV this
    refine around_of_ring ?_ hV hvalid h1 h2 h3
    exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  rw [← (hb false).1.2.1]
  exact Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_fst hgood

end CriticalFK.P1761
#print axioms CriticalFK.P1761.smallWalls
