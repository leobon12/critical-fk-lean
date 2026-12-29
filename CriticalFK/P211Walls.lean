import CriticalFK.P211Sweeps
import CriticalFK.P208Traces
import CriticalFK.S10StatementsSweepCanonical
import CriticalFK.S10StatementsReconstruction

/-! P211: the canonical clause of D6.6 on the walls, and the assembly. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

theorem system_symm {S T : WallSystem} (h : SameSystem S T) : SameSystem T S :=
  ⟨fun W hW => let ⟨V, hV, hVW⟩ := h.2 W hW; ⟨V, hV, P208.sameWall_symm hVW⟩,
    fun W hW => let ⟨V, hV, hVW⟩ := h.1 W hW; ⟨V, hV, P208.sameWall_symm hVW⟩⟩

theorem child_same {S T : WallSystem} (h : SameSystem S T) {W V : Wall} (hWV : SameWall W V)
    {s : Side} {X : Wall} (hX : DirectChild S W s X) : ∃ Y, DirectChild T V s Y ∧ SameWall X Y := by
  obtain ⟨Y, hY, hXY⟩ := h.1 X hX.1
  refine ⟨Y, ⟨hY, by rw [← hXY.1, ← P208.sameWall_side hWV]; exact hX.2.1, ?_⟩, hXY⟩
  rintro ⟨Z, hZ, hZY, hZs, t, h1, h2⟩
  obtain ⟨Z', hZ', hZZ⟩ := h.2 Z hZ
  refine hX.2.2 ⟨Z', hZ', by rw [hZZ.1, hXY.1]; exact hZY, by
    rw [hZZ.1, P208.sameWall_side hWV]; exact hZs, t, ?_, ?_⟩
  · rw [P208.sameWall_side hZZ, hXY.1]; exact h1
  · rw [P208.sameWall_side hZZ, P208.sameWall_side hWV]; exact h2

theorem carpet_sub {S T : WallSystem} (h : SameSystem S T) {W V : Wall} (hWV : SameWall W V)
    (s : Side) : sideCarpet S W s ⊆ sideCarpet T V s := by
  rintro x ⟨hx, hxc⟩
  refine ⟨by rwa [← P208.sameWall_side hWV], fun hc => hxc ?_⟩
  simp only [mem_iUnion, exists_prop] at hc ⊢
  obtain ⟨Y, hY, t, ht, hxt⟩ := hc
  obtain ⟨X, hX, hYX⟩ := child_same (system_symm h) (P208.sameWall_symm hWV) hY
  exact ⟨X, hX, t, by rw [← P208.sameWall_side hYX, P208.sameWall_side hWV]; exact ht,
    by rw [← P208.sameWall_side hYX]; exact hxt⟩

theorem ff_side (x : PalmSample) (s : Side) : FF (sideNode x.1.1 x.2 s) = sideLayer x s := by
  show twoValued _ (baseMean x.2 s * heightGap) _ _ _ = _
  unfold baseMean
  rw [div_mul_cancel₀ _ P202.heightGap_pos'.ne']
  rfl

/-- The carpets of the determined systems. -/
theorem ae_carpet (hb : U6_1b) (hh : U6_1h) (p : Bool) : ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∀ s,
    pt '' (FF (sideNode J W s)).trace = sideCarpet (walls p J) W s \ {pole} := by
  have h1 : ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs (walls p x.1) W → ∀ s,
      pt '' (FF (sideNode x.1 W s)).trace = sideCarpet (walls p x.1) W s \ {pole} := by
    filter_upwards [(P208.ae_wallCampbell_iff _ fun x : PalmSample => ∀ s,
      pt '' (sideLayer x s).trace = sideCarpet x.1.2 x.2 s \ {pole}).1 (hb p).1.2.2.2.2.2.2.2.2.1,
      (hh p).1.2.1] with x hx hs W hW s
    obtain ⟨V, hV, hVW⟩ := hs.2 W hW
    have h2 := hx V hV s
    rw [← ff_side, (sideNode_same hVW s).1] at h2
    rw [h2, Subset.antisymm (carpet_sub hs hVW s) (carpet_sub (system_symm hs) (P208.sameWall_symm hVW) s)]
  have hK : IsMarkovKernel (wallKernel p) := (hb p).2.2.1
  rw [← (hb p).2.1.2] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with J hJ
  obtain ⟨S, hS⟩ := hJ.exists
  exact hS

theorem mean_int (W : Wall) (s : Side) : ∃ z : ℤ, baseMean W s = z := by
  have h0 := P202.heightGap_pos'
  cases s with
  | left => exact ⟨W.level - 1, by
      simp only [baseMean, Wall.datum, sideHeight, integerHeight, Side.sign]; field_simp; push_cast; ring⟩
  | right => exact ⟨W.level + 1, by
      simp only [baseMean, Wall.datum, sideHeight, integerHeight, Side.sign]; field_simp; push_cast; ring⟩

/-- All live nodes of all sides have the facts. -/
theorem ae_nodes (h1 : U6_1a) (h2 : U6_2a) (h3 : L6_5) (hb : U6_1b) (hh : U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∀ s, IsJordanWindow (sideWindow W s) → ∀ a : List ℕ,
      (P212.run (baseMean W s) (sideNode J W s) a).present = true →
        (P212.run (baseMean W s) (sideNode J W s) a).active = true →
          Nice (P212.run (baseMean W s) (sideNode J W s) a) := by
  have key : ∀ (z : ℤ) (a : List ℕ), ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∀ s,
      IsJordanWindow (sideWindow W s) → (sideNode J W s).mean = z →
        (P212.run z (sideNode J W s) a).present = true → (P212.run z (sideNode J W s) a).active = true →
          Nice (P212.run z (sideNode J W s) a) := fun z a => by
    refine walls_all (q := fun N => N.mean = z → (P212.run z N a).present = true →
      (P212.run z N a).active = true → Nice (P212.run z N a)) ?_ ?_ hb hh p
    · intro Ω _ V h N hh' hV hN
      have hr := hN.run h1.1 hh' z a
      exact P212.meas_imp (measurableSet_eq_fun hN.mean measurable_const)
        (P212.meas_imp (measurableSet_eq_fun hr.pres measurable_const)
          (P212.meas_imp (measurableSet_eq_fun hr.act measurable_const) (meas_nice h1.1 hh' hr hV)))
    · intro V hV d
      exact (P212.nodes_all h1 (P212.jordan_cells h3) z Nice (fun Ω _ V h N hh' hV hN => meas_nice h1.1 hh' hN hV)
        (fun V hV d => ae_nice h1 h2 h3 hV d) a V hV d).mono fun k hk _ => hk
  filter_upwards [ae_all_iff.2 fun z : ℤ => ae_all_iff.2 fun a => key z a] with J hJ W hW s hs a
  obtain ⟨z, hz⟩ := mean_int W s
  rw [hz]
  exact hJ z a W hW s hs hz

theorem ae_ctx (h1 : U6_1a) (h2 : U6_2a) (h3 : L6_5) (h4 : P6_1) : ∀ᵐ J ∂auxiliaryLaw, Ctx J := by
  obtain ⟨hb, hh, -, hg, -⟩ := h4
  filter_upwards [hg, ae_all_iff.2 fun p => P208.selected_liftAtWall_of hb hh p,
    ae_all_iff.2 fun p => ae_carpet hb hh p, ae_all_iff.2 fun p => ae_nodes h1 h2 h3 hb hh p] with J a1 a2 a3 a4
  exact ⟨a1.2.2, fun V W hV hW => (a1.2.1 V W hV hW).1, fun p W hW => (a2 p W hW).1, a3, a4⟩

/-- **D6.6, canonical geometric clause.** -/
theorem D6_6_walls_canonical_of (h1 : S10.U6_1a) (h2 : S10.U6_2a) (h3 : S10.U6_2b) (h4 : S10.L6_5)
    (h5 : S10.P6_1) : S10.D6_6_walls_canonical := by
  have h0 := P202.heightGap_pos'
  filter_upwards [ae_ctx h1 h2 h4 h5, h3] with J C hJ W hW s hs P r hP t ht hlev U c h
  obtain ⟨σ, hσ, hs1, hA⟩ := (hJ W hW s).2 P r hP
  have hσt : σ = t := by
    have : (σ - t) * heightGap = 0 := by rw [sub_mul]; linarith
    linarith [(mul_eq_zero.1 this).resolve_right h0.ne']
  subst hσt
  obtain ⟨b, rfl⟩ : ∃ b, sg b = σ := by
    rcases ht with h | h
    · exact ⟨false, by rw [h]; rfl⟩
    · exact ⟨true, by rw [h]; rfl⟩
  refine ⟨drawn_sub C hW hs hP hA, fun a ha hp hact => ?_⟩
  obtain ⟨m, hm⟩ := ha
  have hS := st_all C hW hs hP hA m a (by omega) hp hact
  have hN : Nice (sweepNode U c h a) := C.nice false W hW s hs a hp hact
  have e1 : ∀ i, sweepNode U c h (a ++ [i]) = nextHalf c (sweepNode U c h a) i := fun i =>
    P214.sweepNode_append_singleton _ _ _ _ _
  have e2 : ∀ i j, sweepNode U c h (a ++ [i, j]) = nextHalf c (nextHalf c (sweepNode U c h a) i) j := fun i j => by
    rw [← e1, ← P214.sweepNode_append_singleton, List.append_assoc]; rfl
  have hn1 : ∀ j, (nextHalf c (sweepNode U c h a) j).present = true →
      (nextHalf c (sweepNode U c h a) j).active = true → Nice (nextHalf c (sweepNode U c h a) j) := fun j => by
    rw [← e1]; exact C.nice false W hW s hs (a ++ [j])
  have hn2 : ∀ j i, (nextHalf c (nextHalf c (sweepNode U c h a) j) i).present = true →
      (nextHalf c (nextHalf c (sweepNode U c h a) j) i).active = true →
        Nice (nextHalf c (nextHalf c (sweepNode U c h a) j) i) := fun j i => by
    rw [← e2]; exact C.nice false W hW s hs (a ++ [j, i])
  obtain ⟨q1, q2, q3⟩ := node_clauses C hW hs hN hS hp hact hn1 hn2
  simp only [IsTerminal, e1, e2]
  exact ⟨q1, q2, q3⟩

/-- **D6.6**, pp. 95–96. -/
theorem D6_6_canonical_of (h1 : S10.U6_1a) (h2 : S10.U6_2a) (h3 : S10.U6_2b) (h4 : S10.L6_5)
    (h5 : S10.P6_1) : S10.D6_6_canonical :=
  ⟨D6_6_kernel_of h1 h2, D6_6_walls_canonical_of h1 h2 h3 h4 h5, D6_6_fan_readout_of h4⟩

end CriticalFK.P211
