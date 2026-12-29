import CriticalFK.P475Const

/-! P475, part 16: **geometry and constants at the nodes**: `S44.NodeGeometry` for the recursive coupling, and the second and third clause of
`S44.JumpNodes`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (freshMarked Node freshTreeUniforms RecursiveInput LaunchState)
open S44 (levelLaw critLaw cutConst inheritedConstant GoodMarks)

/-- The inputs of the induction along the tree; all are named statements of S43, S44 which come before. -/
structure Inp : Prop where
  tv : S43.U6_1a
  trunk : S44.Q13_trunk
  map : S44.CritMap_exists
  tour : S44.TourUnique
  transport : S44.Q13_transport
  loops : S44.Q13_loops
  fresh : S44.Q13_fresh
  cut : S44.P5_3
  back : S44.Q17_return

variable {pk : Pick} {ρ : Measure ℝ} [IsFiniteMeasure ρ] {μ : Measure S05.D} [IsFiniteMeasure μ]

theorem Inp.reg (I : Inp) : Always Reg := always_reg I.tv I.trunk I.map I.tour I.transport I.loops I.cut I.back

/-- A property which almost surely holds for the free field with fixed marks holds at every regular input. -/
theorem always_quad {R : Set (ℝ × ℂ × ℂ × Fld dWin)} (mR : MeasurableSet R)
    (hR : ∀ b x y, GoodMarks x y → ∀ᵐ J ∂levelLaw b, (b, x, y, J) ∈ R) :
    Always fun b d u J => (b, d.2, (freshMarked d u).2, J) ∈ R := by
  intro ρ _ hρ μ _ hn b
  have mf : Measurable fun w : S05.D × (ℝ × Fld dWin) => freshMarked w.1 w.2.1 := P229.measurable_fresh.comp (measurable_fst.prodMk measurable_snd.fst)
  have mq : Measurable fun w : S05.D × (ℝ × Fld dWin) => (b, w.1.2, (freshMarked w.1 w.2.1).2, w.2.2) :=
    measurable_const.prodMk (measurable_fst.snd.prodMk (mf.snd.prodMk measurable_snd.snd))
  have := level_prob b
  refine (Measure.ae_prod_iff_ae_ae (mq mR)).2 ((hn.ok hρ).mono fun d hd => ?_)
  have m1 : MeasurableSet {v : ℝ × Fld dWin | (b, d.2, (freshMarked d v.1).2, v.2) ∈ R} := measurable_prodMk_left (x := d) (mq mR)
  exact (Measure.ae_prod_iff_ae_ae m1).2 (un_ae.mono fun u hu => hR b _ _ (ok_marks hd hu))

theorem Always.and {Q Q' : ℝ → S05.D → ℝ → Fld dWin → Prop} (h : Always Q) (h' : Always Q') : Always fun b d u J => Q b d u J ∧ Q' b d u J :=
  fun ρ _ hρ μ _ hn b => (h ρ hρ μ hn b).and (h' ρ hρ μ hn b)

/-- **Regular inputs with a further property at all nodes.** -/
theorem Inp.nodes (I : Inp) (hpk : ∀ b k ch, pk b k = some ch → ∃ n, b.exploration.offspring n = some ch)
    {Q : ℝ → S05.D → ℝ → Fld dWin → Prop} (hQ : Always Q) (hρ : ∀ᵐ l ∂ρ, 0 < l) (hn : Near ρ μ) (b : ℝ) :
    ∀ᵐ w ∂Lw μ b, ∀ v st, nd pk b w v = some st → From (fun b d u J => Reg b d u J ∧ Q b d u J) st :=
  ae_all_iff.2 fun v => ae_nodes I.tv I.trunk I.map I.tour I.transport I.fresh I.cut hpk (I.reg.and hQ) (fun _ _ _ _ h => h.1.const) v ρ hρ μ hn b

theorem num_pick : ∀ b k ch, byNum b k = some ch → ∃ n, b.exploration.offspring n = some ch := fun _ k _ h => ⟨k, h⟩

theorem jump_pick : ∀ b k ch, S11.jumpChild b k = some ch → ∃ n, b.exploration.offspring n = some ch := by
  intro b k ch h
  obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨n, hn⟩

theorem near_K {s : ℝ} (hs : 0 < s) : Near (Measure.dirac s) (S05.K 2 s) := by
  have h : ∀ᵐ l ∂Measure.dirac s, 0 < l := (ae_dirac_iff measurableSet_Ioi).2 hs
  have := near_mix h
  rwa [Measure.dirac_bind meas_K] at this

/-- **`NodeGeometry`**, for every coupling with the right input. -/
theorem nodeGeometry (I : Inp) {s c : ℝ} (hs : 0 < s) {Q : Measure (RecursiveInput × ST3.LoopCollection)}
    (hQ : Q.map Prod.fst = S07.recursiveInputLaw s c) : S44.NodeGeometry Q c := by
  intro R hR
  have hF : IsFiniteMeasure (S05.K 2 s) := ⟨(P101.K_le (Or.inr rfl) s).trans_lt ENNReal.one_lt_top⟩
  have h0 : ∀ᵐ l ∂Measure.dirac s, 0 < l := (ae_dirac_iff measurableSet_Ioi).2 hs
  -- a Borel set of geometries
  obtain ⟨S, S0, mS, hS⟩ := hR.exists_measurable_mem
  have mG : Measurable fun p : ℝ × ℂ × ℂ × Fld dWin => (S44.signedExplorationFamily p).geometry :=
    (show Measurable fun r : S07.SignedRecord => r.geometry from (comap_measurable _).fst).comp I.transport.1
  have hA := always_quad (R := {p | (S44.signedExplorationFamily p).geometry ∈ S}) (mG mS) fun b x y hd => by
    obtain ⟨m, e⟩ := geo_law I.transport b hd
    exact ae_pull m e S0
  have h := I.nodes num_pick hA h0 (near_K hs) c
  rw [show Lw (S05.K 2 s) c = S07.recursiveInputLaw s c from rfl, ← hQ] at h
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with w hw v st hst
  obtain ⟨d, u, e, -, h2⟩ := hw v st (by rw [← tree_nd]; exact hst)
  refine hS _ ?_
  have e2 : S44.nodeSample st = S44.signedSample st.constant (freshMarked d u, st.auxiliary) := by
    unfold S44.nodeSample; rw [e]; rfl
  rw [e2]; exact h2

/-- **The second and the third clause of `JumpNodes`.** -/
theorem jumpNodes_fields (I : Inp) (hρ : S44.LengthLaw ρ) (c : ℝ) :
    (∀ R : Set (ℝ × ℂ × ℂ × Fld dWin), MeasurableSet R →
      (∀ b x y, GoodMarks x y → ∀ᵐ J ∂gffLaw dWin (fun _ => b), (b, x, y, J) ∈ R) →
      ∀ᵐ w ∂S44.treeMix ρ c, ∀ a st, S44.nodeAt c a w = some st →
        (st.constant, st.branch.parent.disk.2, st.branch.parent.target, st.auxiliary) ∈ R) ∧
    ∀ᵐ w ∂S44.treeMix ρ c, ∀ a st, S44.nodeAt c a w = some st → ∀ j ch, st.branch.exploration.offspring j = some ch →
      inheritedConstant st ch = cutConst st.constant ch := by
  have := level_prob c
  have e : MeasurePreserving (fun w : (S05.D × Fld dWin) × (Node → ℝ) => (w.1.1, w.1.2, w.2)) (S44.treeMix ρ c) (Lw (ρ.bind (S05.K 2)) c) :=
    measurePreserving_prodAssoc (ρ.bind (S05.K 2)) (levelLaw c) freshTreeUniforms
  refine ⟨fun R mR hR => ?_, ?_⟩
  · filter_upwards [e.quasiMeasurePreserving.ae (I.nodes jump_pick (always_quad mR hR) hρ.2 (near_mix hρ.2) c)] with w hw a st hst
    obtain ⟨d, u, e1, -, h2⟩ := hw a st (by rw [← jump_nd]; exact hst)
    rw [e1]; exact h2
  · have ht : Always fun _ _ _ _ => True := fun _ _ _ _ _ _ _ => ae_of_all _ fun _ => trivial
    filter_upwards [e.quasiMeasurePreserving.ae (I.nodes jump_pick ht hρ.2 (near_mix hρ.2) c)] with w hw a st hst j ch hc
    obtain ⟨d, u, e1, h2, -⟩ := hw a st (by rw [← jump_nd]; exact hst)
    have h3 := h2.const j ch (by rw [e1] at hc; exact hc)
    have e2 : inheritedConstant st ch = inheritedConstant (S44.initialLaunch (freshMarked d u) st.constant st.auxiliary) ch := by
      unfold S44.inheritedConstant; rw [e1]; rfl
    rw [e2]; exact h3

end CriticalFK.P475
