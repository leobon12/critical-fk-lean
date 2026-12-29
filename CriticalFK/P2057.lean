import CriticalFK.P2057Run
import CriticalFK.P1991Twin
import CriticalFK.P1993Plan

/-! P2057: **the same routes to one target in two alike explorations, up to a change of time** (`P1993.Gap4`). The branch of r' is good almost surely (`P1991.Able`); of the moved exploration w only
`Sharp`, `Good` and `Finish` are known, which is enough for `P2057.way`. The targets of w must lie on the circle (`Ends`): this clause is missing in `P1993.Sharp`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2057
open S10 S11
open CriticalFK.I01
open K13 (Met caller quantum source target branchOf Data)
open P1853 (baseOf)
open P231 (GoodNode mv)
open P1552 P1553 P1993
open S04 (autMap)
open S07 (branchPath IsJump jumpComponent sideJump)

/-- The targets lie on the circle. -/
def Ends (D : Data) : Prop := ∀ n, Met D.1 n → ∀ k, target D.1 n k ∈ S04.boundaryCircle

/-- A curve in the closed disk is continuous if its image under an embedding of the closed disk is. -/
theorem cont_of {f : ℂ → Sph} (hf : Continuous f) (hi : InjOn f (closure IGBlueprint.D)) {T : ℝ≥0 → ℂ} (hT : ∀ u, ‖T u‖ ≤ 1) {S : Set ℝ≥0}
    (h : ContinuousOn (fun u => f (T u)) S) : ContinuousOn T S := by
  rw [P112.closureD] at hi
  let φ : Metric.closedBall (0 : ℂ) 1 → Sph := fun z => f z
  have hφ : IsClosedEmbedding φ := (hf.comp continuous_subtype_val).isClosedEmbedding fun x y e => Subtype.ext (hi x.2 y.2 e)
  let T' : S → Metric.closedBall (0 : ℂ) 1 := fun u => ⟨T u, mem_closedBall_zero_iff.2 (hT _)⟩
  have h1 : Continuous T' := hφ.isEmbedding.continuous_iff.2 (continuousOn_iff_continuous_domRestrict.1 h)
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h1)

theorem jump_start (v : S07.CornerPath) (a : S07.Side) : sideJump v a 0 = 0 := by
  unfold sideJump S07.sideLeft
  rw [leftLim_eq_of_eq_bot _ (by simp), sub_self]

/-- No piece without a jump. -/
theorem piece_none {D : Data} {n j : ℕ} (hM : S07.MatchedJumps (branchOf D.1 n j)) {σ : S07.Side} {u : ℝ≥0} (h : ¬IsJump (branchPath (branchOf D.1 n j)) (u,σ)) :
    piece D n j σ u = ∅ := by
  unfold piece
  cases e : jumpComponent (branchOf D.1 n j) u σ with
  | none => rfl
  | some x =>
    obtain ⟨m, h1, h2, h3⟩ := P1864.component_spec e
    obtain ⟨a, a1, a2, -⟩ := hM.1 m x h1
    obtain rfl := P1991.toBool_inj (a1.trans h3)
    exact absurd (h2 ▸ a2) h

/-- **The ways of two alike explorations.** -/
theorem ways {U V W P : Window} {w : Full} {A : Visits} {w' : Full} {A' : Visits} (hs : Sharp w.2) (he : Ends w.2) (h' : P1991.Able (w'.1.1,w'.2)) (hg : Good w A) (hf : Finish w A)
    (hPW : points P ⊆ points W) (al : Alike U V W w A w') : Ways P w A w' A' := by
  intro n hv _ hP j k haim
  have hn : Met w.2.1 n := by obtain ⟨b, rfl⟩ := hv; exact P1991.tour_met hg.tour.1 b
  have o : P1853.Over (w.1.1,w.2) (w'.1.1,w'.2) := ⟨al.signed.symm, al.root.symm⟩
  have hn' : Met w'.2.1 n := (P1853.met_over o n).1 hn
  have v := hs.charts n hn
  have f1 := P1864.fits_of v
  have f2 := h'.known.facts.fits n hn'
  have p := hs.reads n hn
  have p' := (h'.known.facts.read n hn').1
  have G := hs.nodes n j hn (he n hn j)
  have G' := h'.node hn' k
  have R' := h'.ready n k hn'
  have ce : caller w'.2.1 n = caller w.2.1 n := (P1853.caller_over o n).symm
  have hb' : branchOf w'.2.1 n k = S44.branchInField (((quantum w'.2.1 n).disk,source w'.2.1 n),target w'.2.1 n k) ((caller w.2.1 n).node.mean * heightGap)
      (unitScalar K13.depth (baseOf w'.2) 0 n) := by rw [← ce]; rfl
  dsimp only at f2 p' G' R'
  have M' : S07.MatchedJumps (branchOf w'.2.1 n k) := G'.matched
  have hin := fun u σ x hx => P1991.piece_in G' (u := u) (σ := σ) (x := x) hx
  rw [hb'] at R'
  rw [ce] at f2 p' G'
  obtain ⟨B, hB⟩ := P231.exists_relative f2 f1
  have e := P231.reading_eq f1 f2 hB 0 le_rfl le_rfl (c := 0) (by rw [P231.Q_nil]; exact p) (by rw [P231.Q_nil]; exact p') (by rw [IGBlueprint.Lib.N25_2Pin.shift_zero])
  have hJ : unitScalar K13.depth (baseOf w'.2) 0 n = mv B (unitScalar K13.depth (baseOf w.2) 0 n) := by
    rw [e, IGBlueprint.Lib.N25_2Pin.shift_zero]
    unfold MoT.chg; rw [P231.corr_zero]
  have hW : (region w.2 n ∩ onSphere W).Nonempty := hP.mono (inter_subset_inter_right _ (image_mono hPW))
  have ms : autMap B (source w'.2.1 n) = source w.2.1 n := P1864.mark_change v hB G.marks.1 G'.marks.1 (al.source n hv hW).symm
  have mt : autMap B (target w'.2.1 n k) = target w.2.1 n j := P1864.mark_change v hB G.marks.2.1 G'.marks.2.1 haim
  have in1 : ∀ u, ‖(branchOf w.2.1 n j).exploration.geometry.trunk u‖ ≤ 1 := fun u => P100.trace_le G.sound.fin.fair G.marks _
  have hc := cont_of (quantum w.2.1 n).continuous_embed v.2.1 in1 (hg.level.cont n hv j)
  have hi : InjOn (branchOf w.2.1 n j).exploration.geometry.trunk {u | (u : ℝ≥0∞) < life w.2 n j} := fun s hs t ht k =>
    hg.level.inj n hv j hs ht (congrArg (quantum w.2.1 n).embed k)
  obtain ⟨Θ, R⟩ := way G G' R' hJ ms mt (hf.finite n hv j) hc hi
  have R : P1991.SameRun B (branchOf w.2.1 n j) (branchOf w'.2.1 n k) Θ := by rw [hb']; exact R
  have hB' : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, P701.affineSphere 0 1 ((quantum w'.2.1 n).embed v) = (quantum w.2.1 n).embed (autMap B v) := fun v hv => by
    rw [P701.affine_id]; exact hB.2.2 v hv
  have F := P1991.follows_of (D := w.2) (D' := w'.2) one_ne_zero hB' R hin
  have T0 : Θ 0 = 0 := by have := Θ.map_bot; rwa [bot_eq_zero] at this
  refine ⟨Θ, fun u => ⟨(F.life u).symm, fun hu => ⟨?_, fun σ => ?_⟩⟩⟩
  · have := F.track u hu
    rw [P701.affine_id] at this
    exact this.symm
  · have hj : (0 < jump w.2 n j σ u ↔ 0 < jump w'.2 n k σ (Θ u)) ∧ (jump w.2 n j σ u < 0 ↔ jump w'.2 n k σ (Θ u) < 0) := by
      rcases eq_or_ne u 0 with rfl | h0
      · rw [T0]; unfold P1552.jump; rw [jump_start, jump_start]; exact ⟨Iff.rfl, Iff.rfl⟩
      · obtain ⟨a, b⟩ := F.jump u σ (pos_iff_ne_zero.2 h0) hu
        exact ⟨a.symm, b.symm⟩
    refine ⟨hj.1, hj.2, ?_⟩
    by_cases h : jump w.2 n j σ u = 0
    · have h2 : jump w'.2 n k σ (Θ u) = 0 := by
        rw [h] at hj
        exact le_antisymm (not_lt.1 fun k => lt_irrefl _ (hj.1.2 k)) (not_lt.1 fun k => lt_irrefl _ (hj.2.2 k))
      rw [piece_none G.matched fun k => k.2.2 h, piece_none M' fun k => k.2.2 h2]
    · have h0 : 0 < u := pos_iff_ne_zero.2 fun e => h (by subst e; exact jump_start _ _)
      have := F.piece u σ h0 hu h
      rw [P701.affine_id] at this
      exact this.symm

/-- **`P1993.Gap4`, repaired**: the targets of w lie on the circle. -/
theorem Gap4_ends (hJ : CriticalFK.S44.R_jumpNodes) (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3)
    (h57 : CriticalFK.S07.P5_7_repaired) (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) :
    P1993.Twins (fun _ _ _ w _ _ _ => Ends w.2) fun _ P _ => P1993.Ways P := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy _ _ _ _ _ q q' hq hq' z a ha U V W P Q _ _ hPW _ _ _
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  have := K13.surface_finite hy.1
  have oy := K13.surface_onSphere hy.1
  have hY := P1992.lower hF hy.1 hq' (P1991.able_ae hJ hC h6 ⟨h53, h53', h57, mixed, dense, clock⟩ oy hq')
  refine ⟨univ, _, ae_of_all _ fun _ => mem_univ _, hY, fun r _ r' hr' w hM A A' hg hf _ _ al he => ?_⟩
  exact ways hM.sharp he hr' hg hf hPW al

/-- `P1993.Gap4`, as soon as `P1993.Sharp` gives the missing clause. -/
theorem Gap4_of_ends (hE : ∀ D : Data, Sharp D → Ends D) (hJ : CriticalFK.S44.R_jumpNodes) (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (h53 : CriticalFK.S07.P5_3)
    (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired) (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) :
    P1993.Gap4 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t h1 h2 h3 h4 h5 h6' h7 q q' hq hq' z a ha U V W P Q a1 a2 a3 a4 a5 a6
  obtain ⟨S, S', b1, b2, b3⟩ := Gap4_ends hJ hC h6 h53 h53' h57 mixed dense clock κ κ' Ω Ω' x y T T' F F' L N t h1 h2 h3 h4 h5 h6' h7 q q' hq hq' z a ha U V W P Q a1 a2 a3 a4 a5 a6
  exact ⟨S, S', b1, b2, fun r hr r' hr' w hM A A' g f g' f' al _ => b3 r hr r' hr' w hM A A' g f g' f' al (hE _ hM.sharp)⟩

end CriticalFK.P2057
#print axioms CriticalFK.P2057.Gap4_ends
#print axioms CriticalFK.P2057.Gap4_of_ends
