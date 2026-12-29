import CriticalFK.P220SideLaw
import CriticalFK.P220Pole
import CriticalFK.P202Loops
import CriticalFK.S10StatementsGraph
import CriticalFK.P220Relative

/-! The almost sure facts about one auxiliary field which the shield construction reads. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P220
open S10

theorem sameWall_side {W V : Wall} (h : SameWall W V) (s : Side) : V.side s = W.side s := by
  cases s with
  | left => exact h.2.1.symm
  | right => show V.loop.traceᶜ \ V.left = W.loop.traceᶜ \ W.left; rw [h.1, h.2.1]

theorem sameWall_symm {W V : Wall} (h : SameWall W V) : SameWall V W :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem sameSystem_symm {S T : WallSystem} (h : SameSystem S T) : SameSystem T S :=
  ⟨fun W hW => let ⟨V, hV, hVW⟩ := h.2 W hW; ⟨V, hV, sameWall_symm hVW⟩,
    fun W hW => let ⟨V, hV, hVW⟩ := h.1 W hW; ⟨V, hV, sameWall_symm hVW⟩⟩

theorem directChild_same {S T : WallSystem} (h : SameSystem S T) {W V : Wall} (hWV : SameWall W V)
    {s : Side} {X : Wall} (hX : DirectChild S W s X) : ∃ Y, DirectChild T V s Y ∧ SameWall X Y := by
  obtain ⟨Y, hY, hXY⟩ := h.1 X hX.1
  refine ⟨Y, ⟨hY, by rw [← hXY.1, sameWall_side hWV]; exact hX.2.1, ?_⟩, hXY⟩
  rintro ⟨Z, hZ, hZY, hZs, t, h1, h2⟩
  obtain ⟨Z', hZ', hZZ⟩ := h.2 Z hZ
  refine hX.2.2 ⟨Z', hZ', by rw [hZZ.1, hXY.1]; exact hZY, by
    rw [hZZ.1, ← sameWall_side hWV]; exact hZs, t, ?_, ?_⟩
  · rw [← sameWall_side hZZ, hXY.1]; exact h1
  · rw [← sameWall_side hZZ, ← sameWall_side hWV]; exact h2

theorem sideCarpet_sub {S T : WallSystem} (h : SameSystem S T) {W V : Wall} (hWV : SameWall W V)
    (s : Side) : sideCarpet S W s ⊆ sideCarpet T V s := by
  rintro x ⟨hx, hxc⟩
  refine ⟨by rwa [sameWall_side hWV], fun hc => hxc ?_⟩
  simp only [mem_iUnion, exists_prop] at hc ⊢
  obtain ⟨Y, hY, t, ht, hxt⟩ := hc
  obtain ⟨X, hX, hYX⟩ := directChild_same (sameSystem_symm h) (sameWall_symm hWV) hY
  exact ⟨X, hX, t, by rw [sameWall_side hYX, ← sameWall_side hWV]; exact ht,
    by rw [sameWall_side hYX]; exact hxt⟩

/-- A statement about the counted walls of the preliminary sample, which does not depend on the
encoding, holds for all walls of the determined system. -/
theorem ae_walls (hb : U6_1b) (hh : U6_1h) (p : Bool)
    {R : AuxiliaryField → WallSystem → Wall → Prop}
    (hR : ∀ J S T W V, SameSystem S T → SameWall W V → R J S W → R J T V)
    (h : ∀ᵐ x ∂wallCampbell (preliminaryLaw p), R x.1.1 x.1.2 x.2) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → R J (walls p J) W := by
  have h1 : ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs (walls p x.1) W → R x.1 (walls p x.1) W := by
    filter_upwards [(P208.ae_wallCampbell_iff _ fun x => R x.1.1 x.1.2 x.2).1 h, (hh p).1.2.1]
      with x hx hs W hW
    obtain ⟨V, hV, hVW⟩ := hs.2 W hW
    exact hR _ _ _ _ _ hs hVW (hx V hV)
  have hK : IsMarkovKernel (wallKernel p) := (hb p).2.2.1
  rw [← (hb p).2.1.2] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with J hJ
  obtain ⟨S, hS⟩ := hJ.exists
  exact hS

/-- The carpet on the side `s` is bounded, and nowhere dense in the side. -/
def ThinCarpet (S : WallSystem) (W : Wall) (s : Side) : Prop :=
  Bornology.IsBounded (pt ⁻¹' sideCarpet S W s) ∧
    ∀ O : Set ℂ, IsOpen O → (∃ z ∈ O, pt z ∈ W.side s) →
      ∃ z ∈ O, pt z ∈ W.side s ∧ pt z ∉ sideCarpet S W s

theorem liftAtWall_same {J : AuxiliaryField} {W V : Wall} (h : SameWall W V) :
    LiftAtWall J V = LiftAtWall J W := by
  funext k
  have h1 : ∀ s, sideChart V s = sideChart W s := fun s => by
    unfold sideChart; rw [sameWall_side h]
  have h2 : ∀ s, V.datum s = W.datum s := fun s => by unfold Wall.datum; rw [h.2.2]
  unfold LiftAtWall
  simp only [h1, h2]

/-- What the construction reads from one field. -/
structure Nice (J : AuxiliaryField) : Prop where
  valid : ∀ p, ValidSystem p (walls p J)
  even_odd : CompatibleSystem J (walls true J) (walls false J)
  noPole : ∀ p W, Occurs (walls p J) W → pole ∉ W.loop.trace
  thin : ∀ W, Occurs (walls false J) W → ∀ s, ThinCarpet (walls false J) W s
  lift : ∀ W, Occurs (walls false J) W → LiftAtWall J W (liftAtWall J W)
  nonempty : ∃ W, Occurs (walls false J) W
  reach : ∀ W, Occurs (walls false J) W → ∀ s : Side, IsJordanWindow (sideWindow W s) →
    ∀ L, (graphAt J W s).vertex L → graphDistance (graphAt J W s) L < ⊤
  approx : ∀ W, Occurs (walls false J) W → ∀ s : Side, IsJordanWindow (sideWindow W s) →
    OrderedApproximation (graphAt J W s)

theorem ae_occurs (h : S02.CLE4SphereLaw) (hb : U6_1b) (p : Bool) :
    ∀ᵐ x ∂preliminaryLaw p, ∃ W, Occurs x.2 W := by
  obtain ⟨hP, -, hval, hum, ⟨ν, hν, hQν⟩, -⟩ := (hb p).1
  obtain rfl := h.2.1 ν hν
  have h1 : (ST3.cle4Law : Measure ST3.LoopCollection) {ST3.emptyCollection} = 0 := h.2.2.2.2
  have hm : MeasurableSet ({ST3.emptyCollection} : Set ST3.LoopCollection) :=
    measurableSet_singleton _
  rw [← hQν, Measure.map_apply hum hm] at h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, hval] with x hx hv
  by_contra hno
  apply hx
  show unmarked x.2 = ST3.emptyCollection
  have h2 : ∀ L, (unmarked x.2).multiplicity L = 0 := fun L => by
    have h3 := hv.2 L
    have h4 : {n | ∃ W, x.2 n = some W ∧ W.loop = L.val} = ∅ :=
      eq_empty_of_forall_notMem fun n ⟨W, hn, _⟩ => hno ⟨W, n, hn⟩
    rw [h4, Set.encard_empty] at h3
    exact_mod_cast h3
  cases hu : unmarked x.2 with
  | mk m f =>
    rw [hu] at h2
    have : m = fun _ => 0 := funext h2
    subst this
    rfl

theorem ae_nice (h0 : S02.CLE4SphereLaw) (h1 : U6_1a) (h2 : P6_1) (h3 : L6_9) :
    ∀ᵐ J ∂auxiliaryLaw, Nice J := by
  have hb := h2.1
  have hh := h2.2.1
  have hpole : ∀ p, ∀ᵐ x ∂wallCampbell (preliminaryLaw p), pole ∉ x.2.loop.trace := fun p =>
    (P208.ae_wallCampbell_iff _ fun x => pole ∉ x.2.loop.trace).2
      (ae_no_pole h0 hb (P202.U6_1c_loops_of h1 hb) p)
  have a1 : ∀ p, ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → pole ∉ W.loop.trace := fun p =>
    ae_walls hb hh p (R := fun _ _ W => pole ∉ W.loop.trace)
      (fun _ _ _ _ _ _ h h' => by rwa [← h.1]) (hpole p)
  have a2 : ∀ s, ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W →
      ThinCarpet (walls false J) W s := fun s => by
    refine ae_walls hb hh false (R := fun _ S W => ThinCarpet S W s) ?_ ?_
    · intro _ S T W V hST hWV hT
      have e : sideCarpet T V s = sideCarpet S W s :=
        Subset.antisymm (sideCarpet_sub (sameSystem_symm hST) (sameWall_symm hWV) s)
          (sideCarpet_sub hST hWV s)
      unfold ThinCarpet
      rw [e, sameWall_side hWV]; exact hT
    · filter_upwards [ae_thin h1 hb false s, hpole false, P209.ae_valid hb false,
        (hb false).1.2.2.2.2.2.2.2.2.1] with x hx hp hv hc
      obtain ⟨hB, hD⟩ := hx hp
      have e : pt ⁻¹' sideCarpet x.1.2 x.2 s = (sideLayer x s).trace := by
        ext z
        have := congrArg (fun A => pt z ∈ A) (hc s)
        simp only [Set.mem_sdiff, mem_singleton_iff] at this
        rw [mem_preimage]
        have h5 : pt z ≠ pole := OnePoint.coe_ne_infty z
        have h6 : pt z ∈ pt '' (sideLayer x s).trace ↔ z ∈ (sideLayer x s).trace :=
          ⟨fun ⟨w, hw, he⟩ => OnePoint.coe_injective he ▸ hw, fun h => ⟨z, h, rfl⟩⟩
        rw [← h6, this]; exact ⟨fun h => ⟨h, h5⟩, fun h => h.1⟩
      refine ⟨by rw [e]; exact hB, fun O hO ⟨z, hz, hzs⟩ => ?_⟩
      have hzs' : z ∈ points (sideWindow x.2 s) := by
        rw [P209.points_sideWindow hv.1 s]; exact hzs
      obtain ⟨i, hi, hiO⟩ := P202.exists_qBall hO hz
      obtain ⟨w, hw, hw'⟩ := hD i ⟨z, hi, hzs'⟩
      rw [P202.points_offL] at hw'
      refine ⟨w, hiO hw, ?_, fun hwc => hw'.2 (e ▸ hwc)⟩
      have := hw'.1
      rwa [P209.points_sideWindow hv.1 s] at this
  have a3 : ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W →
      LiftAtWall J W (liftAtWall J W) :=
    ae_walls hb hh false (R := fun J _ W => LiftAtWall J W (liftAtWall J W))
      (fun J S T W V _ hWV h => by
        have e : liftAtWall J V = liftAtWall J W := by
          unfold liftAtWall; rw [liftAtWall_same hWV]
        rw [e, liftAtWall_same hWV]; exact h)
      ((P209.ae_valid hb false).mono fun x hx => hx.2)
  have a4 : ∀ᵐ J ∂auxiliaryLaw, ∃ W, Occurs (walls false J) W := by
    have h5 : ∀ᵐ x ∂preliminaryLaw false, ∃ W, Occurs (walls false x.1) W := by
      filter_upwards [ae_occurs h0 hb false, (hh false).1.2.1] with x ⟨W, hW⟩ hs
      obtain ⟨V, hV, -⟩ := hs.1 W hW
      exact ⟨V, hV⟩
    have hK : IsMarkovKernel (wallKernel false) := (hb false).2.2.1
    rw [← (hb false).2.1.2] at h5
    filter_upwards [Measure.ae_ae_of_ae_compProd h5] with J hJ
    exact hJ.exists.choose_spec
  filter_upwards [h2.2.2.2.1, a1 true, a1 false, a2 .left, a2 .right, a3, a4, h3.1, h3.2.2]
    with J hg p1 p2 t1 t2 hl hne hr ha
  exact ⟨hg.2.2, hg.2.1, fun p => by cases p; exacts [p2, p1],
    fun W hW s => by cases s; exacts [t1 W hW, t2 W hW], hl, hne,
    fun W hW s hs => (hr W hW s hs).2.2, ha⟩

end CriticalFK.P220
