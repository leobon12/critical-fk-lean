import CriticalFK.P1306Redraw

/-! P1306: the rank and the height step of a selected cell are read from the two walls and from the
field on the OTHER side of the inner wall; hence a change of the field well inside the cell does not
change them. All statements are deterministic. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1306
open S10 P801 P1080 P202 P1171 P1304

variable {p : Bool} {S : WallSystem} {W V : S10.Wall} {s t : Side}

/-- The plane form of the other side of a wall. -/
theorem points_opp (hW : W.Valid) (s : Side) :
    points (sideWindow W s.opp) = (closure (points (sideWindow W s)))ᶜ := by
  have h := P209.sides hW s
  have h1 : closure (pt ⁻¹' W.side s) = pt ⁻¹' closure (W.side s) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage
      OnePoint.continuous_coe _).symm
  rw [P209.points_sideWindow hW, P209.points_sideWindow hW, h1, ← preimage_compl, h.closureA]
  congr 1
  ext x
  constructor
  · rintro hx (h2 | h2)
    · exact h.disj.le_bot ⟨h2, hx⟩
    · exact (side_disj hW s.opp).le_bot ⟨hx, h2⟩
  · intro hx
    rcases P1087.univ_of_side hW s x with h2 | h2 | h2
    · exact (hx (Or.inl h2)).elim
    · exact h2
    · exact (hx (Or.inr h2)).elim

/-- The sides strictly between, read in the plane from the tree on the other side of `W`. -/
def rankSet (W V : S10.Wall) (s t : Side) (k : PlaneField) : Set Window :=
  {B | sw s W ≤ B ∧ ¬ B ≤ sw s W ∧ B ≤ sw t V ∧ ∃ a, a ≠ [] ∧
    (diskHierarchy (sideWindow W s.opp) (W.datum s.opp)
      (restrictField (sideWindow W s.opp) k)).active a ∧
    (B = ((diskHierarchy (sideWindow W s.opp) (W.datum s.opp)
        (restrictField (sideWindow W s.opp) k)).state a).1 ∨
      points B = (closure (points ((diskHierarchy (sideWindow W s.opp) (W.datum s.opp)
        (restrictField (sideWindow W s.opp) k)).state a).1))ᶜ)}

theorem rankSet_congr {k k' : PlaneField}
    (h : restrictField (sideWindow W s.opp) k' = restrictField (sideWindow W s.opp) k) :
    rankSet W V s t k' = rankSet W V s t k := by
  unfold rankSet; rw [h]

/-- **The rank is read off the cell.** -/
theorem encard_rankSet (hS : ValidSystem p S) (hW : Occurs S W) (hV : V.Valid) {k : PlaneField}
    {D : JordanHierarchy} (hD : SideTree k S W s.opp D)
    (hr : RealizesHierarchy (diskHierarchy (sideWindow W s.opp) (W.datum s.opp)
      (restrictField (sideWindow W s.opp) k)) D) :
    (strictBetween S V t W s).encard = (rankSet W V s t k).encard := by
  set T := diskHierarchy (sideWindow W s.opp) (W.datum s.opp)
    (restrictField (sideWindow W s.opp) k) with hT
  have hWv := valid_of hS hW
  have hst : ∀ {a X r}, X.Valid → D.tree.active a → X.side r = D.tree.domain a →
      (T.state a).1 = sideWindow X r := fun {a X r} hX ha he =>
    TopologicalSpace.Opens.ext (by
      show points _ = points _
      rw [hr.2.1 a ha, P209.points_sideWindow hX, he])
  have hset : rankSet W V s t k = (fun A : Set ST3.Sphere => win (pt ⁻¹' A)) ''
      strictBetween S V t W s := by
    ext B
    constructor
    · rintro ⟨h1, h2, h3, a, ha, hac, hB⟩
      have haD := (hr.1 a).2 hac
      obtain ⟨X, r, hX, hdom, -⟩ := hD.2.2.1 a ha haD
      have hXv := valid_of hS hX
      obtain ⟨r', hr'⟩ : ∃ r', B = sideWindow X r' := by
        rcases hB with hB | hB
        · exact ⟨r, hB.trans (hst hXv haD hdom)⟩
        · refine ⟨r.opp, TopologicalSpace.Opens.ext ?_⟩
          show points B = points _
          rw [hB, points_opp hXv]
          exact congrArg (fun A : Window => (closure (points A))ᶜ) (hst hXv haD hdom)
      rw [hr', ← sw_eq hXv] at h1 h2 h3
      exact ⟨X.side r', ⟨X, r', hX, rfl, ⟨(sw_le_iff hWv hXv _ _).1 h1,
        fun h => h2 ((sw_le_iff hXv hWv _ _).2 h)⟩, (sw_le_iff hXv hV _ _).1 h3⟩, hr'.symm⟩
    · rintro ⟨A, ⟨X, r, hX, rfl, h1, h2⟩, rfl⟩
      have hXv := valid_of hS hX
      show sideWindow X r ∈ _
      have hne : X.loop ≠ W.loop := by
        intro he
        have hXW : X = W := by
          obtain ⟨n, hn⟩ := hX
          obtain ⟨m, hm⟩ := hW
          have := hS.2.1 n m X W hn hm he
          subst this
          exact Option.some.inj (hn.symm.trans hm)
        subst hXW
        rcases P209.side_cases s r with h | h
        · subst h; exact h1.ne rfl
        · subst h
          obtain ⟨z, hz⟩ := (P209.sides hWv s).connA.nonempty
          exact (P209.sides hWv s).disj.le_bot ⟨hz, h1.subset hz⟩
      have hd := disj_of hS hX hW hne
      obtain ⟨u, hu⟩ := P202.exists_side hWv (trace_connected hXv).isPreconnected hd
      have hu' : X.loop.trace ⊆ W.side s.opp := by
        rcases P209.side_cases s u with h | h
        · subst h
          obtain ⟨z, hz⟩ := (trace_connected hXv).nonempty
          exact ((side_disj hXv r).le_bot ⟨h1.subset (hu hz), hz⟩).elim
        · exact h ▸ hu
      obtain ⟨a, r', ha, haD, hdom⟩ := hD.2.2.2 X hX hu'
      refine ⟨?_, ?_, ?_, a, ha, (hr.1 a).1 haD, ?_⟩
      · rw [← sw_eq hXv]; exact (sw_le_iff hWv hXv _ _).2 h1.subset
      · rw [← sw_eq hXv]; exact fun h => h1.not_subset ((sw_le_iff hXv hWv _ _).1 h)
      · rw [← sw_eq hXv]; exact (sw_le_iff hXv hV _ _).2 h2
      · rcases P209.side_cases r' r with h | h
        · left; rw [h]; exact (hst hXv haD hdom).symm
        · right
          rw [h, points_opp hXv]
          exact (congrArg (fun A : Window => (closure (points A))ᶜ) (hst hXv haD hdom)).symm
  rw [hset]
  refine (InjOn.encard_image ?_).symm
  rintro _ ⟨X, r, hX, rfl, -, -⟩ _ ⟨Y, u, hY, rfl, -, -⟩ h
  have hXv := valid_of hS hX
  have hYv := valid_of hS hY
  have h' : sw r X = sw u Y := by rw [sw_eq hXv, sw_eq hYv]; exact h
  exact ((sw_le_iff hXv hYv _ _).1 h'.le).antisymm ((sw_le_iff hYv hXv _ _).1 h'.ge)

/-- The selection, read from the two walls and their two normalized lifts. -/
def Ev (φ : PlaneTest) (i : Idx) (W V : S10.Wall) (k l : PlaneField) : Prop :=
  P209.rp i.2.2.1 ∈ W.side i.2.1 ∧ sw i.2.1 W ≤ sw i.1 V ∧
    (rankSet W V i.2.1 i.1 k).encard = i.2.2.2.1 ∧
    (W.datum i.2.1 - k φ) - (V.datum i.1 - l φ) = (i.2.2.2.2 : ℝ) * (2 * heightGap)

theorem selects_iff {y : Marked} {φ : PlaneTest} (hφ : mass φ = 1)
    (hS : ValidSystem p y.1.2.1) (hV : y.2.Valid) {W : S10.Wall} (hW : Occurs y.1.2.1 W)
    (hk : LiftAtWall y.1.1 W (liftAtWall y.1.1 W))
    (hl : LiftAtWall y.1.1 y.2 (liftAtWall y.1.1 y.2))
    (ht : ∀ s, ∃ D : JordanHierarchy, SideTree (liftAtWall y.1.1 W) y.1.2.1 W s D ∧
      RealizesHierarchy (diskHierarchy (sideWindow W s) (W.datum s)
        (restrictField (sideWindow W s) (liftAtWall y.1.1 W))) D) (i : Idx) :
    Selects i y W ↔ Ev φ i W y.2 (liftAtWall y.1.1 W) (liftAtWall y.1.1 y.2) := by
  obtain ⟨D, hD, hr⟩ := ht i.2.1.opp
  have hWv := valid_of hS hW
  unfold Selects Ev
  rw [encard_rankSet hS hW hV hD hr, realSideMean_rep hWv hk hφ, realSideMean_rep hV hl hφ,
    sw_le_iff hWv hV]
  have e : W.datum i.2.1 + (y.1.1.rep φ - liftAtWall y.1.1 W φ) -
      (y.2.datum i.1 + (y.1.1.rep φ - liftAtWall y.1.1 y.2 φ)) =
      (W.datum i.2.1 - liftAtWall y.1.1 W φ) - (y.2.datum i.1 - liftAtWall y.1.1 y.2 φ) := by ring
  rw [e]
  exact ⟨fun h => h.2, fun h => ⟨hW, h⟩⟩

/-- A distribution which is zero off the closed window. -/
def Van (D : Window) (T : PlaneField) : Prop :=
  ∀ φ : PlaneTest, Disjoint (tsupport φ) (closure (points D)) → T φ = 0

theorem Van.sub {D : Window} {T T' : PlaneField} (h : Van D T) (h' : Van D T') : Van D (T - T') :=
  fun φ hφ => by
    show T φ - T' φ = 0
    rw [h φ hφ, h' φ hφ, sub_zero]

/-- Tests on the other side do not meet a window well inside a side. -/
theorem disj_other (hW : W.Valid) {D : Window} (hD : closure (points D) ⊆ points (sideWindow W s))
    {A : Set ℂ} (hA : A ⊆ points (sideWindow W s.opp)) : Disjoint A (closure (points D)) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  have h1 := hA hz
  have h2 := hD hz'
  rw [P209.points_sideWindow hW] at h1 h2
  exact (P209.sides hW s).disj.le_bot ⟨h2, h1⟩

theorem Van.restrict (hW : W.Valid) {D : Window} (hD : closure (points D) ⊆ points (sideWindow W s))
    {T : PlaneField} (hT : Van D T) (k : PlaneField) :
    restrictField (sideWindow W s.opp) (k + T) = restrictField (sideWindow W s.opp) k := by
  refine Lib.N25_2Pin.fld_ext fun φ => ?_
  rw [Lib.N2_3R.restrictField_apply le_top, Lib.N2_3R.restrictField_apply le_top]
  show k _ + T _ = k _
  rw [hT _ (disj_other hW hD ?_), add_zero]
  rw [show (asTest ⊤ φ : ℂ → ℝ) = φ from Lib.N2_3.coe_asTest _ (φ.tsupport_subset.trans le_top)]
  exact φ.tsupport_subset

/-- **The normalized lift moves with the field.** -/
theorem lift_move (hW : W.Valid) {D : Window} (hD : closure (points D) ⊆ points (sideWindow W s))
    {J J' : AuxiliaryField} {k k' T : PlaneField} (hk : LiftAtWall J W k)
    (hk' : LiftAtWall J' W k') (hT : Van D T) (hJ : IsRealLift J' (k + T)) : k' = k + T := by
  obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff.1 (hJ.trans hk'.1.symm)
  have hc := (P205.sideChart_spec hW s.opp).1
  have h1 : AngularTrace (k + T) (sideChart W s.opp) (W.datum s.opp) := by
    intro θ ψ hψ
    refine (hk.2 s.opp θ ψ hψ).congr' ?_
    filter_upwards [P205.transported hc θ hψ] with n hn
    show k _ = k _ + T _
    rw [hT _ (disj_other hW hD ?_), add_zero]
    rw [P209.points_sideWindow hW]
    exact hn.1
  have h2 := P205.trace_shift hc h1 ((j : ℝ) * commonPeriod)
  rw [← hj] at h2
  have h3 := P205.trace_unique h2 (hk'.2 s.opp)
  rw [hj, show (j : ℝ) * commonPeriod = 0 by linarith]
  exact Lib.N25_2Pin.fld_ext fun φ => by rw [Lib.N25_2Pin.shift_apply, zero_mul, add_zero]

/-- **The selection does not see a change of the field well inside the cell.** -/
theorem ev_move (hW : W.Valid) {D : Window} {φ : PlaneTest} {i : Idx}
    (hD : closure (points D) ⊆ points (sideWindow W i.2.1)) {k l T : PlaneField} (hT : Van D T) :
    Ev φ i W V (k + T) (l + T) ↔ Ev φ i W V k l := by
  unfold Ev
  rw [rankSet_congr (hT.restrict hW hD k)]
  have e : (W.datum i.2.1 - (k + T) φ) - (V.datum i.1 - (l + T) φ) =
      (W.datum i.2.1 - k φ) - (V.datum i.1 - l φ) := by
    show (W.datum i.2.1 - (k φ + T φ)) - (V.datum i.1 - (l φ + T φ)) = _
    ring
  rw [e]

end CriticalFK.P1306
