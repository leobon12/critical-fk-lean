import CriticalFK.P357Sign

/-! The nested layers of the lift at a wall are read from the walls alone. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P357
open S10 P202 P209

/-- The descendants of a generation. -/
def Desc (S : WallSystem) (P : Wall) (t : Side) : ℕ → Wall → Side → Prop
  | 0, V, u => Edge S P t V u
  | n + 1, Y, w => ∃ V u, Desc S P t n V u ∧ Edge S V u Y w

theorem desc_occ {S : WallSystem} {P : Wall} {t : Side} {n : ℕ} {V : Wall} {u : Side} (h : Desc S P t n V u) :
    Occurs S V := by
  cases n with
  | zero => exact h.1.1
  | succ n => obtain ⟨_, _, -, h⟩ := h; exact h.1.1

theorem desc_sub {S : WallSystem} {P : Wall} {t : Side} {n : ℕ} : ∀ {V : Wall} {u : Side}, Desc S P t n V u →
    V.side u ⊆ P.side t := by
  induction n with
  | zero => intro V u h; exact h.1.2.2
  | succ n ih => rintro Y w ⟨V, u, h1, h2⟩; exact h2.1.2.2.trans (ih h1)

/-- The regularity of the first layer on a side. -/
theorem reg_lyr {J : AuxiliaryField} (hJ : Nice J) {p : Bool} {V : Wall} (hV : Occurs (walls p J) V) (u : Side) :
    P201.Reg (sideWindow V u) (lyr J V u) := by
  have hVv := valid_of (hJ.valid p) hV
  have hs := sides hVv u
  have hcl : closure (points (sideWindow V u)) = pt ⁻¹' closure (V.side u) := by
    rw [points_sideWindow hVv]
    exact ((hcoe.isOpenMap).preimage_closure_eq_closure_preimage hcoe.continuous _).symm
  refine ⟨fun z hz => ?_, fun z hz => ?_, hJ.null p V hV u, ?_⟩
  · rw [(show IsOpen (points (sideWindow V u)) from (sideWindow V u).isOpen).frontier_eq] at hz
    refine (mem_trace hJ hV u).2 ⟨?_, fun h => hz.2 ((mem_side hJ hV u).2 (hol_sub h))⟩
    have := hz.1; rwa [hcl] at this
  · rw [hcl]; exact ((mem_trace hJ hV u).1 hz).1
  · have h := (hJ.side p V hV u).conn
    have e : (points (offL (sideWindow V u) (lyr J V u)))ᶜ = (lyr J V u).trace ∪ (points (sideWindow V u))ᶜ := by
      rw [points_offL]
      ext z; simp only [mem_compl_iff, Set.mem_sdiff, mem_union, not_and_or, not_not]; exact or_comm
    rwa [e] at h

theorem mem_offh {J : AuxiliaryField} (hJ : Nice J) {p : Bool} {V : Wall} (hV : Occurs (walls p J) V) (u : Side)
    (z : ℂ) : z ∈ P201.off (sideWindow V u) (lyr J V u) ↔ pt z ∈ hol (walls p J) V u := by
  have h := congrArg (fun T : Set ℂ => z ∈ T) (points_off hJ hV u)
  rw [points_offL] at h
  exact iff_of_eq h

/-- A cell inside a cell. -/
theorem cel_inside {W W' H : Window} (hW : W' ≤ W) {z : ℂ} (hz : z ∈ W')
    (hHc : H ≤ P201.cel W (P201.ix W z)) (hH : ∀ w ∈ P201.cel W (P201.ix W z), w ∈ W' ↔ w ∈ H) :
    P201.cel W' (P201.ix W' z) = P201.cel H (P201.ix H z) := by
  have e : ∀ {O : Window} {z : ℂ}, z ∈ O → (P201.cel O (P201.ix O z) : Set ℂ) = connectedComponentIn (O : Set ℂ) z := by
    intro O z hz
    obtain ⟨h1, h2⟩ := P201.ix_spec hz
    rw [P201.cel, ite_eq_left h1]
    exact connectedComponentIn_eq h2
  have hzH : z ∈ H := (hH z (P201.mem_cel_ix (hW hz))).1 hz
  refine TopologicalSpace.Opens.ext ?_
  have hc := e (hW hz)
  rw [e hz, e hzH]
  have k1 : connectedComponentIn (W' : Set ℂ) z ⊆ P201.cel W (P201.ix W z) := by
    rw [hc]; exact connectedComponentIn_mono _ hW
  refine Subset.antisymm ?_ ?_
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz) fun w hw =>
      (hH w (k1 hw)).1 (connectedComponentIn_subset _ _ hw)
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hzH) fun w hw =>
      (hH w (hHc (connectedComponentIn_subset _ _ hw))).2 (connectedComponentIn_subset _ _ hw)

section main
variable {J : AuxiliaryField} (hJ : Nice J) {p : Bool} (hM : More p J) {P : Wall} (hP : Occurs (walls p J) P) {t : Side}
  (hs : pole ∉ P.side t)

/-- The nested layer of the lift. -/
def nl (J : AuxiliaryField) (P : Wall) (t : Side) (n : ℕ) : Layer :=
  lp n (sideWindow P t, P.datum t, liftAtWall J P)

/-- What is claimed on the nested layer. -/
structure Known (p : Bool) (J : AuxiliaryField) (P : Wall) (t : Side) (n : ℕ) : Prop where
  reg : P201.Reg (sideWindow P t) (nl J P t n)
  mem : ∀ z, z ∈ P201.off (sideWindow P t) (nl J P t n) ↔ ∃ V u, Desc (walls p J) P t n V u ∧ pt z ∈ V.side u
  mean : ∀ V u, Desc (walls p J) P t n V u → ∀ z, pt z ∈ V.side u →
    layerMean (sideWindow P t) (nl J P t n) z = V.datum u + P209.gap J P V
  cel : ∀ V u, Desc (walls p J) P t n V u → ∀ z, pt z ∈ V.side u →
    P201.cel (P201.off (sideWindow P t) (nl J P t n)) (P201.ix (P201.off (sideWindow P t) (nl J P t n)) z) = sideWindow V u

include hJ hM hP

theorem known_zero : Known p J P t 0 := by
  have e : nl J P t 0 = lyr J P t := rfl
  have hS := hJ.valid p
  have hmem := mem_offh hJ hP t
  constructor
  · rw [e]; exact reg_lyr hJ hP t
  · intro z
    rw [e, hmem]
    constructor
    · rintro ⟨V, u, hV, hz⟩
      obtain ⟨X, v, hX, hsub⟩ := exists_edge hS hP hV
      exact ⟨X, v, hX, hsub hz⟩
    · rintro ⟨V, u, hV, hz⟩; exact ⟨V, u, hV.1, hz⟩
  · intro V u hV z hz
    rw [e]; exact label_edge hJ hP t hV hz
  · intro V u hV z hz
    rw [e]
    obtain ⟨i, h1, h2, h3⟩ := cell_edge hJ hP t hV hz
    rw [P201.cell_eq] at h2 h3
    rw [(P201.mem_cel.1 h3).2.1, h2]

theorem layer_at {n : ℕ} (hK : Known p J P t n) {V : Wall} {u : Side} (hV : Desc (walls p J) P t n V u) {z : ℂ}
    (hz : pt z ∈ V.side u) :
    let O := P201.off (sideWindow P t) (nl J P t n)
    let g := P201.FF (sideWindow P t) univ (P201.HH g2 g2) (P201.ix O z) (nl J P t n)
      (restrictField (sideWindow P t) (liftAtWall J P))
    g.trace = (lyr J V u).trace ∧
      ∀ m, CellIndex (sideWindow V u) (lyr J V u) m → g.label m = (lyr J V u).label m + P209.gap J P V := by
  intro O g
  have hzO : z ∈ O := (hK.mem z).2 ⟨V, u, hV, hz⟩
  have hc := hK.cel V u hV z hz
  have hl : (nl J P t n).label (P201.ix O z) = V.datum u + P209.gap J P V := by
    rw [← hK.mean V u hV z hz, P201.layerMean_eq, ite_eq_left hzO]
  obtain ⟨⟨j, hj⟩, hg⟩ := gap_spec hJ hP (desc_occ hV)
  have hk : liftAtWall J P = shift (liftAtWall J V) (P209.gap J P V) := by
    ext φ; rw [Lib.N25_2Pin.shift_apply]; exact hg φ
  have eg : g = firstLayer ⊤ (sideWindow V u, V.datum u + P209.gap J P V, shift (liftAtWall J V) (P209.gap J P V)) := by
    show P201.FF _ _ _ _ _ _ = _
    unfold P201.FF P201.SelAt
    rw [ite_eq_left ⟨(P201.ix_spec hzO).1, mem_univ _⟩, ← hc, ← hl, ← hk, firstLayer_of_le (U := ⊤) (p := (_, _, _)) le_top]
    show twoValued _ _ _ _ _ = twoValued _ _ _ _ _
    congr 1
    exact restrict_restrict le_top ((P201.cel_le _ _).trans (P201.off_le _ _)) _
  have h := hM.shift V (desc_occ hV) u j
  rw [← hj] at h
  unfold ShL at h
  rw [← eg, first_eq] at h
  exact h

theorem known_succ {n : ℕ} (hK : Known p J P t n) : Known p J P t (n + 1) := by
  have hS := hJ.valid p
  set U := sideWindow P t with hU
  let g : ℕ → Layer := fun i => P201.FF U univ (P201.HH g2 g2) i (nl J P t n) (restrictField U (liftAtWall J P))
  let x : P201.Rec := (nl J P t n, g)
  have e : nl J P t (n + 1) = P201.fillL U univ x := rfl
  set O := P201.off U (nl J P t n) with hO
  -- off the layer inside a cell
  have hin : ∀ {V : Wall} {u : Side}, Desc (walls p J) P t n V u → ∀ {z : ℂ}, pt z ∈ V.side u →
      (z ∉ (g (P201.ix O z)).trace ↔ pt z ∈ hol (walls p J) V u) := by
    intro V u hV z hz
    have h1 : (g (P201.ix O z)).trace = (lyr J V u).trace := (layer_at hJ hM hP hK hV hz).1
    rw [h1, mem_trace hJ (desc_occ hV)]
    constructor
    · intro h; by_contra hn; exact h ⟨subset_closure hz, hn⟩
    · intro h h'; exact h'.2 h
  have hGR : P201.GR U univ x := by
    refine ⟨hK.reg, fun i hi _ => ?_⟩
    have hq : rationalPoint i ∈ O := hi.1
    obtain ⟨V, u, hV, hz⟩ := (hK.mem _).1 hq
    have h1 := layer_at hJ hM hP hK hV hz
    have h2 := hK.cel V u hV _ hz
    rw [P201.ix_rat hi] at h2
    have h3 := h1.1
    rw [P201.ix_rat hi] at h3
    show P201.Reg (P201.cel O i) (g i)
    have h4 := reg_lyr hJ (desc_occ hV) u
    rw [h2]
    unfold P201.Reg at h4 ⊢
    rw [show (g i).trace = _ from h3]
    exact h4
  have hoff : P201.off U (nl J P t (n + 1)) = P201.SW U univ (fun _ => True) x := by rw [e]; exact P201.off_fill hGR
  have hmem : ∀ z, z ∈ P201.off U (nl J P t (n + 1)) ↔ z ∈ O ∧ z ∉ (g (P201.ix O z)).trace := fun z => by
    rw [hoff, P201.mem_SW]
    exact and_congr_right fun _ => ⟨fun h => h ⟨trivial, mem_univ _⟩, fun h _ => h⟩
  -- the common step
  have step : ∀ {V : Wall} {u : Side}, Desc (walls p J) P t n V u → ∀ {z : ℂ}, pt z ∈ V.side u →
      (z ∈ P201.off U (nl J P t (n + 1)) ↔ pt z ∈ hol (walls p J) V u) := by
    intro V u hV z hz
    rw [hmem, hin hV hz]
    exact ⟨fun h => h.2, fun h => ⟨(hK.mem z).2 ⟨V, u, hV, hz⟩, h⟩⟩
  constructor
  · rw [e]; exact P201.fill_reg hGR
  · intro z
    constructor
    · intro hz
      obtain ⟨V, u, hV, hzV⟩ := (hK.mem z).1 ((hmem z).1 hz).1
      obtain ⟨Y, w, hY, hzY⟩ := (step hV hzV).1 hz
      obtain ⟨X, v, hX, hsub⟩ := exists_edge hS (desc_occ hV) hY
      exact ⟨X, v, ⟨V, u, hV, hX⟩, hsub hzY⟩
    · rintro ⟨Y, w, ⟨V, u, hV, hY⟩, hz⟩
      exact (step hV (hY.1.2.2 hz)).2 ⟨Y, w, hY.1, hz⟩
  · rintro Y w ⟨V, u, hV, hY⟩ z hz
    have hzV := hY.1.2.2 hz
    have hzO : z ∈ P201.off U (nl J P t (n + 1)) := (step hV hzV).2 ⟨Y, w, hY.1, hz⟩
    have h1 := layer_at hJ hM hP hK hV hzV
    have hc := hK.cel V u hV z hzV
    have hzS : z ∈ P201.SW U univ (fun _ => True) x := hoff ▸ hzO
    rw [P201.layerMean_eq, ite_eq_left hzO, hoff, e, P201.fill_label hzS, ite_eq_left (mem_univ _)]
    show (g (P201.ix O z)).label (P201.ix (P201.off (P201.cel O (P201.ix O z)) (g (P201.ix O z))) z) = _
    have h2 : P201.off (P201.cel O (P201.ix O z)) (g (P201.ix O z)) = P201.off (sideWindow V u) (lyr J V u) := by
      rw [hc]
      exact TopologicalSpace.Opens.ext (congrArg (fun T => points (sideWindow V u) \ T) h1.1)
    rw [h2]
    have h3 : z ∈ P201.off (sideWindow V u) (lyr J V u) := (mem_offh hJ (desc_occ hV) u z).2 ⟨Y, w, hY.1, hz⟩
    have h4 := h1.2 _ ((P201.cellIndex_iff _ _ _).2 (P201.ix_spec h3).1)
    refine h4.trans ?_
    have h5 := label_edge hJ (desc_occ hV) u hY hz
    rw [P201.layerMean_eq, ite_eq_left h3] at h5
    rw [h5, gap_add J P V Y]; ring
  · rintro Y w ⟨V, u, hV, hY⟩ z hz
    have hzV := hY.1.2.2 hz
    have hzO : z ∈ P201.off U (nl J P t (n + 1)) := (step hV hzV).2 ⟨Y, w, hY.1, hz⟩
    have hc := hK.cel V u hV z hzV
    have hle : P201.off U (nl J P t (n + 1)) ≤ O := fun w hw => ((hmem w).1 hw).1
    rw [cel_inside hle hzO (H := P201.off (sideWindow V u) (lyr J V u)) (by rw [hc]; exact P201.off_le _ _) fun w hw => ?_]
    · obtain ⟨i, h1, h2, h3⟩ := cell_edge hJ (desc_occ hV) u hY hz
      rw [P201.cell_eq] at h2 h3
      rw [(P201.mem_cel.1 h3).2.1, h2]
    · rw [hc] at hw
      have hw' : pt w ∈ V.side u := (mem_side hJ (desc_occ hV) u).1 hw
      rw [step hV hw']
      exact (mem_offh hJ (desc_occ hV) u w).symm

theorem known (n : ℕ) : Known p J P t n := by
  induction n with
  | zero => exact known_zero hJ hM hP
  | succ n ih => exact known_succ hJ hM hP ih
end main

end CriticalFK.P357
