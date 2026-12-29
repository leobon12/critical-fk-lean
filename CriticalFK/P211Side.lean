import CriticalFK.P202SideSmall
import CriticalFK.P208Geometry
import CriticalFK.P212Contact

/-! P211: what holds almost surely for the field in every bounded Jordan domain holds on every bounded
side of every wall. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

/-- The root node of a side of a wall. -/
def sideNode (J : AuxiliaryField) (W : Wall) (s : Side) : HalfNode :=
  rootNode (sideWindow W s) (baseMean W s) (baseField J W s)

theorem bounded_no_pole {W : Wall} (hW : W.Valid) {s : Side}
    (hb : Bornology.IsBounded (points (sideWindow W s))) : pole ∉ W.side s := by
  intro hp
  rw [P209.points_sideWindow hW s] at hb
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  obtain ⟨n, hn⟩ := P209.exists_far (P209.side_open hW s) hp
  obtain ⟨m, hm⟩ := exists_nat_gt (max (n : ℝ) R)
  have h1 : ((m : ℕ) : ℂ) ∈ pt ⁻¹' W.side s := hn (by
    show (n : ℝ) ≤ ‖((m : ℕ) : ℂ)‖
    simpa using ((le_max_left _ _).trans hm.le))
  have h2 := hR h1
  rw [mem_ball_zero_iff] at h2
  have h3 : (m : ℝ) < R := by simpa using h2
  exact absurd (h3.trans_le (le_max_right (n : ℝ) R)) (not_lt.2 hm.le)

theorem onSphere_side {W : Wall} (hW : W.Valid) {s : Side}
    (hb : Bornology.IsBounded (points (sideWindow W s))) : onSphere (sideWindow W s) = W.side s := by
  have hp := bounded_no_pole hW hb
  show pt '' points (sideWindow W s) = _
  rw [P209.points_sideWindow hW s]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hz
  · intro hx
    cases x using OnePoint.rec with
    | infty => exact (hp hx).elim
    | coe z => exact ⟨z, hx, rfl⟩

theorem jordan_side {W : Wall} (hW : W.Valid) {s : Side}
    (hb : Bornology.IsBounded (points (sideWindow W s))) : IsJordanWindow (sideWindow W s) := by
  refine ⟨?_, hb⟩
  rw [onSphere_side hW hb]
  exact ⟨_, P205.sideChart_spec hW s⟩

/-- The rational points of the side lie in a disk. -/
def Fits (s : Side) (R : ℕ) (W : Wall) : Prop := ∀ n, rationalPoint n ∈ points (P202.sw s W) →
  rationalPoint n ∈ ball (0 : ℂ) R

def bigWin (R : ℕ) : Window := ⟨ball 0 ((R : ℝ) + 1), isOpen_ball⟩

theorem bigWin_bounded (R : ℕ) : Bornology.IsBounded (points (bigWin R)) := isBounded_ball

theorem fits_le {s : Side} {R : ℕ} {W : Wall} (h : Fits s R W) : P202.sw s W ≤ bigWin R := by
  intro z hz
  by_contra hn
  have h1 : (closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 z := isClosed_closedBall.isOpen_compl.mem_nhds fun h2 =>
    hn (closedBall_subset_ball (by linarith) h2)
  obtain ⟨w, hw, n, rfl⟩ := P202.denseRange_rationalPoint.inter_open_nonempty
    (points (P202.sw s W) ∩ (closedBall (0 : ℂ) R)ᶜ)
    ((P202.sw s W).isOpen.inter isClosed_closedBall.isOpen_compl) ⟨z, hz, mem_of_mem_nhds h1⟩
  exact hw.2 (ball_subset_closedBall (h n hw.1))

theorem fits_of {s : Side} {W : Wall} (hb : Bornology.IsBounded (points (P202.sw s W))) : ∃ R, Fits s R W := by
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact ⟨n, fun m hm => ball_subset_ball hn (hR hm)⟩

theorem measurable_fits (s : Side) (R : ℕ) : MeasurableSet {W : Wall | Fits s R W} := by
  unfold Fits
  simp only [ofPred_forall]
  exact .iInter fun n => P212.meas_imp ((P201.meas_mem _).preimage (P202.measurable_sw s)) (.const _)

/-- The root node of a side, inside a fixed disk. -/
def boxNode (s : Side) (R : ℕ) (x : Wall × PlaneField) : HalfNode :=
  let D : Window := if Fits s R x.1 then P202.sw s x.1 else ⊥
  ⟨D, x.1.datum s / heightGap, restrictField D x.2, true, true⟩

theorem mnode_box (s : Side) (R : ℕ) :
    P212.MNode (fun x : Wall × PlaneField => restrictField (bigWin R) x.2) (boxNode s R) where
  dom := Measurable.ite ((measurable_fits s R).preimage measurable_fst)
    ((P202.measurable_sw s).comp measurable_fst) measurable_const
  mean := ((P202.measurable_datum s).comp measurable_fst).div_const _
  pres := measurable_const
  act := measurable_const
  le := fun x => by
    unfold boxNode; dsimp only
    split_ifs with h
    · exact fits_le h
    · exact bot_le
  field := fun x => by
    have hle : (boxNode s R x).domain ≤ bigWin R := by
      unfold boxNode; dsimp only
      split_ifs with h
      · exact fits_le h
      · exact bot_le
    show restrictField (boxNode s R x).domain x.2 = _
    exact (Lib.N21_2.restrictField_trans hle le_top x.2).symm

section
variable {q : HalfNode → Prop}
  (hm : ∀ (Ω : Type) [MeasurableSpace Ω] (V : Window) (h : Ω → Fld V) (N : Ω → HalfNode),
      Measurable h → Bornology.IsBounded (points V) → P212.MNode h N → MeasurableSet {ω | q (N ω)})
  (hr : ∀ V : Window, IsJordanWindow V → ∀ d : ℝ,
      ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), q (rootNode V d k))
include hm hr

theorem cam_sides (hb : U6_1b) (p : Bool) (s : Side) : ∀ᵐ x ∂P202.cam p,
    IsJordanWindow (sideWindow x.2 s) → q (sideNode x.1.1 x.2 s) := by
  have h0 := P202.heightGap_pos'
  refine P202.ae_cam_of hb p fun E hE hfin => ?_
  have := P202.jl_finite hfin
  have h2 : ∀ᵐ x ∂P202.jl p E, ∀ R, Fits s R x.1 → q (boxNode s R x) := by
    refine ae_all_iff.2 fun R => ?_
    rw [← P202.lk_joint p E]
    refine Measure.ae_compProd_of_ae_ae (P212.meas_imp ((measurable_fits s R).preimage measurable_fst)
      (hm _ _ _ _ ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_snd)
        (bigWin_bounded R) (mnode_box s R))) ?_
    filter_upwards [P202.side_law hb p hE hfin s] with W hW
    by_cases hF : Fits s R W
    swap
    · exact ae_of_all _ fun _ h => absurd h hF
    have hbd : Bornology.IsBounded (points (sideWindow W s)) := by
      rw [← P202.sw_eq hW.1]; exact (bigWin_bounded R).subset (fits_le hF)
    have h3 := hr _ (jordan_side hW.1 hbd) (W.datum s / heightGap)
    simp only [div_mul_cancel₀ _ h0.ne'] at h3
    rw [← hW.2] at h3
    filter_upwards [ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h3] with h hh _
    have e : boxNode s R (W, h) =
        rootNode (sideWindow W s) (W.datum s / heightGap) (restrictField (sideWindow W s) h) := by
      unfold boxNode; dsimp only; rw [ite_eq_left hF, P202.sw_eq hW.1]; rfl
    rw [e]; exact hh
  filter_upwards [ae_of_ae_map (P202.aem_pair hb p).restrict h2, ae_restrict_of_ae (P209.ae_valid hb p)]
    with x hx hv hJ
  have hbd : Bornology.IsBounded (points (P202.sw s x.2)) := by rw [P202.sw_eq hv.1]; exact hJ.2
  obtain ⟨R, hR⟩ := fits_of hbd
  have h3 := hx R hR
  have e : boxNode s R (x.2, liftAtWall x.1.1 x.2) = sideNode x.1.1 x.2 s := by
    unfold boxNode; dsimp only; rw [ite_eq_left hR, P202.sw_eq hv.1]; rfl
  rwa [e] at h3

omit hm hr in
theorem sideNode_same {J : AuxiliaryField} {W V : Wall} (h : SameWall W V) (s : Side) :
    sideNode J W s = sideNode J V s ∧ sideWindow W s = sideWindow V s := by
  have e2 : sideWindow W s = sideWindow V s := by unfold sideWindow; rw [P208.sameWall_side h s]
  have e1 := P208.sameWall_liftAtWall h J
  have e3 := P208.sameWall_datum h s
  refine ⟨?_, e2⟩
  unfold sideNode baseMean baseField
  rw [e1, e3, e2]

/-- **The sides of the walls carry what almost every field has.** -/
theorem walls_all (hb : U6_1b) (hh : U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∀ s, IsJordanWindow (sideWindow W s) →
      q (sideNode J W s) := by
  have : Countable Side := Finite.to_countable
  have h0 : ∀ᵐ x ∂P202.cam p, ∀ s, IsJordanWindow (sideWindow x.2 s) → q (sideNode x.1.1 x.2 s) :=
    ae_all_iff.2 fun s => cam_sides hm hr hb p s
  have h1 : ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs (walls p x.1) W → ∀ s, IsJordanWindow (sideWindow W s) →
      q (sideNode x.1 W s) := by
    filter_upwards [(P208.ae_wallCampbell_iff _ fun x : PalmSample => ∀ s, IsJordanWindow (sideWindow x.2 s) →
      q (sideNode x.1.1 x.2 s)).1 h0, (hh p).1.2.1] with x hx hs W hW s hJ
    obtain ⟨V, hV, hVW⟩ := hs.2 W hW
    have h3 := sideNode_same (J := x.1) hVW s
    rw [← h3.1]
    exact hx V hV s (h3.2 ▸ hJ)
  have hK : IsMarkovKernel (wallKernel p) := (hb p).2.2.1
  rw [← (hb p).2.1.2] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with J hJ
  obtain ⟨S, hS⟩ := hJ.exists
  exact hS

end
end CriticalFK.P211
