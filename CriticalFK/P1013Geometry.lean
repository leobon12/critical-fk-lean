import CriticalFK.P1013Base
import CriticalFK.P1013Defs

/-! The passage from counted, normalized side trees to one real lift on
the original sample space is deterministic and does not need a new gap. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1013
open S10 P801

/-- Shift every height by the same constant, preserving the entire tree. -/
def translateHierarchy (D : JordanHierarchy) (d : ℝ) : JordanHierarchy where
  tree := D.tree
  height a := D.height a + d
  root_active := D.root_active
  jordan := D.jordan
  steps := by
    intro i a ha
    rcases D.steps i a ha with h | h
    · left; linarith
    · right; linarith
  finite_large := D.finite_large
  dense_children := D.dense_children
  shrink := D.shrink

theorem translate_regular {D : JordanHierarchy} (hD : TreeRegular D) (d : ℝ) :
    TreeRegular (translateHierarchy D d) := by
  refine ⟨hD.1, ?_⟩
  intro a ha σ hσ
  apply (hD.2 a ha σ hσ).mono
  rintro i ⟨hi, he⟩
  refine ⟨hi, ?_⟩
  change D.height (i :: a) + d = D.height a + d + σ * (2 * heightGap)
  linarith

theorem realSideMean_change {J : AuxiliaryField} {W : S10.Wall}
    (hW : W.Valid) {h k v : PlaneField} (hh : IsRealLift J h)
    (hk : IsRealLift J k) (hv : LiftAtWall J W v)
    {φ : PlaneTest} (hφ : mass φ = 1) (s : Side) :
    realSideMean h W s = realSideMean k W s + (h φ - k φ) := by
  have h1 := (P205.actualLevel_eq hW hh hv hφ).2
  have h2 := (P205.actualLevel_eq hW hk hv hφ).2
  unfold realSideMean sideHeight
  rw [h1, h2]
  ring

theorem sideTree_translate {S : WallSystem} {W : S10.Wall} {s : Side}
    {h k : PlaneField} {D : JordanHierarchy} {d : ℝ}
    (hW : Occurs S W) (hD : SideTree k S W s D)
    (he : ∀ V, Occurs S V → ∀ t, realSideMean h V t = realSideMean k V t + d) :
    SideTree h S W s (translateHierarchy D d) := by
  refine ⟨hD.1, ?_, ?_, hD.2.2.2⟩
  · change D.height [] + d = realSideMean h W s
    rw [hD.2.1, he W hW s]
  · intro a hn ha
    obtain ⟨V, t, hV, hs, hc⟩ := hD.2.2.1 a hn ha
    refine ⟨V, t, hV, hs, ?_⟩
    change realSideMean h V t = D.height a + d
    rw [he V hV t, hc]

/-- Countably many wall-normalized trees give the geometry in one fixed
representative of the auxiliary field. The shift is constant on each whole
tree, not chosen separately at its nodes. -/
theorem spherical_of_regularPalm {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) {L : PalmSample → PlaneField}
    (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2)
    (ht : RegularPalmTrees Q L) :
    ∀ᵐ x ∂Q, ∃ h : PlaneField, IsRealLift x.1 h ∧ SphericalHierarchy h x.2 := by
  obtain ⟨φ, hφ, -⟩ := P205.exists_mass_one (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)
  have hl := ae_wallCampbell_iff.1 hQ.2.2.2.2.2.2.1
  have ht' := ae_wallCampbell_iff.1 ht
  have he' := ae_wallCampbell_iff.1 he
  filter_upwards [hQ.2.2.1, hl, ht', he'] with x hx hl ht he
  have hj : IsRealLift x.1 x.1.rep := Lib.N21_2Fin.reduce_rep commonPeriod_pos x.1
  refine ⟨x.1.rep, hj, ?_, ?_⟩
  · intro W hW
    exact (P205.actualLevel_eq (hx.1.1 W hW).1 hj (hl W hW) hφ).1
  · intro W hW s
    obtain ⟨D, hD, -, hr⟩ := ht W hW s
    have hk : IsRealLift x.1 (L (x, W)) := by
      rw [he W hW]
      exact (hl W hW).1
    let d := x.1.rep φ - L (x, W) φ
    have hm : ∀ V, Occurs x.2 V → ∀ t,
        realSideMean x.1.rep V t = realSideMean (L (x, W)) V t + d := by
      intro V hV t
      exact realSideMean_change (hx.1.1 V hV).1 hj hk (hl V hV) hφ t
    exact ⟨translateHierarchy D d, sideTree_translate hW hD hm,
      translate_regular hr d⟩

theorem fullSphereGibbs_of_regularPalm {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) {L : PalmSample → PlaneField}
    (hm : Measurable L)
    (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2)
    (ht : RegularPalmTrees Q L) (hf : PalmFresh Q L) : FullSphereGibbs Q := by
  refine ⟨spherical_of_regularPalm hQ he ht, L, hm, he, ?_, hf⟩
  filter_upwards [ht] with x hx s
  obtain ⟨D, hd, hr, -⟩ := hx s
  exact ⟨D, hd, hr⟩

end CriticalFK.P1013
