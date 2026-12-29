import CriticalFK.P783Sides
import CriticalFK.P487Mobius
import CriticalFK.P513Action
import CriticalFK.P189Cut
import CriticalFK.P192Length

/-! P539: the intrinsic length of a loop does not depend on the Möbius chart of the sphere. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P539
open S08 S09 P484 P487

theorem pair_of_pos {s : ST2.State} {η : ST3.Loop} (h : 0 < intrinsicLength s η) :
    ∃ (p : QuantumPair) (side : Bool) (e : Bool → SphereClosureMap), ActualPair 2 (s,η,side) p e ∧ ProperPair p := by
  by_contra hc
  rw [intrinsicLength, dite_eq_right hc] at h
  exact lt_irrefl _ h

/-- Two states with one common Möbius chart: corresponding loops have the same length. -/
theorem length_moved {s s' : ST2.State} {N N' : ST3.Sphere ≃ₜ ST3.Sphere} (hN : ST2.IsMobius N) (hN' : ST2.IsMobius N')
    (hs : ST2.recoordinate 2 s.1 N = ST2.recoordinate 2 s'.1 N') {η : ST3.Loop} (hη : η.IsSimple)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace)
    (hi' : (OnePoint.infty : ST3.Sphere) ∉ (η.map (N.symm.trans N')).trace)
    (h : 0 < intrinsicLength s η) (h' : 0 < intrinsicLength s' (η.map (N.symm.trans N'))) :
    intrinsicLength s' (η.map (N.symm.trans N')) = intrinsicLength s η := by
  set m := N.symm.trans N' with hm
  obtain ⟨p, b, e, h1, h2⟩ := pair_of_pos h
  obtain ⟨p', b', e', h1', h2'⟩ := pair_of_pos h'
  rw [P189.intrinsicLength_eq P192.intrinsic_version_closed _ _ _ _ _ h1 h2,
    P189.intrinsicLength_eq P192.intrinsic_version_closed _ _ _ _ _ h1' h2']
  -- the side of the old loop which holds the new pole
  obtain ⟨sd, sd', hside⟩ : ∃ sd sd' : Bool, sideDomain (η.map m) sd' = m '' sideDomain η sd := by
    have h3 : m.symm OnePoint.infty ∉ η.trace := fun h4 => hi' (by
      rw [P38.loop_map_trace]; exact ⟨_, h4, m.apply_symm_apply _⟩)
    rcases (P495.sideDomains_twoSides hη hi).union.ge h3 with hb | hb
    · exact ⟨false, true, (P783.moved_sides hη hi m hb).1⟩
    · exact ⟨true, true, (P783.moved_sides hη hi m hb).1⟩
  obtain ⟨M, φ, a1, a2, a3, a4, a5⟩ := pair_side h1 h2 sd
  obtain ⟨M', φ', b1, b2, b3, b4, b5⟩ := pair_side h1' h2' sd'
  have hMm : ST2.IsMobius (M.trans m) := P46.isMobius_trans m M
    (P46.isMobius_trans N' N.symm hN' (P46.isMobius_symm N hN)) a1
  have hq : ST2.QGamma 2 = 2 := by norm_num [ST2.QGamma]
  have hMN : ST2.IsMobius (M.trans N.symm) := P46.isMobius_trans N.symm M (P46.isMobius_symm N hN) a1
  have hf : fieldAt s' (M.trans m) = fieldAt s M := by
    unfold P487.fieldAt
    congr 1
    have e1 : M.trans m = (M.trans N.symm).trans N' := rfl
    have e2 : (M.trans N.symm).trans N = M := by ext z; simp
    rw [e1, ← P65.recoordinate_comp 2 s'.1 N' _ hN' hMN, hq, ← hs]
    conv_rhs => rw [← e2]
    rw [← hq, P65.recoordinate_comp 2 s.1 N _ hN hMN]
  rw [← b5, ← a5, ← hf]
  refine mass_chart s' b1 b2 b3 hMm a2 a3 ?_
  rw [b4, hside, ← a4, image_image]
  rfl

end CriticalFK.P539
