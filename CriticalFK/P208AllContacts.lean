import CriticalFK.P208Basis
import CriticalFK.P208FirstContact
import CriticalFK.P209Loops

noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

theorem validPair_of_properArc {J : AuxiliaryField} {W V : Wall}
    (hW : W.Valid) {B : Window} {a : ArcData} (ha : ProperArc B V a.arc)
    (s : Side) (hside : a.arc.trace ⊆ W.side s) :
    ValidPair (initialRecord (J, W, V, a)) s := by
  obtain ⟨_, hs⟩ := P205.side_twoSides hW s
  refine ⟨hW, ha.1, ?_, ha.2.1, hside, hs.disjA.symm.mono_right hside⟩
  exact ⟨a.arc.start, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
    a.arc.finish, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ha.2.1⟩

/-- The contact rule holds for all selected walls, on a single event. Its
countable exhaustion uses only positive-radius rational coordinate balls. -/
theorem selected_all_contact_level_of (hb : S10.U6_1b) (hh : S10.U6_1h)
    (hl : S10.L6_2) (h4 : S10.L6_4) (p q : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W V, Occurs (walls p J) W → Occurs (walls q J) V →
      ∀ s, (V.loop.trace ∩ W.side s).Nonempty →
        (V.loop.trace ∩ W.loop.trace).Nonempty →
          actualLevel (liftAtWall J W) V = W.datum s := by
  have hc := ae_all_iff.mpr (fun b : BallCode =>
    selected_contact_level_of hb hh hl h4 p q (codedBall b) (codedBall_coordinate b))
  filter_upwards [hc, (hh p).1.2.2, (hh q).1.2.2] with J hcontact hp hq
  intro W V hW hV s hside hmeet
  have hWv := (hp.1 W hW).1
  have hVv := (hq.1 V hV).1
  obtain ⟨b, a, ha, haS⟩ := properArc_on_side hWv hVv s hside hmeet
  let a' : ArcData := ⟨a, V.level⟩
  exact hcontact b W V hW hV a' ha rfl s
    (validPair_of_properArc hWv ha s haS)
    (firstContact_of_properArc hWv hVv ha s haS hmeet)

theorem loop_preconnected {W : Wall} (hW : W.Valid) : IsPreconnected W.loop.trace := by
  rw [← wallParam_turn hW 0]
  exact isPreconnected_Icc.image _ (wallParam_cont hW).continuousOn

/-- If a scalar has to equal the two distinct side data at every entry,
a connected loop cannot cross the wall. -/
theorem noCrossing_of_entry_levels {W V : Wall} (hW : W.Valid) (hV : V.Valid)
    (c : ℝ) (hc : ∀ s, (W.loop.trace ∩ V.side s).Nonempty →
      (W.loop.trace ∩ V.loop.trace).Nonempty → c = V.datum s) :
    NoCrossing W V := by
  classical
  have hs := P209.wall_sides hV
  by_contra hn
  obtain ⟨hnL, hnR⟩ := not_or.mp hn
  obtain ⟨x, hxW, hxL⟩ := not_subset.mp hnL
  obtain ⟨y, hyW, hyR⟩ := not_subset.mp hnR
  have hxV : x ∉ V.loop.trace := fun h => hxL (hs.clA h)
  have hyV : y ∉ V.loop.trace := fun h => hyR (hs.clB h)
  have hxR : x ∈ V.right := (hs.union ▸ hxV : x ∈ V.left ∪ V.right).resolve_left
    (fun h => hxL (subset_closure h))
  have hyL : y ∈ V.left := (hs.union ▸ hyV : y ∈ V.left ∪ V.right).resolve_right
    (fun h => hyR (subset_closure h))
  have hm : (W.loop.trace ∩ V.loop.trace).Nonempty := by
    by_contra hm
    have hd : Disjoint W.loop.trace V.loop.trace := disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp hm)
    rcases hs.side_of (loop_preconnected hW) hd with h | h
    · exact hxL (subset_closure (h hxW))
    · exact hyR (subset_closure (h hyW))
  have hleft := hc .left ⟨y, hyW, hyL⟩ hm
  have hright := hc .right ⟨x, hxW, hxR⟩ hm
  have he : V.datum .left = V.datum .right := hleft.symm.trans hright
  simp only [Wall.datum, sideHeight, Side.sign] at he
  linarith [heightGap_pos]

theorem compatibleSystem_of_entry_levels {J : AuxiliaryField} {S T : WallSystem}
    {p q : Bool} (hS : ValidSystem p S) (hT : ValidSystem q T)
    (hc : ∀ W V, Occurs T W → Occurs S V → ∀ s,
      (V.loop.trace ∩ W.side s).Nonempty → (V.loop.trace ∩ W.loop.trace).Nonempty →
        actualLevel (liftAtWall J W) V = W.datum s) : CompatibleSystem J S T := by
  intro W V hW hV
  refine ⟨noCrossing_of_entry_levels (hS.1 W hW).1 (hT.1 V hV).1
    _ (hc V W hV hW), ?_⟩
  intro s htouch
  obtain ⟨a, -, haW, haS⟩ := htouch.2
  exact hc V W hV hW s ⟨a.run (1/2),
    haW ⟨1/2, by norm_num, rfl⟩, haS (P209.half_mem a)⟩ htouch.1

theorem P6_1_geometry_withCampbell_of (hb : S10.U6_1b) (hh : S10.U6_1h)
    (hl : S10.L6_2) (h4 : S10.L6_4) : S10.P6_1_geometry := by
  filter_upwards [selected_all_contact_level_of hb hh hl h4 false true,
    selected_all_contact_level_of hb hh hl h4 true false,
    (hh false).1.2.2, (hh true).1.2.2] with J hft htf hf ht
  refine ⟨compatibleSystem_of_entry_levels hf ht htf,
    compatibleSystem_of_entry_levels ht hf hft, ?_⟩
  intro p; cases p <;> assumption

theorem P6_1_geometry_of (hb : S10.U6_1b) (hh : S10.U6_1h)
    (hl : S10.L6_2) (h4 : S10.L6_4) : S10.P6_1_geometry :=
  P6_1_geometry_withCampbell_of hb hh hl h4

end CriticalFK.P208
