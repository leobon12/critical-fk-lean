import CriticalFK.P1490Edge
import CriticalFK.P1742Corner

/-! P1490, fourth part: the disk of a marked loop and its joined sphere: the chart `P579.ChartFor`. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P1490
open ST1 S03 I01 P490 P579

section Ring
variable {n : ℕ+} {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
  {e : TutteSide (representative m.map) ≃ RingDart D E}

/-- Darts with the same corner in the sphere of the loop are at the same vertex of the cut. -/
theorem ring_vertex (H : RingInOriginal m w D E e) {x y : RingDart D E}
    (h : sideOrigin _ (e.symm x) = sideOrigin _ (e.symm y)) :
    P160.originVertex w D E x = P160.originVertex w D E y := by
  have := P1742.orbit (representative m.map) (fun a => P160.originVertex w D E (e a)) (fun a => by
    rw [H.2.1, H.1]
    exact P160.originVertex_turn (e a)) h
  simpa only [Equiv.apply_symm_apply] using this

theorem disk_same {p : ℕ} {β : Type} (D : Disk p) (d : β) (f : DiskDart D → β)
    (hf : ∀ a, f (diskNext D (diskFlip D a)) = f a) {a c : DiskDart D}
    (h : S08.diskVertex D a = S08.diskVertex D c) : f a = f c := by
  obtain ⟨g, hg, -⟩ := P160.disk_lift D f d hf
  rw [← hg, ← hg, h]

end Ring

/-- Darts of the disk of a marked loop with the same corner have the same corner in the joined sphere. -/
theorem cut_corner {n : ℕ+} (m : MarkedLoop n) (red : Bool) {q} (hq : embeddedCut m = some q)
    {β : Type} (d : β) (f : DiskDart (cutSide red q).filling.2 → β)
    (hf : ∀ a, f (diskNext _ (diskFlip _ a)) = f a) {a c : DiskDart (cutSide red q).filling.2}
    (h : sideOrigin _ ((cutSide red q).dart a) = sideOrigin _ ((cutSide red q).dart c)) : f a = f c := by
  unfold embeddedCut at hq
  dsimp only at hq
  cases he : selectedCut m (bluePerimeter (representative m.map) m.loop)
      (redPerimeter (representative m.map) m.loop) <;> rw [he] at hq
  · simp only [bind, Option.bind] at hq; contradiction
  · simp only [bind, Option.bind] at hq
    split at hq
    · rename_i hex
      cases Option.some.inj hq
      cases red
      · exact disk_same _ d f hf (Sum.inl.inj (ring_vertex hex.choose_spec h))
      · exact disk_same _ d f hf (Sum.inr.inj (ring_vertex hex.choose_spec h))
    · contradiction

theorem cut_blue {n : ℕ+} (m : MarkedLoop n) (red : Bool) {q} (hq : embeddedCut m = some q) :
    (cutSide red q).blue = !red := by
  unfold embeddedCut at hq
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hq
  obtain ⟨q', -, hq⟩ := hq
  split_ifs at hq
  cases hq
  cases red <;> rfl

theorem joined_exists (red : Bool) (F : S08.Filling) (hF : 0 < F.1) :
    ∃ J, Coloured.joinedAt red F.2 = some J ∧ Coloured.ExactAt red J := by
  have hx : ∃ J : JoinedDisk F.1 F.2, Coloured.ExactAt red J := by
    obtain ⟨J, h1, h2, h3⟩ := P481.exists_joined F hF red
    exact ⟨J, h1, h2.flip, h2.face, h2.cross, h3⟩
  exact ⟨hx.choose, dite_eq_left hx, hx.choose_spec⟩

/-- **The chart**, for one sample whose disk has a positive perimeter. -/
theorem chart (red : Bool) (z : PalmSample) (hb : z.2.2.2 = false) {q} (hq : embeddedCut (markedLoop z) = some q)
    (y : TargetedSample) (hy : y.main = (cutSide red q).filling) (hp : 0 < y.main.1) :
    ∃ J h, Coloured.joinedAt red y.main.2 = some J ∧ ChartFor red z y J h := by
  obtain ⟨J, hJ, hE⟩ := joined_exists red y.main hp
  obtain ⟨main, c1, c2, c3, c4, c5, c6, c7⟩ := y
  have hy : main = (cutSide red q).filling := hy
  subst hy
  have hcol := cut_blue (markedLoop z) red hq
  have hg := P1253.embeddedCut_geometry (markedLoop z) hb hq
  have hR : P506.DiskGeometry (cutSide red q) := by cases red; exacts [hg.1, hg.2]
  have hL := P1742.geo hE
  let T := cutSide red q
  have key : Pair (M := representative J.sample.1) (N := zMap z) T.filling J.interior.dart T.dart J.anchor T.anchor (!red) := by
    refine ⟨hL, ?_, fun a c => ⟨?_, ?_⟩, hp⟩
    · rw [← hcol]; exact hR
    · exact fun h => P1742.corner_eq_of hE (fun a => sideOrigin _ (T.dart a)) (fun a => hR.turn a) h
    · exact fun h => cut_corner (markedLoop z) red hq (sideOrigin _ (.inl J.anchor))
        (fun a => sideOrigin _ (J.interior.dart a)) (fun a => hL.turn a) h
  have hcellL : (Coloured.interiorAt red J).cell = cellL T.filling J.interior.dart J.anchor (!red) := rfl
  have hcellR : (cutSide red q).cell = cellL (M := zMap z) T.filling T.dart T.anchor (!red) := by
    rw [← hcol]; rfl
  let φ := phi (M := representative J.sample.1) (N := zMap z) T.filling J.interior.dart T.dart T.anchor
  have hinj : Function.Injective (zPlace z) := P266.uniformization_injective _ _
  have hcell : (fun x => zPlace z (φ x)) '' (Coloured.interiorAt red J).cell = zPlace z '' (cutSide red q).cell := by
    rw [hcellL, hcellR, ← key.image_cell, image_image]
  have hside : ∀ a, (fun x => zPlace z (φ x)) '' tutteSideTrace _ ((Coloured.interiorAt red J).dart a) =
      zPlace z '' tutteSideTrace (zMap z) ((cutSide red q).dart a) := by
    intro a
    rw [← key.image_side a, image_image]; rfl
  refine ⟨J, fun x => zPlace z (φ x), hJ, ?_⟩
  constructor
  · exact (ST4.uniformization (zMap z).1 z.2.1.1.2).continuous.comp_continuousOn key.cont
  · exact fun x hx y hy h => key.inj hx hy (hinj h)
  · refine ⟨q, hq, Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_, hcell, ?_, hside⟩
    · change Option.map id _ = _; exact Option.map_id_apply
    · intro a t t' h1 h2 p
      obtain ⟨w, h3, h4⟩ := key.twin h1
      have : w = t' := Sum.inl.inj (h3.symm.trans h2)
      subst this
      exact congrArg (zPlace z) (key.phi_eq h4 (.inl ⟨a, h1⟩))
  · intro t ht
    obtain ⟨a, ha⟩ := ((P1487.good hL).flags_iff t).1 ht
    obtain ⟨t', -, h2⟩ := key.twin ha
    refine ⟨t', ?_⟩
    have := key.image_part h2 (A := univ) (fun p _ => .inl ⟨a, ha⟩)
    rw [image_univ, image_univ] at this
    rw [← this, image_image]
  · exact fun a => ⟨_, hside a⟩
  · intro d'
    rw [hcell, hcellL, hcellR, ← image_inter hinj]
    rcases key.edges rfl d' with ⟨d, h1, h2⟩ | h1
    · refine .inl ⟨d, h1, ?_⟩
      rw [← h2, image_image]
    · right
      refine (image_mono h1).trans ?_
      rw [image_image]; exact subset_rfl

end CriticalFK.P1490
#print axioms CriticalFK.P1490.chart
