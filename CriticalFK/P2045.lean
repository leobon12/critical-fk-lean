import CriticalFK.P2045Seen
import CriticalFK.P1856Plan
import CriticalFK.P1315

/-! P2045: **`P1856.Gap10`**, equal pictures have equal extremal lengths. The flags of S near the confinement and the flags of S' at the same places have the
same incidences (`keeps_near`: the flags at a common point form a chain of neighbours, all near Z). So `P1315.value_eq` reads the extremal length of S on the uniformized sphere of S';
every curve which is accepted there is accepted by S' with the larger buffer, since every point moves by at most δ. -/
noncomputable section
open Set Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P2045
open I01 P1856 P705

/-- Flags at one point near Z: what coincides in S coincides in S'. -/
theorem keeps_near {S S' : Scene} {Z : Set ℂ} (hF : S.Fit) (hZ : S.Covers Z) (hA : ∀ a, S.Near Z a → S.AlikeAt S' a) {p : ST1.Triangle} :
    ∀ x y, Relation.EqvGen (ST1.FlagGluing S.map.1.val) x y → x.2 = p →
      S.real.placement (ST1.flagInclusion S.map.1.val x.1 p) ∈ pt '' Z →
      ∀ a c u u', S.flag a = some x.1 → S.flag c = some y.1 → S'.flag a = some u → S'.flag c = some u' →
        ST1.flagInclusion S'.map.1.val u p = ST1.flagInclusion S'.map.1.val u' p := by
  have near : ∀ a t, S.flag a = some t → S.real.placement (ST1.flagInclusion S.map.1.val t p) ∈ pt '' Z → S.Near Z a := fun a t h h1 => by
    refine ⟨_, ?_, h1⟩
    simp only [Scene.spot, h, Option.map_some, Option.getD_some]
    exact ⟨_, ⟨p, rfl⟩, rfl⟩
  intro x y h
  induction h with
  | rel x y hr =>
    obtain ⟨i, hi, rfl⟩ := hr
    rintro rfl hp a c u u' ha hc hu hu'
    have h1 := (((hA a (near a _ ha hp)).2 c).2.2 i).1 (by rw [ha, hc]; rfl)
    rw [hu, hu'] at h1
    obtain rfl := Option.some.inj h1
    exact (P1315.incl_iff _).2 (.rel _ _ ⟨i, hi, rfl⟩)
  | refl x =>
    intro _ hp a c u u' ha hc hu hu'
    have h1 := ((hA a (near a _ ha hp)).2 c).2.1.1 (ha.trans hc.symm)
    rw [hu, hu'] at h1
    rw [Option.some.inj h1]
  | symm x y h ih =>
    intro hy hp a c u u' ha hc hu hu'
    have hx : x.2 = p := (P1315.eqv_snd h).trans hy
    have h1 : ST1.flagInclusion S.map.1.val x.1 p = ST1.flagInclusion S.map.1.val y.1 p := (P1315.incl_iff _).2 (by
      subst hx; have := P1315.eqv_snd h; obtain ⟨y1, y2⟩ := y; dsimp only at this ⊢; subst this; exact h)
    exact (ih hx (by rw [h1]; exact hp) c a u' u hc ha hu' hu).symm
  | trans x y z h h' ih ih' =>
    intro hx hp a c u u' ha hc hu hu'
    have hy : y.2 = p := (P1315.eqv_snd h).symm.trans hx
    have h1 : ST1.flagInclusion S.map.1.val x.1 p = ST1.flagInclusion S.map.1.val y.1 p := (P1315.incl_iff _).2 (by
      subst hx; have := P1315.eqv_snd h; obtain ⟨y1, y2⟩ := y; dsimp only at this ⊢; subst this; exact h)
    have hp' := hp
    rw [h1] at hp'
    obtain ⟨b, hb⟩ := seen hF hZ (t := y.1) ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, hp'⟩
    have h2 := ((hA a (near a _ ha hp)).2 b).1
    rw [hb] at h2
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h2.symm
    exact (ih hx hp a b u v ha hb hu hv).trans (ih' hy hp' b c v u' hb hc hv hu')

theorem coordinates : P1315.Coordinates ChartRealization.coordinate := by
  rw [P1315.coordinate_eq]; exact P1315.cleanCoordinates

theorem spot_mem {S : Scene} {a : Spot} {t} (h : S.flag a = some t) (p : ST1.Triangle) :
    S.real.placement (ST1.flagInclusion S.map.1.val t p) ∈ S.spot a := by
  simp only [Scene.spot, h, Option.map_some, Option.getD_some]
  exact ⟨_, ⟨p, rfl⟩, rfl⟩

theorem transfer {S S' : Scene} {δ : ℝ} {Z : Set ℂ} {q k k' : ℕ} (hδ : 0 < δ) (h : S.Agree S' δ Z)
    (hZ : ∀ p, ∀ y ∈ (tests q k').confinement, dist p y ≤ δ → p ∈ pt '' Z) (hk : slack k + δ ≤ slack k') :
    S'.cost true q k' ≤ S.cost true q k := by
  have hsub : (tests q k).confinement ⊆ (tests q k').confinement := by
    rw [confinement_eq, confinement_eq]; exact P704.region_mono _ (by linarith)
  set O := (tests q k).confinement with hO
  have hnear : ∀ y ∈ O, ∀ p, dist p y ≤ δ → p ∈ pt '' Z := fun y hy p hp => hZ p y (hsub hy) hp
  -- the flags near the confinement with their places
  let J := {t : ST1.Flag (ST4.size S.real.sample.1) // (S.tile t ∩ O).Nonempty}
  have h1 : ∀ j : J, ∃ a, S.flag a = some j.1 := fun j => by
    obtain ⟨y, hy, hy'⟩ := j.2
    exact seen h.fits.1 h.covers.1 ⟨y, hy, hnear y hy' y (by rw [dist_self]; exact hδ.le)⟩
  choose A hA using h1
  have hN : ∀ j : J, S.Near Z (A j) := fun j => by
    obtain ⟨y, ⟨_, ⟨p, rfl⟩, rfl⟩, hy'⟩ := j.2
    exact ⟨_, spot_mem (hA j) p, hnear _ hy' _ (by rw [dist_self]; exact hδ.le)⟩
  have h2 : ∀ j : J, ∃ u, S'.flag (A j) = some u := fun j => by
    have := (h.alike _ (.inl (hN j))).1
    rw [hA j] at this
    exact Option.isSome_iff_exists.1 this.symm
  choose τ' hτ' using h2
  let τ : J → ST1.Flag (ST4.size S.real.sample.1) := Subtype.val
  have hclose : ∀ (j : J) p, dist (S.real.placement (ST1.flagInclusion S.map.1.val (τ j) p))
      (S'.real.placement (ST1.flagInclusion S'.map.1.val (τ' j) p)) ≤ δ := fun j p =>
    h.close (A j) (.inl (hN j)) _ (spot_mem (hA j) p) _ (spot_mem (hτ' j) p)
  have hin : ∀ (j : J) p, S.real.placement (ST1.flagInclusion S.map.1.val (τ j) p) ∈ pt '' Z := fun j p => by
    obtain ⟨y, hy, hy'⟩ := j.2
    exact hnear y hy' _ (h.fine.1 j.1 _ ⟨_, ⟨p, rfl⟩, rfl⟩ _ hy)
  have hin' : ∀ (j : J) p, S'.real.placement (ST1.flagInclusion S'.map.1.val (τ' j) p) ∈ pt '' Z := fun j p => by
    obtain ⟨y, ⟨_, ⟨p₀, rfl⟩, rfl⟩, hy'⟩ := j.2
    exact hnear _ hy' _ (by rw [dist_comm]; exact h.close (A j) (.inl (hN j)) _ (spot_mem (hA j) p₀) _ (spot_mem (hτ' j) p))
  have hK : P1315.Keeps S.map.1.val S'.map.1.val τ τ' := fun j l p hp =>
    keeps_near h.fits.1 h.covers.1 (fun a ha => h.alike a (.inl ha)) (τ j,p) (τ l,p) ((P1315.incl_iff _).1 hp) rfl (hin j p)
      (A j) (A l) _ _ (hA j) (hA l) (hτ' j) (hτ' l)
  have hK' : P1315.Keeps S'.map.1.val S.map.1.val τ' τ := fun j l p hp =>
    keeps_near h.fits.2 h.covers.2 (fun a ha => h.symm.alike a (.inl ha)) (τ' j,p) (τ' l,p) ((P1315.incl_iff _).1 hp) rfl (hin' j p)
      (A j) (A l) _ _ (hτ' j) (hτ' l) (hA j) (hA l)
  let _ : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  obtain ⟨u, hu, hu1⟩ := coordinates S.real
  obtain ⟨u', hu', hu1'⟩ := coordinates S'.real
  have hval := P1315.value_eq (τ := τ) (τ' := τ') hK hK' u hu u' hu' S.real.placement (tests q k) (P502.tests_open q k).2.1
    fun f ⟨_, ⟨p, rfl⟩, hf⟩ => ⟨⟨f, _, ⟨_, ⟨p, rfl⟩, rfl⟩, hf⟩, rfl⟩
  have hread (T : Scene) (v : ST1.FlagSphere T.map.1.val ≃ₜ ST1.Sphere) (hv : ∀ y, T.real.coordinate.symm y = T.real.placement (v.symm y)) (γ : S15.Curve ST1.Sphere) :
      S12.curveRead ((⟨T.real.coordinate.symm, T.real.coordinate.symm.continuous⟩ : C(ST1.Sphere,ST1.Sphere)).comp γ) =
        fun s => T.real.placement (v.symm (S12.curveRead γ s)) := funext fun s => by
    rw [curve_read]; exact hv _
  rw [cost_length, cost_length]
  simp only [hread S u hu1, hread S' u' hu1']
  rw [hval]
  refine length_mono fun η hη => ?_
  obtain ⟨hR, v, hv, h3, h4, h5⟩ := hη
  have hr : ∀ s, u'.symm (S12.curveRead η s) ∈ P1315.region S'.map.1.val τ' := fun s => by
    obtain ⟨y, hy, he⟩ : S12.curveRead η s ∈ u' '' P1315.region S'.map.1.val τ' := by
      unfold S12.curveRead; split_ifs <;> exact hR ⟨_, rfl⟩
    rw [← he, Homeomorph.symm_apply_apply]; exact hy
  -- the curve drawn in S
  let x : ℝ → ST1.Sphere := fun s => S.real.placement (P1315.move S.map.1.val τ' τ (u'.symm (S12.curveRead η s)))
  have hx : ∀ s, ∃ (j : J) (p : ST1.Triangle), S12.curveRead η s = u' (ST1.flagInclusion S'.map.1.val (τ' j) p) ∧
      x s = S.real.placement (ST1.flagInclusion S.map.1.val (τ j) p) := fun s => by
    obtain ⟨j, p, hp⟩ := mem_iUnion.1 (hr s)
    exact ⟨j, p, by rw [hp, Homeomorph.apply_symm_apply], by simp only [x, ← hp, P1315.move_apply hK']⟩
  have hm : ∀ (T : Set ℝ) (W : Set ST1.Sphere), MapsTo (P1315.places τ S.real.placement) (P1315.places τ' u' ⁻¹' (S12.curveRead η '' T)) W → x '' T ⊆ W := by
    rintro T W h6 _ ⟨s, hs, rfl⟩
    obtain ⟨j, p, h7, h8⟩ := hx s
    rw [h8]
    exact h6 (x := (j,p)) ⟨s, hs, h7⟩
  have hacc : (tests q k).Accepts x := by
    refine ⟨v, hv, fun i => ⟨(h3 i).1, ?_⟩, hm _ _ h4, fun r hr => ⟨(h5 r hr).1, hm _ _ (h5 r hr).2⟩⟩
    exact hm {v i} _ (by rw [image_singleton]; exact (h3 i).2) ⟨_, rfl, rfl⟩
  -- the motion
  let B : ST1.Sphere → ST1.Sphere := fun y => if S.real.placement.symm y ∈ P1315.region S.map.1.val τ
    then S'.real.placement (P1315.move S'.map.1.val τ τ' (S.real.placement.symm y)) else y
  have hB : ∀ (j : J) p, B (S.real.placement (ST1.flagInclusion S.map.1.val (τ j) p)) = S'.real.placement (ST1.flagInclusion S'.map.1.val (τ' j) p) := fun j p => by
    have h6 : ST1.flagInclusion S.map.1.val (τ j) p ∈ P1315.region S.map.1.val τ := mem_iUnion.2 ⟨j, p, rfl⟩
    simp only [B, Homeomorph.symm_apply_apply, h6, ite_true, P1315.move_apply hK]
  have hd : ∀ y, dist (B y) y ≤ slack k' - slack k := fun y => by
    refine le_trans ?_ (show δ ≤ _ by linarith)
    by_cases hy : S.real.placement.symm y ∈ P1315.region S.map.1.val τ
    · obtain ⟨j, p, hp⟩ := mem_iUnion.1 hy
      obtain rfl : S.real.placement (ST1.flagInclusion S.map.1.val (τ j) p) = y := by rw [hp, Homeomorph.apply_symm_apply]
      rw [hB, dist_comm]; exact hclose j p
    · simp only [B, hy, ite_false, dist_self]; exact hδ.le
  have hfin := accepts_through (q := q) (q' := q) (P704.fits_near hd (testCode q)) hacc
  have he : (fun s => S'.real.placement (u'.symm (S12.curveRead η s))) = fun s => B (x s) := funext fun s => by
    obtain ⟨j, p, h7, h8⟩ := hx s
    rw [h8, hB, h7, Homeomorph.symm_apply_apply]
  change (tests q k').Accepts fun s => S'.real.placement (u'.symm (S12.curveRead η s))
  rw [he]; exact hfin

theorem Gap10_of : CriticalFK.P1856.Gap10 :=
  ⟨1, le_rfl, fun _ _ _ _ _ _ _ hδ h hZ hk => transfer hδ h (by simpa only [one_mul] using hZ) (by rw [one_mul] at hk; exact hk)⟩

end CriticalFK.P2045
#print axioms CriticalFK.P2045.Gap10_of
