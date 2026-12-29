import CriticalFK.P2045
import CriticalFK.P2053Carry

/-! P2053: two scenes with the same picture near a set X. The flags near X correspond (`pairing`), so the glued surfaces near X are homeomorphic, and drawn on the sphere
this is a small motion (`Pairing.motion`). -/
noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P2053
open I01 P1856

/-- The flags whose tile comes near X. -/
abbrev Close (S : Scene) (δ : ℝ) (X : Set ST1.Sphere) := {t : ST1.Flag (ST4.size S.real.sample.1) // ∃ p ∈ S.tile t, ∃ x ∈ X, dist x p ≤ 13 * δ}

/-- The point p of the flag t, drawn. -/
def Scene.at (S : Scene) (t : ST1.Flag (ST4.size S.real.sample.1)) (p : ST1.Triangle) : ST1.Sphere := S.real.placement (ST1.flagInclusion S.map.1.val t p)

theorem at_mem (S : Scene) (t) (p : ST1.Triangle) : Scene.at S t p ∈ S.tile t := ⟨_, ⟨p, rfl⟩, rfl⟩

structure Pairing (S S' : Scene) (δ : ℝ) (Z : Set ℂ) (X : Set ST1.Sphere) (τ' : Close S δ X → ST1.Flag (ST4.size S'.real.sample.1)) : Prop where
  keeps : P1315.Keeps S.map.1.val S'.map.1.val Subtype.val τ'
  keeps' : P1315.Keeps S'.map.1.val S.map.1.val τ' Subtype.val
  near : ∀ j p, dist (Scene.at S j.1 p) (Scene.at S' (τ' j) p) ≤ δ
  inside : ∀ (j : Close S δ X) p, Scene.at S j.1 p ∈ pt '' Z
  inside' : ∀ j p, Scene.at S' (τ' j) p ∈ pt '' Z
  onto : ∀ u p, (∃ x ∈ X, dist x (Scene.at S' u p) ≤ 12 * δ) → ∃ j, τ' j = u
  across : ∀ (j k : Close S δ X) i, k.1 = ST1.across S.map.1.val i j.1 → τ' k = ST1.across S'.map.1.val i (τ' j)

theorem pairing {S S' : Scene} {δ : ℝ} {Z : Set ℂ} {X : Set ST1.Sphere} (hδ : 0 < δ) (h : S.Agree S' δ Z)
    (hX : ∀ x ∈ X, ∀ p, dist p x ≤ 15 * δ → p ∈ pt '' Z) : ∃ τ', Pairing S S' δ Z X τ' := by
  have hin : ∀ (j : Close S δ X) p, ∃ x ∈ X, dist (Scene.at S j.1 p) x ≤ 14 * δ := fun j p => by
    obtain ⟨y, hy, x, hx, h1⟩ := j.2
    refine ⟨x, hx, ?_⟩
    rw [dist_comm] at h1
    linarith [h.fine.1 j.1 _ (at_mem S j.1 p) _ hy, dist_triangle (Scene.at S j.1 p) y x]
  have hZ : ∀ (j : Close S δ X) p, Scene.at S j.1 p ∈ pt '' Z := fun j p => by
    obtain ⟨x, hx, h1⟩ := hin j p
    exact hX x hx _ (by linarith)
  have h1 : ∀ j : Close S δ X, ∃ a, S.flag a = some j.1 := fun j =>
    P2045.seen h.fits.1 h.covers.1 ⟨_, at_mem S j.1 P1315.center, hZ j _⟩
  choose A hA using h1
  have hN : ∀ j : Close S δ X, S.Near Z (A j) := fun j => ⟨_, P2045.spot_mem (hA j) P1315.center, hZ j _⟩
  have h2 : ∀ j : Close S δ X, ∃ u, S'.flag (A j) = some u := fun j => by
    have := (h.alike _ (.inl (hN j))).1
    rw [hA j] at this
    exact Option.isSome_iff_exists.1 this.symm
  choose τ' hτ' using h2
  have hclose : ∀ j p, dist (Scene.at S j.1 p) (Scene.at S' (τ' j) p) ≤ δ := fun j p =>
    h.close (A j) (.inl (hN j)) _ (P2045.spot_mem (hA j) p) _ (P2045.spot_mem (hτ' j) p)
  have hZ' : ∀ j p, Scene.at S' (τ' j) p ∈ pt '' Z := fun j p => by
    obtain ⟨x, hx, h1⟩ := hin j p
    refine hX x hx _ ?_
    linarith [hclose j p, dist_triangle (Scene.at S' (τ' j) p) (Scene.at S j.1 p) x, dist_comm (Scene.at S' (τ' j) p) (Scene.at S j.1 p)]
  refine ⟨τ', fun j l p hp => ?_, fun j l p hp => ?_, hclose, hZ, hZ', ?_, ?_⟩
  · exact P2045.keeps_near h.fits.1 h.covers.1 (fun a ha => h.alike a (.inl ha)) (j.1,p) (l.1,p) ((P1315.incl_iff _).1 hp) rfl (hZ j p)
      (A j) (A l) _ _ (hA j) (hA l) (hτ' j) (hτ' l)
  · exact P2045.keeps_near h.fits.2 h.covers.2 (fun a ha => h.symm.alike a (.inl ha)) (τ' j,p) (τ' l,p) ((P1315.incl_iff _).1 hp) rfl (hZ' j p)
      (A j) (A l) _ _ (hτ' j) (hτ' l) (hA j) (hA l)
  · rintro u p ⟨x, hx, h3⟩
    have hu : Scene.at S' u p ∈ pt '' Z := hX x hx _ (by rw [dist_comm]; linarith)
    obtain ⟨a, ha⟩ := P2045.seen h.fits.2 h.covers.2 ⟨_, at_mem S' u p, hu⟩
    have hna : S'.Near Z a := ⟨_, P2045.spot_mem ha p, hu⟩
    have h4 := (h.alike a (.inr hna)).1
    rw [ha] at h4
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h4
    have h5 : dist (Scene.at S t p) (Scene.at S' u p) ≤ δ := h.close a (.inr hna) _ (P2045.spot_mem ht p) _ (P2045.spot_mem ha p)
    let j : Close S δ X := ⟨t, _, at_mem S t p, x, hx, by
      linarith [dist_triangle x (Scene.at S' u p) (Scene.at S t p), dist_comm (Scene.at S' u p) (Scene.at S t p)]⟩
    refine ⟨j, ?_⟩
    have h6 := ((h.alike _ (.inl (hN j))).2 a).2.1.1 ((hA j).trans ht.symm)
    rw [hτ', ha] at h6
    exact Option.some.inj h6
  · intro j k i hk
    have h6 := (((h.alike _ (.inl (hN j))).2 (A k)).2.2 i).1 (by rw [hA, hA, hk]; rfl)
    rw [hτ', hτ'] at h6
    exact (Option.some.inj h6).symm

namespace Pairing
variable {S S' : Scene} {δ : ℝ} {Z : Set ℂ} {X : Set ST1.Sphere} {τ' : Close S δ X → ST1.Flag (ST4.size S'.real.sample.1)}

/-- The motion on the glued surface. -/
abbrev lift (τ' : Close S δ X → ST1.Flag (ST4.size S'.real.sample.1)) : ST1.FlagSphere S.map.1.val → ST1.FlagSphere S'.map.1.val :=
  P1315.move S'.map.1.val Subtype.val τ'

/-- The motion on the sphere. -/
def push (τ' : Close S δ X → ST1.Flag (ST4.size S'.real.sample.1)) (y : ST1.Sphere) : ST1.Sphere := S'.real.placement (lift τ' (S.real.placement.symm y))

def pull (τ' : Close S δ X → ST1.Flag (ST4.size S'.real.sample.1)) (y : ST1.Sphere) : ST1.Sphere :=
  S.real.placement (P1315.move S.map.1.val τ' (Subtype.val : Close S δ X → _) (S'.real.placement.symm y))

theorem push_at (H : Pairing S S' δ Z X τ') (j : Close S δ X) (p : ST1.Triangle) : push τ' (Scene.at S j.1 p) = Scene.at S' (τ' j) p := by
  unfold push Scene.at lift
  rw [Homeomorph.symm_apply_apply, P1315.move_apply H.keeps]

theorem pull_at (H : Pairing S S' δ Z X τ') (j : Close S δ X) (p : ST1.Triangle) : pull τ' (Scene.at S' (τ' j) p) = Scene.at S j.1 p := by
  unfold pull Scene.at
  rw [Homeomorph.symm_apply_apply, P1315.move_apply H.keeps']

theorem mem_dom {T : Scene} {J : Type} {τ : J → ST1.Flag (ST4.size T.real.sample.1)} {y : ST1.Sphere} :
    y ∈ T.real.placement '' P1315.region T.map.1.val τ ↔ ∃ j p, y = Scene.at T (τ j) p := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hx
    exact ⟨j, p, rfl⟩
  · rintro ⟨j, p, rfl⟩
    exact ⟨_, mem_iUnion.2 ⟨j, p, rfl⟩, rfl⟩

theorem exists_at (T : Scene) (y : ST1.Sphere) : ∃ t p, y = Scene.at T t p := by
  obtain ⟨t, p, h⟩ := P1315.exists_flag (T.real.placement.symm y)
  exact ⟨t, p, by unfold Scene.at; rw [h, Homeomorph.apply_symm_apply]⟩

theorem motion (H : Pairing S S' δ Z X τ') (hδ : 0 < δ) (hc : IsClosed X) (hne : X.Nonempty) :
    Motion δ X (S.real.placement '' P1315.region S.map.1.val (Subtype.val : Close S δ X → _)) (S'.real.placement '' P1315.region S'.map.1.val τ') (push τ') (pull τ') := by
  have near : ∀ y, ∀ x ∈ X, dist x y ≤ 13 * δ → y ∈ S.real.placement '' P1315.region S.map.1.val (Subtype.val : Close S δ X → _) := by
    intro y x hx h1
    obtain ⟨t, p, rfl⟩ := exists_at S y
    exact mem_dom.2 ⟨⟨t, _, at_mem S t p, x, hx, h1⟩, p, rfl⟩
  have small : ∀ x ∈ S.real.placement '' P1315.region S.map.1.val (Subtype.val : Close S δ X → _), dist (push τ' x) x ≤ δ := by
    intro x hx
    obtain ⟨j, p, rfl⟩ := mem_dom.1 hx
    rw [H.push_at, dist_comm]; exact H.near j p
  constructor
  · exact hδ
  · exact hc
  · exact hne
  · refine S'.real.placement.continuous.comp_continuousOn ((P1315.move_continuousOn H.keeps).comp S.real.placement.symm.continuous.continuousOn ?_)
    rintro _ ⟨x, hx, rfl⟩; rwa [Homeomorph.symm_apply_apply]
  · refine S.real.placement.continuous.comp_continuousOn ((P1315.move_continuousOn H.keeps').comp S'.real.placement.symm.continuous.continuousOn ?_)
    rintro _ ⟨x, hx, rfl⟩; rwa [Homeomorph.symm_apply_apply]
  · intro x hx
    obtain ⟨j, p, rfl⟩ := mem_dom.1 hx
    rw [H.push_at]; exact mem_dom.2 ⟨j, p, rfl⟩
  · intro x hx
    obtain ⟨j, p, rfl⟩ := mem_dom.1 hx
    rw [H.pull_at]; exact mem_dom.2 ⟨j, p, rfl⟩
  · intro x hx
    obtain ⟨j, p, rfl⟩ := mem_dom.1 hx
    rw [H.push_at, H.pull_at]
  · intro x hx
    obtain ⟨j, p, rfl⟩ := mem_dom.1 hx
    rw [H.pull_at, H.push_at]
  · exact small
  · exact fun y x hx h1 => near y x hx (by linarith)
  · intro y x hx h1
    have h2 := small x (near x x hx (by rw [dist_self]; positivity))
    obtain ⟨u, p, rfl⟩ := exists_at S' y
    obtain ⟨j, rfl⟩ := H.onto u p ⟨x, hx, by linarith [dist_triangle x (push τ' x) (Scene.at S' u p), dist_comm x (push τ' x)]⟩
    exact mem_dom.2 ⟨j, p, rfl⟩
  · intro x hx
    obtain ⟨j, p, rfl⟩ := mem_dom.1 hx
    obtain ⟨z, -, hz⟩ := H.inside j p
    exact ⟨z, hz⟩
  · intro x hx
    obtain ⟨j, p, rfl⟩ := mem_dom.1 hx
    obtain ⟨z, -, hz⟩ := H.inside' j p
    exact ⟨z, hz⟩

end Pairing
end CriticalFK.P2053
