import CriticalFK.P1018Defs
import CriticalFK.P204WallCoordinates
import CriticalFK.P203WallMeasurable

/-! Wall systems under a homeomorphism of the sphere: measurability, validity
and the induced action on the unmarked collection. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1063
open S10 P1018

variable (f : ST3.Sphere ≃ₜ ST3.Sphere)

theorem measurable_mapWall : Measurable (mapWall f) := P204.measurable_wallImage f

theorem measurable_mapSystem : Measurable (mapSystem f) := by
  apply measurable_pi_iff.2
  intro n
  have hm := Lib.N34_2.measurable_option_elim
    (P203.measurable_someWall.comp (measurable_mapWall f)) (none : Option S10.Wall)
  have he : (fun S : WallSystem => mapSystem f S n) =
      (fun o : Option S10.Wall => o.elim none (some ∘ mapWall f)) ∘ fun S => S n := by
    funext S
    change (S n).map (mapWall f) = (S n).elim none (some ∘ mapWall f)
    cases S n <;> rfl
  rw [he]
  exact hm.comp (measurable_pi_apply n)

theorem mapSystem_eq_some {S : WallSystem} {n : ℕ} {W : S10.Wall} :
    mapSystem f S n = some W ↔ ∃ V, S n = some V ∧ mapWall f V = W := Option.map_eq_some_iff

theorem loop_map_injective : Function.Injective (fun L : ST3.Loop => L.map f) := by
  intro a b h
  have h' := congrArg (fun L : ST3.Loop => L.map f.symm) h
  dsimp only at h'
  rw [← P38.loop_map_trans, ← P38.loop_map_trans, Homeomorph.self_trans_symm,
    P38.loop_map_refl, P38.loop_map_refl] at h'
  exact h'

theorem mapSystem_valid {p : Bool} {S : WallSystem} (h : ValidSystem p S) :
    ValidSystem p (mapSystem f S) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro W ⟨n, hn⟩
    obtain ⟨V, hV, rfl⟩ := (mapSystem_eq_some f).1 hn
    obtain ⟨a, b, c, d⟩ := h1 V ⟨n, hV⟩
    exact ⟨P204.wallImage_valid f a, b, c, d⟩
  · intro n m W V hn hm hl
    obtain ⟨W', hW, rfl⟩ := (mapSystem_eq_some f).1 hn
    obtain ⟨V', hV, rfl⟩ := (mapSystem_eq_some f).1 hm
    exact h2 n m W' V' hW hV (loop_map_injective f hl)
  · intro ε hε
    obtain ⟨δ, hδ, hd⟩ := P12.Curve.map_diameter_small (X := ST3.LoopCircle) f (ε / 2) (by positivity)
    refine (h3 δ hδ).subset ?_
    rintro n ⟨W, hn, hW⟩
    obtain ⟨V, hV, rfl⟩ := (mapSystem_eq_some f).1 hn
    refine ⟨V, hV, ?_⟩
    by_contra hlt
    have h5 : (V.loop.map f).diameter ≤ ε / 2 := hd V.loop (not_le.1 hlt).le
    have h6 : ε ≤ (V.loop.map f).diameter := hW
    linarith
  · rintro W V ⟨n, hn⟩ ⟨m, hm⟩ hne
    obtain ⟨W', hW, rfl⟩ := (mapSystem_eq_some f).1 hn
    obtain ⟨V', hV, rfl⟩ := (mapSystem_eq_some f).1 hm
    change Disjoint (W'.loop.map f).trace (V'.loop.map f).trace
    rw [P38.loop_map_trace, P38.loop_map_trace, disjoint_image_iff f.injective]
    exact h4 W' V' ⟨n, hW⟩ ⟨m, hV⟩ fun h => hne (congrArg (fun L : ST3.Loop => L.map f) h)

theorem multiplicity_mapCollection (Γ : ST3.LoopCollection) (L : ST3.NonconstantLoop) :
    (ST3.mapCollection f Γ).multiplicity L = Γ.multiplicity ((P12.loopEquiv f).symm L) := by
  have he := P12.loopEquiv_small f
  have h : ST3.mapCollection f Γ = P12.collectionEquiv.symm
      (P12.Config.push (W := P12.loopWeight) (P12.loopEquiv f) he (P12.collectionEquiv Γ)) := by
    apply (ST3.imageCollection_exists_unique f Γ).unique (ST3.mapCollection_spec f Γ)
    exact ⟨P12.Config.pushOcc (W := P12.loopWeight) (P12.loopEquiv f) he
      (P12.collectionEquiv Γ), fun _ => rfl⟩
  rw [h]
  rfl

theorem enumerates_mapSystem {S : WallSystem} {Γ : ST3.LoopCollection} (h : Enumerates S Γ) :
    Enumerates (mapSystem f S) (ST3.mapCollection f Γ) := by
  intro L
  rw [multiplicity_mapCollection, h]
  congr 1
  ext n
  have hL : (((P12.loopEquiv f).symm L).val).map f = L.val :=
    congrArg Subtype.val ((P12.loopEquiv f).apply_symm_apply L)
  constructor
  · rintro ⟨W, hn, hW⟩
    exact ⟨mapWall f W, (mapSystem_eq_some f).2 ⟨W, hn, rfl⟩,
      (congrArg (fun L : ST3.Loop => L.map f) hW).trans hL⟩
  · rintro ⟨W, hn, hW⟩
    obtain ⟨V, hV, rfl⟩ := (mapSystem_eq_some f).1 hn
    exact ⟨V, hV, loop_map_injective f (hW.trans hL.symm)⟩

theorem unmarked_mapSystem {p : Bool} {S : WallSystem} (h : ValidSystem p S) :
    unmarked (mapSystem f S) = ST3.mapCollection f (unmarked S) :=
  P203.unmarked_eq_of_enumerates (enumerates_mapSystem f (P203.valid_enumerates_unmarked h))

end CriticalFK.P1063
