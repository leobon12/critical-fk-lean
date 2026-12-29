import CriticalFK.P1292Plan
import CriticalFK.P1340Root

/-! P1524: localized tape transport. `P1340.capped_marked` relates the ambient map to the capped
disk; a correspondence of two maps can be inverted, which gives the direction needed here. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1524
open I01 S03 S08 S48 P656 P659

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}

theorem diskRel_flip {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m}
    {R : TutteSide M → TutteSide N → Prop} {D : EmbeddedDisk M} {E : EmbeddedDisk N}
    (h : DiskRel R D E) : DiskRel (fun b a => R a b) E D := by
  obtain ⟨hf, hd⟩ := h
  rcases D with ⟨D, f, t, b⟩
  rcases E with ⟨E, g, u, c⟩
  dsimp only at hf
  subst hf
  exact ⟨rfl, hd⟩

/-- The inverse correspondence. -/
def flip (S : Across x y) : Across y x where
  rel := fun b a => S.rel a b
  names := S.names.symm
  number := fun b a h => by rw [S.number a b h, Equiv.symm_apply_apply]
  coin := fun b a h => (S.coin a b h).symm

theorem marked_flip {S : Across x y} {twist : Bool} (hM : Marked S twist) :
    Marked (flip S) twist := by
  constructor
  intro E D h hb hp
  have h' : DiskRel S.rel D E := diskRel_flip h
  have hper : D.filling.1 = E.filling.1 := congrArg Sigma.fst h'.choose
  have hb' : E.blue = (twist ^^ D.blue) := by
    rw [hb]
    cases twist <;> cases E.blue <;> rfl
  obtain ⟨h1, h2⟩ := hM.seeds D E h' hb' (hper ▸ hp)
  exact ⟨h1.symm, fun j => (h2 j).symm⟩

theorem Gap1_of : CriticalFK.P1292.Gap1 := by
  intro k x D hi hD J hJ
  obtain ⟨S, hM, hS⟩ := P1340.capped_marked x hD hi hJ
  exact ⟨flip S, marked_flip hM, diskRel_flip hS⟩

#print axioms Gap1_of
end CriticalFK.P1524
