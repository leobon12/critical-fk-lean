import CriticalFK.P506Plan

noncomputable section
namespace CriticalFK.P1282
open I01 S03

/-- Lift the already supplied combinatorial rerooting by composing dart maps.
At perimeter zero the two disks are equal and the embedding is unchanged. -/
def RerootLifting : Prop :=
  ∀ (n : ℕ+) (M : ST1.Decorated n) (p : ℕ) (A A' : Disk p)
    (f : DiskDart A → TutteSide M) (t : ST1.Flag n) (blue : Bool) (i : ℕ),
    Function.Injective f → IsReroot A A' i →
    ∃ f' : DiskDart A' → TutteSide M, Function.Injective f' ∧
      EmbeddedReroot ⟨⟨p,A⟩,f,t,blue⟩ ⟨⟨p,A'⟩,f',t,blue⟩ i

/-- Restrict a bridge isomorphism to its summands, choosing anchors from the
two bridge boundary flags. This includes either or both point children. -/
def BridgeLifting : Prop :=
  ∀ (n : ℕ+) (M : ST1.Decorated n) (p q : ℕ) (A : Disk p) (B : Disk q)
    (T : EmbeddedDisk M), T.filling.1 = p+q+2 →
    DiskIsomorphism T.filling.2 (bridgeFlip A B) (bridgeNext A B)
      (bridgeCrossed A B) (.inr false) → P506.DiskGeometry T →
    ∃ (f : DiskDart A → TutteSide M) (g : DiskDart B → TutteSide M)
      (t u : ST1.Flag n), Function.Injective f ∧ Function.Injective g ∧
      EmbeddedBridge T.rootState ⟨⟨p,A⟩,f,t,T.blue⟩ ⟨⟨q,B⟩,g,u,T.blue⟩

theorem Gap2_from_lifts (hr : RerootLifting) (hb : BridgeLifting) : P506.Gap2 := by
  intro n M a b T _ hrep hgeo
  have hrep' := hrep
  obtain ⟨A,A',B,hroot,ha,hb',hper,hiso⟩ := hrep'
  rcases T with ⟨⟨k,C⟩,dart,anchor,blue⟩
  dsimp at hper
  subst k
  obtain ⟨f,g,t,u,hf,hg,hbridge⟩ := hb n M _ _ A B _ rfl hiso hgeo
  obtain ⟨f',hf',hrr⟩ := hr n M _ A A' f t blue _ hf hroot
  exact ⟨⟨⟨_,A'⟩,f',t,blue⟩, ⟨⟨_,B⟩,g,u,blue⟩,
    hrep,hgeo.injective,hf',hg,ha,hb',⟨⟨⟨_,A⟩,f,t,blue⟩,hrr,hbridge⟩⟩

end CriticalFK.P1282
