import CriticalFK.P492ChooseFrames

/-! The deterministic assembly at one sample of a coupling. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P492
open S48
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

theorem isLevelMap_transport {J J' : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2}
    {F : ChildFrames L} {G : ∀ n, Cap (J n) → ℂ}
    (h : ∀ n, J' n = J n) (hg : IsLevelMap T ω L J F G) :
    IsLevelMap T ω L J' F (fun n => h n ▸ G n) := by
  have he : J' = J := funext h
  subst J'
  simpa using hg

theorem sample_step
    (hcap : S48.CapSphere) (hmap : S48.LevelMap) (hlifts : S48.LevelLifts)
    (hhome : S48.NearHomeomorphism) (hnear : S48.LevelNear) (htree : S48.LevelTree)
    (hL : Level T ω L) (hcons : Consistent T ω L) (hlate : LateSmall T ω L)
    (harea : Tendsto (fun n => finiteArea (L.x n)) atTop (𝓝 (T.disk ω).totalArea))
    (d : ℕ) (hG : ∀ j, Her T d (T.shift j ω))
    (hn : ∀ j, (T.piece ω j).isSome → ∀ ε > 0, ∀ᶠ n in atTop,
      Near T d ε (L.child j n) (T.shift j ω)) :
    ∀ ε > 0, ∀ᶠ n in atTop, Near T (d + 1) ε (L.x n) ω := by
  obtain ⟨F, hF, htF⟩ := choose_childFrames hcap hL d hG hn
  have hp (n : ℕ) : 0 < (L.x n).1.1 := lt_of_lt_of_le (by decide : 0 < 2) (hL.2.1 n).1
  choose J hJ using fun n => (hcap (L.x n).1 (hp n)).1
  obtain ⟨G, hg⟩ := hmap Ω T ω L hL hcons F _ hF J hJ
  have hl := hlifts Ω T ω L hL F _ hF J hJ G hg
  obtain ⟨H, hH, hfollow⟩ := hhome (fun n => (L.x n).1) J (T.disk ω)
    hL.2.2.2.1.1 hL.1 hp hJ G hg.1 hg.2.1 hl
  have hg' := isLevelMap_transport hH hg
  obtain ⟨hs, ha⟩ := hnear Ω T ω L hL F _ hF H _ hg' hfollow
  have ht := htree Ω T ω L hL hlate F H ha harea d htF
  intro ε hε
  filter_upwards [hs ε hε, ht ε hε] with n hsn htn
  exact ⟨H n, hsn, htn⟩

#print axioms sample_step
end CriticalFK.P492
