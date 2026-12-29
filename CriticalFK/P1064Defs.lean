import CriticalFK.P1018Plan
import CriticalFK.P1085Extension
import CriticalFK.P205Level
import CriticalFK.P939Plane

/-! P1064: the rooted forest with traces in EVERY chart of every side.
`AngularTrace` reads one chart and dyadic sleeves only, and `sideChart` is
selected by epsilon. A trace in one chart is therefore not carried by a
Mobius map to the selected chart of the image. Traces in all charts are. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1064
open S10 P801 P203

/-- The constant trace `c` in all extended charts of the region. -/
def FullTrace {U : Window} (h : Fld U) (V : Region) (c : ℝ) : Prop :=
  ∀ f : SphereMap, Extended f disc V → InjOn f (closure disc) → AngularTrace h f c

/-- A level of the wall in one real field, read in all charts of both sides. -/
def FullLevel (h : PlaneField) (W : S10.Wall) (c : ℝ) : Prop :=
  (∃ k : ℤ, c = integerHeight W.level + (k : ℝ) * commonPeriod) ∧
    ∀ s, FullTrace h (W.side s) (sideHeight c s)

/-- The clause of `RootedSphereHierarchy` at one side. -/
def SideForest (h : PlaneField) (S : WallSystem) (W : S10.Wall) (s : Side) : Prop :=
  ∃ D : JordanHierarchy, SideTree h S W s D ∧
    (∀ a, D.tree.active a →
      volume (pt ⁻¹' (D.tree.domain a \
        ⋃ i, ⋃ (_ : D.tree.active (i :: a)), D.tree.domain (i :: a))) = 0) ∧
    ∀ a, D.tree.active a → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      Set.Infinite {i : ℕ | D.tree.active (i :: a) ∧
        D.height (i :: a) = D.height a + σ * (2 * heightGap)}

def Forest (a : ST3.Sphere) (h : PlaneField) (S : WallSystem) : Prop :=
  (∀ W, Occurs S W → ∃ c, FullLevel h W c) ∧
    ∀ W, Occurs S W → ∀ s, a ∉ W.side s → SideForest h S W s

/-- The part of the forest which is visible in one ball. The lift is a field
of the plane, of which only the restriction to the ball is prescribed. -/
def LocalForest (n : ℕ) (J : LocalAuxiliaryField (fieldBall n)) (S : WallSystem) : Prop :=
  ∃ h : PlaneField, reduceField commonPeriod (restrictField (fieldBall n) h) = J ∧
    ∀ W, Occurs S W → W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) →
      (∃ c, FullLevel h W c) ∧ ∀ s, pole ∉ W.side s → SideForest h S W s

def Avoids (z : ST3.Sphere) (S : WallSystem) : Prop :=
  ∀ W, Occurs S W → z ∉ W.loop.trace

/-- Inner traces: the cells of the nested tree carry their own heights. -/
def InnerTraces : Prop := ∀ U : Window, S43.BoundedDisk U → ∀ c : ℝ,
  ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ s, s ≠ [] → S43.ActiveNode U c h s →
    FullTrace h (onSphere (S43.nodeState U c h s).1) (S43.nodeState U c h s).2

/-- Outer traces: seen from outside, the boundary of a cell carries the
height of the parent. -/
def OuterTraces : Prop := ∀ U : Window, S43.BoundedDisk U → ∀ c : ℝ,
  ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ i s, S43.ActiveNode U c h (i :: s) →
    FullTrace h (closure (onSphere (S43.nodeState U c h (i :: s)).1))ᶜ
      (S43.nodeState U c h s).2

theorem isActualLevel_of_full {h : PlaneField} {W : S10.Wall} (hW : W.Valid) {c : ℝ}
    (hc : FullLevel h W c) : IsActualLevel h W c :=
  ⟨hc.1, fun s => hc.2 s _ (P205.sideChart_spec hW s).1 (P205.sideChart_spec hW s).2⟩

theorem rooted_of_forest {p : Bool} {a : ST3.Sphere} {h : PlaneField} {S : WallSystem}
    (hS : ValidSystem p S) (hf : Forest a h S) : RootedSphereHierarchy a h S :=
  ⟨fun W hW => Classical.epsilon_spec
    ((hf.1 W hW).imp fun _ hc => isActualLevel_of_full (hS.1 W hW).1 hc), hf.2⟩

/-- A side which avoids infinity stays in the ball which contains the loop. -/
theorem side_subset_disk {W : S10.Wall} (hW : W.Valid) {R : ℝ} (hR : 0 < R)
    (ht : W.loop.trace ⊆ S43.disk R) {s : Side} (hp : pole ∉ W.side s) :
    W.side s ⊆ S43.disk R := by
  obtain ⟨B, hB⟩ := P205.side_twoSides hW s
  have hpole : pole ∈ (S43.disk R)ᶜ := by
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have hd : Disjoint (S43.disk R)ᶜ W.loop.trace :=
    disjoint_left.mpr fun x hx hxt => hx (ht hxt)
  have hB' : (S43.disk R)ᶜ ⊆ B :=
    (hB.side_of (P939.compl_disk_connected hR) hd).resolve_left fun h => hp (h hpole)
  intro x hx
  by_contra hn
  exact hB.disj.le_bot ⟨hx, hB' hn⟩

/-- The walls of the tree below a bounded side stay in the ball as well. -/
theorem descendant_trace {W : S10.Wall} (hW : W.Valid) {n : ℕ}
    (ht : W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) {s : Side} (hp : pole ∉ W.side s)
    {D : JordanHierarchy} (h1 : D.tree.domain [] = W.side s) {a : Address}
    (hact : D.tree.active a) {V : S10.Wall} (hV : V.Valid) {t : Side}
    (hVt : V.side t = D.tree.domain a) : V.loop.trace ⊆ S43.disk ((n : ℝ) + 1) := by
  obtain ⟨B, hB⟩ := P205.side_twoSides hW s
  obtain ⟨C, hC⟩ := P205.side_twoSides hV t
  have hsub : V.side t ⊆ W.side s := by
    rw [hVt, ← h1]
    simpa only [List.append_nil] using
      D.tree.domain_suffix a [] (by simpa only [List.append_nil] using hact)
  calc V.loop.trace ⊆ closure (V.side t) := hC.clA
    _ ⊆ closure (W.side s) := closure_mono hsub
    _ = W.side s ∪ W.loop.trace := hB.closureA
    _ ⊆ _ := union_subset (side_subset_disk hW (by positivity) ht hp) ht

/-- Local forests only read the walls contained in the ball. -/
theorem localForest_congr {p : Bool} {n : ℕ} {J : LocalAuxiliaryField (fieldBall n)}
    {S T : WallSystem} (hS : ValidSystem p S) (hT : ValidSystem p T)
    (he : ∀ W : S10.Wall, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) → (Occurs S W ↔ Occurs T W))
    (hf : LocalForest n J S) : LocalForest n J T := by
  obtain ⟨h, hr, hw⟩ := hf
  refine ⟨h, hr, fun W hW ht => ?_⟩
  have hv := (hT.1 W hW).1
  obtain ⟨hl, hs⟩ := hw W ((he W ht).2 hW) ht
  refine ⟨hl, fun s hp => ?_⟩
  obtain ⟨D, ⟨h1, h2, h3, h4⟩, h5, h6⟩ := hs s hp
  have hside := side_subset_disk hv (by positivity) ht hp
  refine ⟨D, ⟨h1, h2, ?_, ?_⟩, h5, h6⟩
  · intro a ha hact
    obtain ⟨V, t, hV, hVt, hm⟩ := h3 a ha hact
    exact ⟨V, t, (he V (descendant_trace hv ht hp h1 hact (hS.1 V hV).1 hVt)).1 hV, hVt, hm⟩
  · intro V hV hsub
    exact h4 V ((he V (hsub.trans hside)).2 hV) hsub

end CriticalFK.P1064
