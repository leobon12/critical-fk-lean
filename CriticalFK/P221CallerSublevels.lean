import CriticalFK.P221CallerLevels
import CriticalFK.P221BallShift

/-! Recovering caller domains and both fresh layers from the comparison
root's full-wall sublevels. The raw-drawing identity is kept explicit. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem component_compl_eq_sdiff_of_frontier {X : Type*} [TopologicalSpace X]
    (R T : Set X) (hR : IsOpen R) (hfront : frontier R ⊆ T)
    {x : X} (hx : x ∈ R \ T) :
    connectedComponentIn Tᶜ x = connectedComponentIn (R \ T) x := by
  have hsub : connectedComponentIn Tᶜ x ⊆ R := by
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hR
      ⟨x, mem_connectedComponentIn hx.2, hx.1⟩
    rintro y ⟨hyc, hy⟩
    by_contra hyR
    exact connectedComponentIn_subset Tᶜ x hy
      (hfront ⟨hyc, fun h => hyR (interior_subset h)⟩)
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.2)
      (fun y hy => ⟨hsub hy, connectedComponentIn_subset Tᶜ x hy⟩)
  · exact connectedComponentIn_mono x (fun _ h => h.2)

def callerGraphLevel (S : WallSystem) (root : ℕ)
    (C : UnroutedCaller) (k : Fin 3) : Set ℂ :=
  (pt ⁻¹' fullWallBall S root (C.depth + k.val))ᶜ

theorem callerGraphLevel_antitone (S : WallSystem) (root : ℕ) (C : UnroutedCaller) :
    Antitone (callerGraphLevel S root C) := by
  intro i j hij x hx hi
  exact hx (fullWallBall_mono S root (Nat.add_le_add_left hij _) hi)

theorem callerLevel_eq_graphLevel (S : WallSystem) (root : ℕ)
    (C : UnroutedCaller) (offset : ℕ) (hdepth : C.depth = offset + C.address.length)
    (hraw : ∀ n, rawDrawing C.root.domain C.root.mean C.root.field n ∩
      points C.root.domain =
      (pt ⁻¹' fullWallBall S root (offset + n)) ∩ points C.root.domain)
    (k : Fin 3) :
    callerLevel C k = points C.root.domain ∩ callerGraphLevel S root C k := by
  ext x
  have he := Set.ext_iff.mp (hraw (C.address.length + k.val)) x
  simp only [mem_inter_iff, mem_preimage] at he
  simp only [callerLevel, callerGraphLevel, mem_sdiff, mem_inter_iff,
    mem_compl_iff, mem_preimage, hdepth, Nat.add_assoc]
  exact ⟨fun h => ⟨h.1, fun hx => h.2 ((he.mpr ⟨hx, h.1⟩).1)⟩,
    fun h => ⟨h.1, fun hx => h.2 ((he.mp ⟨hx, h.1⟩).1)⟩⟩

/-- This identifies the whole domain as a global complementary component;
the remote base side is no longer part of the component reader. -/
theorem caller_graph_component (S : WallSystem) (root : ℕ)
    (C : UnroutedCaller) (hR : RawDirichletReads C.root)
    (hne : (points C.node.domain).Nonempty)
    (hlevel : callerLevel C 0 = points C.root.domain ∩ callerGraphLevel S root C 0)
    (hfront : frontier (points C.root.domain) ⊆ pt ⁻¹' fullWallBall S root C.depth) :
    ∃ x, x ∈ points C.node.domain ∧
      points C.node.domain = connectedComponentIn (callerGraphLevel S root C 0) x := by
  obtain ⟨x, hx, he⟩ := callerLevel_component C hR hne
  have hxL : x ∈ callerLevel C 0 := connectedComponentIn_subset _ _ (he ▸ hx)
  rw [hlevel] at he hxL
  have hcomp := component_compl_eq_sdiff_of_frontier (points C.root.domain)
    (pt ⁻¹' fullWallBall S root C.depth) C.root.domain.isOpen hfront
    (show x ∈ points C.root.domain \ pt ⁻¹' fullWallBall S root C.depth from hxL)
  refine ⟨x, hx, ?_⟩
  simpa only [callerGraphLevel, Fin.val_zero, Nat.add_zero] using he.trans hcomp.symm

/-- Both actual S10 layers, including their true rim, are read from the
next two global sublevels. The second layer is restarted at its own mean. -/
theorem stageTrace_eq_graphLevel (S : WallSystem) (root : ℕ)
    (C : UnroutedCaller) (hR : RawDirichletReads C.root)
    (hne : (points C.node.domain).Nonempty)
    (hlevel : ∀ k, callerLevel C k =
      points C.root.domain ∩ callerGraphLevel S root C k) (k : Fin 2) :
    stageTrace C k = frontier (points C.node.domain) ∪
      (points C.node.domain \ callerGraphLevel S root C ⟨k.val + 1, by omega⟩) := by
  rw [stageTrace_eq_callerLevel C hR hne k, hlevel]
  congr 1
  ext x
  have hsub := P214.sweepNode_domain_subset_root
    C.root.domain C.root.mean C.root.field C.address
  exact ⟨fun h => ⟨h.1, fun hx => h.2 ⟨hsub h.1, hx⟩⟩,
    fun h => ⟨h.1, fun hx => h.2 hx.2⟩⟩

end CriticalFK.P221
