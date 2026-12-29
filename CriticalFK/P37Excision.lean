import CriticalFK.P37BoundaryLog
import CriticalFK.P37LocalSections
import CriticalFK.P37Separation
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section
open Set Topology
namespace CriticalFK.P37.Regular
open IGBlueprint IGBlueprint.Lib.N11_4Tgk

/-- Two singleton regular values on opposite sides of a frontier cannot
belong to a connected open set avoiding its image. -/
theorem no_split (f : Sphere → Sphere) (hf : Continuous f)
    (U : Set Sphere) (hU : IsOpen U) (x x' : Sphere)
    (hx : SingletonRegularAt f x) (hx' : f ⁻¹' {f x'} = {x'})
    (hxU : x ∈ U) (hx'U : x' ∉ closure U)
    (O : Set Sphere) (hO : IsOpen O) (hOc : IsConnected O)
    (hxO : f x ∈ O) (hx'O : f x' ∈ O)
    (hdisj : Disjoint O (f '' frontier U)) : False := by
  classical
  have hxx' : x ≠ x' := fun h => hx'U (h ▸ subset_closure hxU)
  have hab : f x ≠ f x' := by
    intro h
    have hxmem : x ∈ f ⁻¹' {f x'} := h
    rw [hx'] at hxmem
    exact hxx' hxmem
  obtain ⟨p, hpa, hpb⟩ := Separation.third_point (f x) (f x')
  obtain ⟨ψ, hψ, hr⟩ := MoT.Pf.S01_M2.exists_chart p
  obtain ⟨P, hP⟩ : f x ∈ range ψ := by rw [hr]; exact hpa.symm
  obtain ⟨Q, hQ⟩ : f x' ∈ range ψ := by rw [hr]; exact hpb.symm
  have hPQ : P ≠ Q := fun h => hab (hP.symm.trans ((congrArg ψ h).trans hQ))
  let k : Sph ≃ₜ Sphere := OnePoint.equivOfIsEmbeddingOfRangeEq p ψ hψ.isEmbedding hr
  have hk (z : ℂ) : k (pt z) = ψ z := rfl
  let F : Sphere → Sph := k.symm ∘ f
  have hF : Continuous F := k.symm.continuous.comp hf
  have hFx : F x = pt P := by apply k.injective; simpa [F, hk] using hP.symm
  have hFx' : F x' = pt Q := by apply k.injective; simpa [F, hk] using hQ.symm
  have havoid (z : Sphere) (hz : z ∈ closure U) : F z ≠ pt Q := by
    intro h
    have hfx' : f z = f x' := by
      have := congrArg k (h.trans hFx'.symm)
      simpa [F] using this
    have hmem : z ∈ f ⁻¹' {f x'} := hfx'
    rw [hx'] at hmem
    exact hx'U (hmem ▸ hz)
  let X := F '' frontier U
  have hX : IsClosed X := (isClosed_frontier.isCompact.image hF).isClosed
  let O' := k.symm '' O
  have hO' : IsOpen O' := k.symm.isOpenMap _ hO
  have hOc' : IsConnected O' := hOc.image _ k.symm.continuous.continuousOn
  have hd : Disjoint O' X := by
    rw [disjoint_left]
    rintro z ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
    have hfw : f v = w := k.symm.injective heq
    exact Set.disjoint_left.mp hdisj hw ⟨v, hv, hfw⟩
  have hPO : pt P ∈ O' := ⟨f x, hxO, hFx⟩
  have hQO : pt Q ∈ O' := ⟨f x', hx'O, hFx'⟩
  obtain ⟨l, hl, hexp⟩ := sep_log hX hO' hOc'.isPreconnected hd hPO hQO
  let g : Sphere → ℂ := rat P Q ∘ F
  have hg : ContinuousOn g (closure U) := fun z hz =>
    ((rat_cont P (havoid z hz)).comp (hF.continuousAt)).continuousWithinAt
  have hzero (z : Sphere) (hz : z ∈ U) (hgz : g z = 0) : z = x := by
    have hFz : F z = pt P := by
      by_contra hne
      exact rat_ne hne (havoid z (subset_closure hz)) hgz
    have hfx : f z = f x := by
      have := congrArg k (hFz.trans hFx.symm)
      simpa [F] using this
    have hmem : z ∈ f ⁻¹' {f x} := hfx
    rw [hx.1] at hmem
    exact hmem
  have hgx : g x = 0 := by simp [g, hFx, rat_pt P hPQ]
  let L : frontier U → ℂ := fun z => l (F z.val)
  have hL : Continuous L := hl.comp_continuous
    (hF.comp continuous_subtype_val) (fun z => ⟨z.val, z.property, rfl⟩)
  have hLe (z : frontier U) : Complex.exp (L z) = g z.val :=
    hexp _ ⟨z.val, z.property, rfl⟩
  obtain ⟨V, hV, hxV, s, hs, hsU, hsec⟩ := local_section_in f x hx U hU hxU
  obtain ⟨W, hW, hW0, t, ht, ht0, hrat⟩ := ratio_section P Q hPQ
  have hkt0 : k (t ⟨0, hW0⟩) ∈ V := by rw [ht0, hk, hP]; exact hxV
  obtain ⟨W', hW', hW'0, hWW, htV⟩ := restrict_open_section W hW
    (k ∘ t) (k.continuous.comp ht) V hV ⟨0, hW0⟩ hkt0
  let v : W' → V := fun z => ⟨k (t (Set.inclusion hWW z)), htV z⟩
  have hv : Continuous v :=
    (k.continuous.comp (ht.comp (continuous_inclusion hWW))).subtype_mk _
  apply LogObstruction.no_zero_section_with_boundary_log U hU g hg x hxU hzero hgx
    L hL hLe W' hW' hW'0 (s ∘ v) (hs.comp hv) (fun z => hsU (v z))
  intro z
  change rat P Q (k.symm (f (s (v z)))) = z.val
  rw [hsec]
  change rat P Q (k.symm (k (t (Set.inclusion hWW z)))) = z.val
  rw [k.symm_apply_apply]
  exact hrat (Set.inclusion hWW z)

end CriticalFK.P37.Regular
