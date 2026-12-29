import CriticalFK.P203SignedGenerations
import CriticalFK.P203GenerationPairings
import CriticalFK.P206Coding

/-! Reconstruction of the original disk field from its canonical signed
wall system. The reconstruction map is Borel on all wall systems, including
invalid ones; its specification is on the original GFF sample space. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38 P201

theorem generationPairings_eq_of_signed_eq {U : Window}
    (hU : Bornology.IsBounded (points U)) {c : ℝ} {h k : Fld U}
    (he : signedDiskSystem U c h = signedDiskSystem U c k)
    (hh : ∀ s, ActiveNode U c h s → RootLabelSteps (nodeState U c h s).1
      (nodeState U c h s).2 (restrictField (nodeState U c h s).1 h))
    (hk : ∀ s, ActiveNode U c k s → RootLabelSteps (nodeState U c k s).1
      (nodeState U c k s).2 (restrictField (nodeState U c k s).1 k))
    (ht : ∀ s : ActiveIndex U c h, (nestingLoopReader U c h s).trace =
      frontier (onSphere (nodeState U c h s).1))
    (kt : ∀ s : ActiveIndex U c k, (nestingLoopReader U c k s).trace =
      frontier (onSphere (nodeState U c k s).1))
    (hg : ∀ n, GenerationCells U c h n (generationLayer U c n h))
    (kg : ∀ n, GenerationCells U c k n (generationLayer U c n k)) :
    generationPairings U c h = generationPairings U c k := by
  have ha : ∀ s, ActiveNode U c h s ↔ ActiveNode U c k s := by
    intro s
    by_cases hn : s = []
    · subst s; rfl
    · exact ⟨fun hs => (signed_eq_node he hn hs).1,
        fun hs => (signed_eq_node he.symm hn hs).1⟩
  have hs : ∀ s, ActiveNode U c h s → nodeState U c h s = nodeState U c k s := by
    intro s has
    exact Prod.ext (node_domain_eq_of_signed_eq hU he ht kt has)
      (node_height_eq_of_signed_eq he hh hk has)
  funext n j
  have hm := generation_mean_eq_of_nodes (hg n) (kg n) ha hs
  simp only [generationPairings, generationScalar, hm]

theorem disk_field_from_signed_walls (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∃ R : WallSystem → Fld U, Measurable R ∧
      ∀ᵐ h ∂gffLaw U (fun _ => c), R (signedDiskSystem U c h) = h := by
  let : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  let : StandardBorelSpace S10.Wall := P206.wall_standardBorel
  let : IsProbabilityMeasure (gffLaw U (fun _ => c)) := P201.gff_prob hU.2 c
  obtain ⟨F, hFm, hFe⟩ := field_from_generationPairings hF hU c
  let Good : Set (Fld U) := {h |
    (∀ s, ActiveNode U c h s → RootLabelSteps (nodeState U c h s).1
      (nodeState U c h s).2 (restrictField (nodeState U c h s).1 h)) ∧
    (∀ s : ActiveIndex U c h, (nestingLoopReader U c h s).trace =
      frontier (onSphere (nodeState U c h s).1)) ∧
    (∀ n, GenerationCells U c h n (generationLayer U c n h)) ∧
    F (generationPairings U c h) = h}
  have hGood : ∀ᵐ h ∂gffLaw U (fun _ => c), h ∈ Good := by
    filter_upwards [ae_node_labelSteps hF.1 hU c,
      s43_ae_node_jordanTrace hF hU c, ae_generationCells hF hU c, hFe]
      with h hh ht hg hf
    exact ⟨hh, fun s => (ht s).reader_spec.2, hg, hf⟩
  let G := (toMeasurable (gffLaw U (fun _ => c)) Goodᶜ)ᶜ
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hG : G ⊆ Good := by
    intro h hh
    by_contra hn
    exact hh (subset_toMeasurable _ _ hn)
  have hGa : ∀ᵐ h ∂gffLaw U (fun _ => c), h ∈ G := by
    rw [ae_iff]
    change gffLaw U (fun _ => c) Gᶜ = 0
    rw [show Gᶜ = toMeasurable (gffLaw U (fun _ => c)) Goodᶜ by exact compl_compl _,
      measure_toMeasurable]
    exact ae_iff.1 hGood
  obtain ⟨h₀, hh₀⟩ := hGa.exists
  let : Nonempty G := ⟨⟨h₀, hh₀⟩⟩
  let : StandardBorelSpace G := hGm.standardBorel
  let X : G → WallSystem := fun h => signedDiskSystem U c h.val
  have hXm : Measurable X :=
    (measurable_signedDiskSystem hF.1 hU.2).comp
      (measurable_const.prodMk measurable_subtype_coe)
  have hXi : Function.Injective X := by
    intro h k he
    obtain ⟨hh, ht, hg, hf⟩ := hG h.property
    obtain ⟨kh, kt, kg, kf⟩ := hG k.property
    apply Subtype.ext
    exact hf.symm.trans ((congrArg F
      (generationPairings_eq_of_signed_eq hU.2 he hh kh ht kt hg kg)).trans kf)
  let e := hXm.measurableEmbedding hXi
  refine ⟨Subtype.val ∘ e.invFun, measurable_subtype_coe.comp e.measurable_invFun, ?_⟩
  filter_upwards [hGa] with h hh
  exact congrArg Subtype.val (e.leftInverse_invFun ⟨h, hh⟩)

end CriticalFK.P203
