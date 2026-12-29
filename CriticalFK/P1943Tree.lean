import CriticalFK.P1943Fork
import CriticalFK.P231Future

/-! P1943: **the disk, its target and one child with its target**: almost surely both explorations are good, and their loops have regular ends. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1943
open P1854 S07 S05
open S44 (levelLaw GoodMarks chordField)
open P231 (GoodNode)
open P231

theorem ends_quad (he : S44.CritMap_exists) (hq : S44.Q13_transport) :
    ∃ R : Set Quad, MeasurableSet R ∧ (∀ b x y, GoodMarks x y → ∀ᵐ J ∂gffLaw dWin (fun _ => b), (b, x, y, J) ∈ R) ∧
      ∀ b x y J, GoodMarks x y → (b, x, y, J) ∈ R → P470.Ends (S44.crit (chordField b x y J)) := by
  have h0 : ∀ᵐ h ∂S44.zeroLaw, P470.Ends (S44.crit h) := (S44.crit_spec he).2.2.mono fun h hh => P470.ends_tour hh
  let N := toMeasurable S44.zeroLaw {h | ¬ P470.Ends (S44.crit h)}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : S44.zeroLaw N = 0 := by rw [measure_toMeasurable]; exact h0
  let S : Set Quad := {p | GoodMarks p.2.1 p.2.2.1}
  have hS : MeasurableSet S :=
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst) : Measurable fun p : Quad => (p.1, p.2.1, p.2.2.1))
      P231.measurableSet_marks
  let r : S → Fld dWin × MarkSp := fun p => (p.1.2.2.2, ⟨(p.1.1, p.1.2.1, p.1.2.2.1), p.2⟩)
  have hr : Measurable r := measurable_subtype_coe.snd.snd.snd.prodMk (Measurable.subtype_mk
    (measurable_subtype_coe.fst.prodMk (measurable_subtype_coe.snd.fst.prodMk measurable_subtype_coe.snd.snd.fst)))
  let B : Set S := (fun p : S => chordField p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) ⁻¹' N
  have hB : MeasurableSet B := (P231.measurable_chordFam.comp hr) hN
  refine ⟨(Subtype.val '' B)ᶜ, (hS.subtype_image hB).compl, fun b x y hg => ?_, fun b x y J hg hR => ?_⟩
  · have h3 : ∀ᵐ h ∂S44.zeroLaw, h ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    obtain ⟨m, e⟩ := hq.2.1 b x y hg
    have e' : Measure.map (chordField b x y) (S44.levelLaw b) = S44.zeroLaw := e
    rw [← e'] at h3
    refine (ae_of_ae_map m.aemeasurable h3).mono fun J hJ => ?_
    rintro ⟨p, hp, e2⟩
    refine hJ ?_
    have h4 : chordField p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ∈ N := hp
    rw [e2] at h4; exact h4
  · by_contra hn
    exact hR ⟨⟨(b, x, y, J), hg⟩, subset_toMeasurable _ _ hn, rfl⟩

theorem one_len : P231.LengthLaw (Measure.dirac (1 : ℝ)) := ⟨inferInstance, P650.one_ae⟩

/-- All nodes, with the ends of the loops. -/
theorem tree_ends (hJ : S44.R_jumpNodes) : ∀ᵐ w ∂P231.treeMix (Measure.dirac 1) 0, ∀ a st, nodeAt 0 a w = some st →
    GoodState st ∧ P470.Ends (S44.geo st.constant st.branch.parent.disk.2 st.branch.parent.target st.auxiliary) := by
  obtain ⟨R, hR, hR1, hR2⟩ := ends_quad P1721.crit_map P463.Q13_transport_of
  filter_upwards [tree_fine hJ one_len 0, (hJ _ one_len 0).2.1 R hR hR1] with w h1 h2 a st hst
  have hg : GoodState st := h1.2 a st hst
  have hm : GoodMarks st.branch.parent.disk.2 st.branch.parent.target := hg.marks
  refine ⟨hg, ?_⟩
  show P470.Ends (S44.signedExploration _ _ _ _).geometry
  rw [S44.geometry_eq _ _ _ _ hm]
  exact hR2 _ _ _ _ hm (h2 a st hst)

/-- One disk, its target, and one child with its target. -/
def Pair (k : ℕ) (x : (S05.D × Fld dWin) × (ℝ × ℝ)) : Prop :=
  Node (freshMarked x.1.1 x.2.1) x.1.2 ∧ ∀ ch, S11.jumpChild (S44.branchInField (freshMarked x.1.1 x.2.1) 0 x.1.2) k = some ch → S44.cutConst 0 ch = 0 →
    Node (freshMarked ch.disk x.2.2) (pullAdd dWin ch.chart (fun _ => 0) x.1.2)

/-- Two labels of the tree can be drawn separately. -/
theorem two_pres (k : ℕ) : MeasurePreserving (fun q : (ℝ × ℝ) × (S07.Node → ℝ) => Function.update (Function.update q.2 [k] q.1.2) ([] : S07.Node) q.1.1)
    ((P475.un.prod P475.un).prod freshTreeUniforms) freshTreeUniforms := by
  have i1 : IsProbabilityMeasure S07.freshTreeUniforms := P157.tree_prob
  have m (a : S07.Node) : Measurable fun q : ℝ × (S07.Node → ℝ) => Function.update q.2 a q.1 := by
    refine Measurable.of_eval fun b => ?_
    by_cases ha : b = a
    · subst ha; simpa using measurable_fst
    · simp only [Function.update_of_ne ha]; exact (measurable_pi_apply b).comp measurable_snd
  have e (a : S07.Node) : MeasurePreserving (fun q : ℝ × (S07.Node → ℝ) => Function.update q.2 a q.1) (P475.un.prod S07.freshTreeUniforms)
      S07.freshTreeUniforms := by
    refine ⟨m a, ?_⟩
    have hu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    have h := IGBlueprint.Lib.N6_4.infinitePi_eq_map_update (fun _ : S07.Node => volume.restrict (Ioo (0 : ℝ) 1))
      (fun _ : S07.Node => volume.restrict (Ioo (0 : ℝ) 1)) a fun _ _ => rfl
    unfold freshTreeUniforms
    symm
    convert h using 3
    congr!
  have a1 := measurePreserving_prodAssoc P475.un P475.un S07.freshTreeUniforms
  exact (e []).comp (((MeasurePreserving.id P475.un).prod (e [k])).comp a1)

theorem pair_ae (hJ : S44.R_jumpNodes) (k : ℕ) : ∀ᵐ x ∂((S05.K 2 1).prod (levelLaw 0)).prod (P475.un.prod P475.un), Pair k x := by
  have i1 : IsProbabilityMeasure S07.freshTreeUniforms := P157.tree_prob
  have h := tree_ends hJ
  unfold P231.treeMix P231.rootMix at h
  rw [Measure.dirac_bind P475.meas_K] at h
  set μ := (S05.K 2 1).prod (levelLaw 0) with hμ
  have h1 := ((MeasurePreserving.id μ).prod (two_pres k)).quasiMeasurePreserving.ae h
  have h2 := (measurePreserving_prodAssoc μ (P475.un.prod P475.un) S07.freshTreeUniforms).quasiMeasurePreserving.ae h1
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with x hx
  obtain ⟨u, hu⟩ := hx.exists
  set U := Function.update (Function.update u [k] x.2.2) ([] : S07.Node) x.2.1 with hU
  have u0 : U [] = x.2.1 := Function.update_self _ _ _
  have u1 : U [k] = x.2.2 := by rw [hU, Function.update_of_ne (by simp), Function.update_self]
  have hu' : ∀ a st, nodeAt 0 a (x.1,U) = some st →
    GoodState st ∧ P470.Ends (S44.geo st.constant st.branch.parent.disk.2 st.branch.parent.target st.auxiliary) := hu
  refine ⟨?_, fun ch hch hs => ?_⟩
  · have g := hu' [] (S44.initialLaunch (freshMarked x.1.1 (U [])) 0 x.1.2) rfl
    rw [u0] at g
    exact ⟨g.1, g.2⟩
  · have g := hu' [k] (S44.childLaunch (S44.initialLaunch (freshMarked x.1.1 (U [])) 0 x.1.2) ch (U [k])) (by
      show S44.launchDescend U [] (some (S44.initialLaunch (freshMarked x.1.1 (U [])) 0 x.1.2)) [k] = _
      have hch' : S11.jumpChild (S44.initialLaunch (freshMarked x.1.1 (U [])) 0 x.1.2).branch k = some ch := by rw [u0]; exact hch
      simp only [S44.launchDescend, hch', List.nil_append])
    have hroot := (hu' [] (S44.initialLaunch (freshMarked x.1.1 (U [])) 0 x.1.2) rfl).1
    obtain ⟨n, hn⟩ := P231.jumpChild_offspring hch
    have hc : S44.inheritedConstant (S44.initialLaunch (freshMarked x.1.1 (U [])) 0 x.1.2) ch = 0 := by
      rw [u0] at hroot ⊢
      exact (hroot.const n ch hn).trans hs
    rw [u1] at g
    have g1 := g.1
    have g2 := g.2
    unfold GoodState at g1
    have hc' : (S44.childLaunch (S44.initialLaunch (freshMarked x.1.1 (U [])) 0 x.1.2) ch x.2.2).constant = 0 := hc
    rw [hc'] at g1 g2
    exact ⟨g1, g2⟩

end CriticalFK.P1943
