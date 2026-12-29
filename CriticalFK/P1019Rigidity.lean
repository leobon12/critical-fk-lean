import CriticalFK.P1019Defs
import CriticalFK.P223Standard
import CriticalFK.P38NodeDomains

/-! Full-law transfer and equal-domain rigidity, independent of STAR. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1019
open S10 P801

theorem fullGibbs_field_law (hF : S43.U6_1a)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {c : ℝ} {h : Ω → Fld U} {T : Ω → Hierarchy}
    (hp : HasFullGibbsLaw P U c h T) :
    P.map h = gffLaw U (fun _ => c) := by
  have he : P.map (fun ω => (h ω, T ω)) = fullGibbsLaw U c := hp.2.2
  have hh := congrArg (fun μ : Measure (Fld U × Hierarchy) => μ.map Prod.fst) he
  rw [Measure.map_map measurable_fst (hp.1.prodMk hp.2.1),
    fullGibbsLaw_field hF] at hh
  exact hh

/-- Standard Borel codes make the entire graph event measurable. This
avoids transferring uncountable path predicates through a product law. -/
theorem ae_fullGibbs_sample (hF : S43.U6_1a)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {c : ℝ} {h : Ω → Fld U} {T : Ω → Hierarchy}
    (hp : HasFullGibbsLaw P U c h T) :
    ∀ᵐ ω ∂P, T ω = diskHierarchy U c (h ω) := by
  let := P223.window_standardBorel
  let := P223.layer_standardBorel
  have hm := measurable_diskHierarchy hF U c
  have hE : MeasurableSet {x : Fld U × Hierarchy | x.2 = diskHierarchy U c x.1} :=
    measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)
  have ha : ∀ᵐ x ∂fullGibbsLaw U c, x.2 = diskHierarchy U c x.1 := by
    exact (ae_map_iff (measurable_id.prodMk hm).aemeasurable hE).2
      (ae_of_all _ fun _ => rfl)
  have he : P.map (fun ω => (h ω, T ω)) = fullGibbsLaw U c := hp.2.2
  rw [← he] at ha
  exact ae_of_ae_map (hp.1.prodMk hp.2.1).aemeasurable ha

theorem aligned_restrict {U V O W : Window} {h : Fld U} {k : Fld V}
    (a : AlignedRealLift U V O h k) (hW : W ≤ O) :
    restrictField W k = P38.fieldHeightEquiv W ((a.shift : ℝ) * commonPeriod)
      (restrictField W h) := by
  have he := congrArg (restrictField W) a.eq
  rw [P202.restrict_restrict a.right_le hW, P38.restrict_fieldHeightEquiv hW,
    P202.restrict_restrict a.left_le hW] at he
  exact he

theorem equalDomainRigidity_of (hF : S43.U6_1a) : EqualDomainRigidity := by
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp
  have hleft := P38.s43_ae_node_boundaryHeight hF hU c
  have hright := P38.s43_ae_node_boundaryHeight hF hV d
  have hdomains := P38.s43_ae_node_boundedDisk hF hU c
  rw [← fullGibbs_field_law hF hp.left] at hleft hdomains
  rw [← fullGibbs_field_law hF hp.right] at hright
  filter_upwards [ae_fullGibbs_sample hF hp.left, ae_fullGibbs_sample hF hp.right,
    ae_of_ae_map hp.left.1.aemeasurable hleft,
    ae_of_ae_map hp.right.1.aemeasurable hright,
    ae_of_ae_map hp.left.1.aemeasurable hdomains] with ω ht hr hl hk hd
  intro _ a s t hs ht' hso _ he
  simp only [ht, hr] at hs ht' hso he ⊢
  have hs' : P38.ActiveNode U c (h ω) s := by
    simpa only [diskHierarchy, Hierarchy.active, decide_eq_true_eq,
      P38.s43_activeNode] using hs
  have ht'' : P38.ActiveNode V d (k ω) t := by
    simpa only [diskHierarchy, Hierarchy.active, decide_eq_true_eq,
      P38.s43_activeNode] using ht'
  change (S43.nodeState U c (h ω) s).1 = (S43.nodeState V d (k ω) t).1 at he
  change (S43.nodeState U c (h ω) s).1 ≤ O at hso
  simp only [P38.s43_nodeState] at he hso
  have hb := hk t ht''
  rw [← he] at hb
  have hh := P38.boundaryHeight_eq_of_field_shift (hd s hs') (hl s hs') hb
    (aligned_restrict a hso)
  change (S43.nodeState U c (h ω) s).2 =
    (S43.nodeState V d (k ω) t).2 - (a.shift : ℝ) * commonPeriod
  simp only [P38.s43_nodeState]
  linarith

end CriticalFK.P1019
