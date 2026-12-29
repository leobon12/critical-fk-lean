import CriticalFK.P1853Node
import CriticalFK.P1864
import CriticalFK.P1853Disk
import CriticalFK.P1950Field

/-! P1950: **the means of the children, almost surely** (`kids_ae`). For almost every exploration: targets lie on the circle, branches are good nodes, the field
of every caller has the recorded mean, and the field in every disk which a branch cuts off has the mean `S44.cutConst`. The last clause is the second clause of
`S44.R_jumpNodes` for the measurable property `P231.Tr`, carried to the callers by `P1853.slot_good`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1950
open S10 S11 K13 P1832 P1853 P231
open S04 (boundaryCircle)
open S07 (Node freshTreeUniforms freshMarked)

/-- The scalar field of a caller. -/
def scal (r : Tour) (n : ℕ) : Fld dWin := S11.unitScalar K13.depth (baseOf r.2) 0 n

/-- The mean of a caller, as height. -/
def mean (r : Tour) (n : ℕ) : ℝ := (caller r.2.1 n).node.mean * heightGap

structure Kids (r : Tour) : Prop where
  node : ∀ n k, Met r.2.1 n → GoodNode (mean r n) (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k) (scal r n)
  read : ∀ n, Met r.2.1 n → (quantum r.2.1 n).Pulls 0 (caller r.2.1 n).node.field (scal r n)
  own : ∀ n, Met r.2.1 n → Tr (shift (scal r n) (-(mean r n)))
  kid : ∀ n k, Met r.2.1 n → ∀ j ch, (branchOf r.2.1 n k).exploration.offspring j = some ch →
    Tr (shift (pullAdd dWin ch.chart (fun _ => 0) (scal r n)) (-(S44.cutConst (mean r n) ch)))

/-- Every node of the tree has the mean of its constant. -/
def TreeMean (c : ℝ) (w : TreeSp) : Prop := ∀ a st, P231.nodeAt c a w = some st → Tr (shift st.auxiliary (-st.constant))

theorem tree_mean (hJ : S44.R_jumpNodes) (c : ℝ) (ρ : Measure ℝ) (hρ : LengthLaw ρ) : ∀ᵐ w ∂treeMix ρ c, TreeMean c w := by
  have hm : Measurable fun x : ℝ × ℂ × ℂ × Fld dWin => shift x.2.2.2 (-x.1) :=
    IGBlueprint.Lib.N25_2.measurable_shiftMap.comp (measurable_snd.snd.snd.prodMk measurable_fst.neg)
  exact (hJ ρ hρ c).2.1 {x | Tr (shift x.2.2.2 (-x.1))} (hm measurableSet_tr) fun b x y _ => ae_tr_const b

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

theorem targets_ae (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n k, Met r.2.1 n → target r.2.1 n k ∈ boundaryCircle := by
  have mc : MeasurableSet boundaryCircle := by
    have : boundaryCircle = Metric.sphere (0 : ℂ) 1 := by ext z; simp [boundaryCircle]
    rw [this]; exact Metric.isClosed_sphere.measurableSet
  have mr (n : ℕ) : Measurable fun D : Data => rim D.1 n := by
    have h1 : Measurable fun D : Data => (quantum D.1 n).disk :=
      P231.measurable_disk.comp ((P227.measurable_quantum 0 n).comp alone_measurable)
    exact measurable_subtype_coe.comp h1.snd.snd
  have key : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n k, ¬((0 < rim r.2.1 n univ ∧ rim r.2.1 n univ < ⊤ ∧ rim r.2.1 n boundaryCircleᶜ = 0) ∧ target r.2.1 n k ∈ boundaryCircleᶜ) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
    have mt : Measurable fun D : Data => target D.1 n k := (measurable_pi_apply k).comp ((measurable_pi_apply n).comp measurable_fst.snd).snd
    have m1 := (Measure.measurable_coe MeasurableSet.univ).comp (mr n)
    have m2 := (Measure.measurable_coe mc.compl).comp (mr n)
    refine P1863.ae_avoid hq n (N := {D : Data | (0 < rim D.1 n univ ∧ rim D.1 n univ < ⊤ ∧ rim D.1 n boundaryCircleᶜ = 0) ∧ target D.1 n k ∈ boundaryCircleᶜ})
      (((measurableSet_lt measurable_const m1).inter ((measurableSet_lt m1 measurable_const).inter (measurableSet_eq_fun m2 measurable_const))).inter (mt mc.compl))
      fun d e ρ => ?_
    by_cases h : 0 < rim (withBase d) n univ ∧ rim (withBase d) n univ < ⊤ ∧ rim (withBase d) n boundaryCircleᶜ = 0
    · have hs : S11.seedLaw (0 : ℂ) (rim (withBase d) n) boundaryCircleᶜ = 0 := by
        unfold S11.seedLaw
        rw [ite_eq_left ⟨h.1, h.2.1⟩, S11.lengthSampling, Measure.smul_apply, h.2.2, smul_zero]
      have h2 : S11.densePoolLaw (0 : ℂ) (rim (withBase d) n) ((fun x : ℕ → ℂ => x k) ⁻¹' boundaryCircleᶜ) = 0 := by
        unfold S11.densePoolLaw
        exact (measurePreserving_eval_infinitePi (fun _ : ℕ => S11.seedLaw (0 : ℂ) (rim (withBase d) n)) k).quasiMeasurePreserving.preimage_null hs
      have hp : IsProbabilityMeasure (S11.densePoolLaw (0 : ℂ) (rim (withBase d) n)) := by unfold S11.densePoolLaw; infer_instance
      have h3 := (Measure.quasiMeasurePreserving_snd (μ := S11.seedLaw (0 : ℂ) (rim (withBase d) n))
        (ν := S11.densePoolLaw (0 : ℂ) (rim (withBase d) n))).preimage_null h2
      refine measure_mono_null (fun x hx => ?_) h3
      have : (Function.update e n x n).2 k ∈ boundaryCircleᶜ := hx.2
      rwa [Function.update_self] at this
    · exact measure_mono_null (fun x hx => absurd hx.1 h) measure_empty
  filter_upwards [key, charts_good hq] with r a g n k hn
  by_contra h
  have d := g.disks n hn
  exact a n k ⟨⟨d.pos, measure_lt_top ((quantum r.2.1 n).disk.2.2 : Measure ℂ) _, d.rim.1⟩, h⟩

theorem own_ae (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → Tr (shift (scal r n) (-(mean r n))) := by
  have mb : Measurable fun r : Input × Data => baseOf r.2 := alone_measurable.comp measurable_snd
  refine ae_all_iff.2 fun n => ?_
  by_cases hk : ∀ b, (S11.slotCaller depth b 0 n).kind ≠ 1
  · have h := ae_imp_of_ae_restrict (P231.ae_reading (birth_of (birth_tour hq n) hk))
    exact (ae_of_ae_map mb.aemeasurable h).mono fun r hr hn => (hr hn.1).2
  · push Not at hk
    obtain ⟨b,hb⟩ := hk
    exact ae_of_all _ fun r hn => absurd ((kind_const n _ b).trans hb) hn.2

theorem kids_ae (hJ : S44.R_jumpNodes) (hq : IsExploration q Λ) (hF : ∀ᵐ r ∂(Λ ⊗ₘ q), P231.Fair r.2.1.1.1) : ∀ᵐ r ∂(Λ ⊗ₘ q), Kids r := by
  have h1 : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n k, ∀ z : ℤ, Met r.2.1 n → (caller r.2.1 n).node.mean * S10.heightGap = z * S10.heightGap →
      ∀ᵐ u ∂freshTreeUniforms, TreeMean (z * S10.heightGap) ((((quantum r.2.1 n).disk, source r.2.1 n), S11.unitScalar depth (baseOf r.2) 0 n),
        Function.update u ([] : Node) (frac (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k))) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun z => ?_
    by_cases hk : ∀ b, (S11.slotCaller depth b 0 n).kind ≠ 1
    · exact (slot_good P158.l44 _ (tree_mean hJ _) hq n (birth_of (birth_tour hq n) hk) k).mono fun r hr hn => hr hn.1
    · push Not at hk
      obtain ⟨b,hb⟩ := hk
      exact ae_of_all _ fun r hn => absurd ((kind_const n _ b).trans hb) hn.2
  filter_upwards [h1, hF, nodes_good hJ hq hF, reads_good hq, own_ae hq, targets_ae hq] with r a f g1 g2 g3 g4
  refine ⟨fun n k hn => g1 n k hn (g4 n k hn), g2, g3, fun n k hn j ch hj => ?_⟩
  have g := g1 n k hn (g4 n k hn)
  obtain ⟨m, t, a', V, hC, e⟩ := P231.slot_at hn.1
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (caller r.2.1 n).node.mean = z := by
    have hp := hC.present
    unfold caller
    rw [e]
    rw [P231.caller_node hC.wall] at hp ⊢
    exact P231.present_int f (P231.occurs_of f hC.wall hC.parity) t a' hp
  have hc : (caller r.2.1 n).node.mean * S10.heightGap = z * S10.heightGap := by rw [hz]
  have := P157.tree_prob
  obtain ⟨u, hu⟩ := (a n k z hn hc).exists
  rw [← hc] at hu
  set c := (caller r.2.1 n).node.mean * S10.heightGap with hcd
  set d : S05.D := ((quantum r.2.1 n).disk, source r.2.1 n) with hd
  set y := target r.2.1 n k
  set J := S11.unitScalar depth (baseOf r.2) 0 n with hJd
  have hj : (S44.branchInField (d, y) c J).exploration.offspring j = some ch := hj
  obtain ⟨s, hs, H⟩ := g.len
  have e1 : freshMarked d (frac (d, y)) = (d, y) := fresh_frac (d := d) hs H g.marks.1 (g4 n k hn)
  -- the label of the jump
  obtain ⟨b, b1, b2, -, -⟩ := g.matched.1 j ch hj
  obtain ⟨l, hl⟩ := ((P142.isJumpEnumeration.2 _).1 _).1 b2
  have hl : S11.jumpChild (S44.branchInField (d, y) c J) l = some ch := (jumpChild_iff g.matched).2 ⟨_, j, hl, hj, rfl, b1.symm⟩
  set u' := Function.update u ([] : Node) (frac (d, y)) with hu'
  have h2 : P231.nodeAt c [l] ((d, J), u') = some (S07.childLaunch (S07.initialLaunch (d, y) c J) ch (u' [l])) := by
    show S44.launchDescend u' [] (some (S07.initialLaunch (freshMarked d (u' [])) c J)) [l] = _
    have e2 : u' [] = frac (d, y) := Function.update_self _ _ _
    rw [e2, e1]
    simp only [S44.launchDescend]
    rw [show S11.jumpChild (S07.initialLaunch (d, y) c J).branch l = some ch from hl]
    rfl
  have h3 := hu _ _ h2
  have h4 := g.const j ch hj
  change Tr (shift (pullAdd dWin ch.chart (fun _ => 0) J) (-(S07.inheritedConstant (S07.initialLaunch (d, y) c J) ch))) at h3
  rw [show S07.inheritedConstant (S07.initialLaunch (d, y) c J) ch = S44.cutConst c ch from h4] at h3
  exact h3

end CriticalFK.P1950
#print axioms CriticalFK.P1950.kids_ae
