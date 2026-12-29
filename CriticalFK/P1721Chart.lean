import CriticalFK.P650Class
import CriticalFK.P476Clause1
import CriticalFK.P462Audit
import CriticalFK.P461Driver
import CriticalFK.P461Ae
import CriticalFK.P460LoopsMain
import CriticalFK.P460Meet
import CriticalFK.P460Trunk
import CriticalFK.P201Loops

/-! P1721: the length rule for the chart of a cut of the disk, composed with an independent random automorphism. The composed map does not see the
field inside a compact part of its image, so `P155.master` applies. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P1721
open S04 S05 S06 P155 P126 P650
open S44 (levelLaw)
open S07 (freshMarked branchInField cutReadout signedSample)

/-- The branch of an input. -/
def bri (v : Inp) : S07.CriticalBranch := branchInField (freshMarked v.1 v.2.1) 0 v.2.2

/-- The sample of an input. -/
def smi (v : Inp) : P475.Cs := signedSample 0 (freshMarked v.1 v.2.1, v.2.2)

theorem meas_smi : Measurable smi := (P475.sample_meas P463.Q13_transport_of 0).comp meas_fresh

theorem smi_law : inpLaw.map smi = (P475.mkd (S05.K 2 1)).prod S44.critLaw := by
  have h1 : inpLaw.map smi = (inpLaw.map fun v : Inp => ((freshMarked v.1 v.2.1, v.2.2) : S05.MarkedD × Fld dWin)).map (signedSample 0) := by
    rw [Measure.map_map (P475.sample_meas P463.Q13_transport_of 0) meas_fresh]; rfl
  rw [h1, inp_fresh, P475.sample_law P463.Q13_transport_of 0 _ marks_ae]

/-- The critical map exists: a theorem without hypotheses. -/
theorem crit_map : S44.CritMap_exists := by
  have t := P460.Q13_trunk_of
  have l := P460.Q13_loops_of P201.U6_1a_new
  have m := P460.Q13_meet_of P201.U6_1a_new
  exact P462.CritMap_exists_of t l m (P461.Q13_slow_of t l m) (P461.Q13_driver_of t l m)

/-- Borel data of the cut number `k`. -/
def dat (k : ℕ) : P475.Data k ((P475.mkd (S05.K 2 1)).prod S44.critLaw) := (P475.exists_data crit_map marks_ae k).some

/-- The input together with an automorphism, and the composed map. -/
abbrev Ex := (ℝ × Fld dWin) × DiskAut
def FF (k : ℕ) (x : S05.D × Ex) (z : ℂ) : ℂ := chC k (bri (x.1, x.2.1)) (autMap x.2.2 z)

def exLaw : Measure Ex := (P475.un.prod (levelLaw 0)).prod automorphismLaw
instance : IsProbabilityMeasure exLaw := by unfold exLaw; infer_instance

theorem assoc_law : MeasurePreserving (fun q : Inp × DiskAut => ((q.1.1, (q.1.2, q.2)) : S05.D × Ex)) (inpLaw.prod automorphismLaw)
    ((S05.K 2 1).prod exLaw) := measurePreserving_prodAssoc (S05.K 2 1) (P475.un.prod (levelLaw 0)) automorphismLaw

theorem meas_inp : Measure.QuasiMeasurePreserving (fun x : S05.D × Ex => ((x.1, x.2.1) : Inp)) ((S05.K 2 1).prod exLaw) inpLaw :=
  ((MeasurePreserving.id (S05.K 2 1)).prod (measurePreserving_fst (μ := P475.un.prod (levelLaw 0)) (ν := automorphismLaw))).quasiMeasurePreserving

theorem chart_ae (k : ℕ) : ∀ᵐ v ∂inpLaw, (smi v ∈ (dat k).V → chC k (bri v) = (dat k).C (smi v)) ∧ (smi v ∉ (dat k).V → chC k (bri v) = fun _ => 0) := by
  filter_upwards [P475.ae_pull meas_smi smi_law (dat k).spec, P475.ae_pull meas_smi smi_law (dat k).chart] with v h1 h2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h1.1.2 h)
    exact (chC_some hx).trans (h2 x hx)
  · refine chC_none (Option.not_isSome_iff_eq_none.1 fun h' => h (h1.1.1 h'))

theorem FF_or (k : ℕ) (x : S05.D × Ex) : Conf (FF k x) dWin dWin ∨ ∃ a ∈ points dWin, EqOn (FF k x) (fun _ => a) (points dWin) := by
  rcases (chC_or : Conf (chC k (bri (x.1, x.2.1))) dWin dWin ∨ _) with h | ⟨a, ha, h⟩
  · exact Or.inl (h.comp (P88.conf_aut x.2.2))
  · exact Or.inr ⟨a, ha, fun z hz => h ((P88.conf_aut x.2.2).maps hz)⟩

theorem FF_meas (k : ℕ) {z : ℂ} (hz : z ∈ points dWin) : AEMeasurable (fun x => FF k x z) ((S05.K 2 1).prod exLaw) := by
  classical
  have m1 : Measurable fun x : S05.D × Ex => smi (x.1, x.2.1) := meas_smi.comp meas_inp.measurable
  have m2 : Measurable fun x : S05.D × Ex => autMap x.2.2 z :=
    P88.measurable_autMap2.comp (measurable_snd.snd.prodMk measurable_const)
  have m3 : Measurable fun x : S05.D × Ex => (dat k).C (smi (x.1, x.2.1)) (autMap x.2.2 z) :=
    meas_at (fun p => ((dat k).conf p).diff.continuousOn) (dat k).mch m2 (fun x => (P88.conf_aut x.2.2).maps hz) m1
  refine ⟨fun x => if smi (x.1, x.2.1) ∈ (dat k).V then (dat k).C (smi (x.1, x.2.1)) (autMap x.2.2 z) else 0,
    Measurable.ite (m1 (dat k).mV) m3 measurable_const, ?_⟩
  filter_upwards [meas_inp.ae (chart_ae k)] with x hx
  show chC k _ _ = _
  split_ifs with h
  · rw [hx.1 h]
  · rw [hx.2 h]

theorem FF_swap (k : ℕ) {K : Set ℂ} {ds ds' : DiskState} {x : ℂ} {e : Ex} (hK : IsCompact K) (S : SwapS K ds ds')
    (hc : Conf (FF k ((ds, x), e)) dWin dWin) (hKs : K ⊆ FF k ((ds, x), e) '' points dWin) : FF k ((ds', x), e) = FF k ((ds, x), e) := by
  obtain ⟨⟨u, J⟩, B⟩ := e
  have e1 : smi ((ds', x), (u, J)) = (((ds', x), (smi ((ds, x), (u, J))).1.2), (smi ((ds, x), (u, J))).2) := by
    show (((ds', x), boundaryLabel ds'.2.2 x u), (S07.signedExploration 0 x (boundaryLabel ds'.2.2 x u) J).geometry) = _
    rw [S.bdy]; rfl
  have h1 : Conf (chC k (bri ((ds, x), (u, J)))) dWin dWin := by
    rcases (chC_or : Conf (chC k (bri ((ds, x), (u, J)))) dWin dWin ∨ _) with h | ⟨a, -, h⟩
    · exact h
    · exact (not_const hc (a := a) fun z hz => h ((P88.conf_aut B).maps hz)).elim
  have h2 : K ⊆ chC k (bri ((ds, x), (u, J))) '' points dWin := by
    refine hKs.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, (P88.conf_aut B).maps hz, rfl⟩
  have h3 : chC k (bri ((ds', x), (u, J))) = chC k (bri ((ds, x), (u, J))) := by
    show chC k (cutReadout 2 (smi ((ds', x), (u, J)))) = _
    rw [e1]
    exact chC_swap (y := (smi ((ds, x), (u, J))).1.2) (g := (smi ((ds, x), (u, J))).2) hK S h1 h2
  funext z
  show chC k (bri ((ds', x), (u, J))) _ = chC k (bri ((ds, x), (u, J))) _
  rw [h3]

/-- **The rule for the chart of a cut after an independent automorphism.** -/
theorem chart_rule (k : ℕ) : ∀ᵐ w ∂law, ∀ᵐ B ∂automorphismLaw, Conf (chC k (br w) ∘ autMap B) dWin dWin →
    InteriorMetric (points dWin) (localProxy dWin (chg 2 dWin (chC k (br w) ∘ autMap B) (unitField 2 w.1.1.1))) ∧
      Goal 2 dWin dWin (chg 2 dWin (chC k (br w) ∘ autMap B) (unitField 2 w.1.1.1)) (unitField 2 w.1.1.1) (chC k (br w) ∘ autMap B) := by
  obtain ⟨hN, -, -, -, -, -, -, hV⟩ := P124.D4_6_proxy_repaired_of
  have sF : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn _
  have sA : StandardBorelSpace DiskAut := by
    unfold DiskAut
    refine MeasurableSet.standardBorel ?_
    exact (measurableSet_lt measurable_fst.norm measurable_const).inter (measurableSet_eq_fun measurable_snd.norm measurable_const)
  have eN : {x | Conf (FF k x) dWin dWin} = {x | FF k x 0 = FF k x (1 / 2)}ᶜ := by
    ext x
    constructor
    · intro h h'
      have := h.inj P155.zero_mem half_mem h'
      norm_num at this
    · intro h
      rcases FF_or k x with h1 | ⟨a, -, h1⟩
      · exact h1
      · exact absurd ((h1 P155.zero_mem).trans (h1 half_mem).symm) h
  have mN : NullMeasurableSet {x | Conf (FF k x) dWin dWin} ((S05.K 2 1).prod exLaw) := by
    rw [eN]; exact (nullMeasurableSet_eq_fun (FF_meas k P155.zero_mem) (FF_meas k half_mem)).compl
  have a := master hN hV one_pos (η := exLaw) (F := FF k) (A := univ) mN (fun z hz => (FF_meas k hz).restrict) (fun _ h => h)
    (ae_of_all _ fun _ => mem_univ _) fun K ds ds' x e hK S _ hw hKs => by
      have h := FF_swap k hK S hw hKs
      refine ⟨?_, fun z _ => by rw [h]⟩
      show Conf (FF k ((ds', x), e)) dWin dWin
      rw [h]; exact hw
  exact pres_inp.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod (assoc_law.quasiMeasurePreserving.ae a))

end CriticalFK.P1721
