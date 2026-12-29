import CriticalFK.P475Nmap
import CriticalFK.P475Locm

/-! P475: **the fields at the nodes** (`S44.NodeField`): on every event on which the node with the jump address `a` exists its field is locally a
free field. The number of the node is taken as an independent random datum with full support, so that ONE cover by balls serves all nodes. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P475
open CriticalFK.S04 S05 S44 CriticalFK.P155
open S07 (CriticalBranch LaunchState RecursiveInput freshTreeUniforms recursiveInputLaw)

theorem z0_mem : (0 : ℂ) ∈ points dWin := by rw [P104.ptsD]; exact Metric.mem_ball_self one_pos
theorem zh_mem : (1 / 2 : ℂ) ∈ points dWin := by rw [P104.ptsD, mem_ball_zero_iff]; norm_num

/-- A law on the numbers with full support. -/
theorem exists_full : ∃ π : Measure ℕ, IsProbabilityMeasure π ∧ ∀ n, π {n} ≠ 0 := by
  let w : ℕ → ℝ≥0∞ := fun k => 2⁻¹ ^ (k + 1)
  have hw : ∑' k, w k = 1 := ENNReal.tsum_geometric_add_one _ |>.trans (by
    rw [ENNReal.one_sub_inv_two, inv_inv]; exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top)
  refine ⟨Measure.sum fun k => w k • Measure.dirac k, ⟨?_⟩, fun n h => ?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, hw]
  · rw [Measure.sum_apply _ (measurableSet_singleton n), ENNReal.tsum_eq_zero] at h
    have h1 := h n
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton n), indicator_of_mem (mem_singleton n), Pi.one_apply, smul_eq_mul, mul_one] at h1
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) h1

/-- The node with a number. -/
def dec (n : ℕ) : S07.Node := (Encodable.decode n : Option S07.Node).getD []

theorem dec_encode (v : S07.Node) : dec (Encodable.encode v) = v := by unfold dec; rw [Encodable.encodek]; rfl

variable {c : ℝ}

theorem nmap_or (v : S07.Node) (w : RecursiveInput) : Conf (nmap c v w) dWin dWin ∨ ∃ a, EqOn (nmap c v w) (fun _ => a) (points dWin) := by
  cases h : nd byNum c w v with
  | none => exact Or.inr ⟨0, fun z _ => by rw [nmap_none h]⟩
  | some st =>
    rw [nmap_some h]
    obtain ⟨d, J, U⟩ := w
    exact (into_cases d v st h).2.imp (fun h => h.1) id

theorem conf_iff (v : S07.Node) (w : RecursiveInput) : Conf (nmap c v w) dWin dWin ↔ nmap c v w 0 ≠ nmap c v w (1 / 2) := by
  constructor
  · intro h h'
    have := h.inj z0_mem zh_mem h'
    norm_num at this
  · intro h
    rcases nmap_or v w with h1 | ⟨a, h1⟩
    · exact h1
    · exact absurd ((h1 z0_mem).trans (h1 zh_mem).symm) h

/-- An inert family of nodes. -/
theorem node_inert {E : Type} (i : E → S07.Node) (p : E → Fld dWin × (S07.Node → ℝ)) :
    Inert (fun w : S05.D × E => nmap c (i w.2) (w.1, p w.2)) {w | Conf (nmap c (i w.2) (w.1, p w.2)) dWin dWin} univ := by
  intro K ds ds' x e hK S _ hc hKs
  have h := nmap_swap (x := x) (e := p e) (i e) hK S hc hKs
  exact ⟨by show Conf (nmap c (i e) ((ds', x), p e)) dWin dWin; rw [h]; exact hc, fun z _ => congrFun h z⟩

variable {s : ℝ}

/-- The other coordinates. -/
abbrev oth (c : ℝ) : Measure (Fld dWin × (S07.Node → ℝ)) := (levelLaw c).prod freshTreeUniforms

instance oth_prob : IsProbabilityMeasure (oth c) := by have := level_prob c; unfold oth; infer_instance

/-- The field of the root in the chart of the node `v`. -/
def gv (c : ℝ) (v : S07.Node) (x : RecursiveInput) : Fld dWin := chg 2 dWin (nmap c v x) (unitField 2 x.1.1)

theorem std_oth : StandardBorelSpace (Fld dWin × (S07.Node → ℝ)) := by
  have : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn _
  infer_instance

/-- One node: the field is measurable. -/
theorem gv_aem (I : Inp) (hs : 0 < s) (v : S07.Node) :
    AEMeasurable (gv c v) ((recursiveInputLaw s c).restrict {x | Conf (nmap c v x) dWin dWin}) := by
  have := std_oth
  have mF : ∀ z ∈ points dWin, AEMeasurable (fun x => nmap c v x z) (recursiveInputLaw s c) := fun z hz => nmap_aem I hs c v hz
  have mN : NullMeasurableSet {x | Conf (nmap c v x) dWin dWin} (recursiveInputLaw s c) := by
    have e : {x | Conf (nmap c v x) dWin dWin} = {x | nmap c v x 0 = nmap c v x (1 / 2)}ᶜ := by ext x; exact conf_iff v x
    rw [e]; exact (nullMeasurableSet_eq_fun (mF 0 z0_mem) (mF _ zh_mem)).compl
  exact (loc_master hs (E := Fld dWin × (S07.Node → ℝ)) (η := oth c) (F := nmap c v) (N := {x | Conf (nmap c v x) dWin dWin}) (A := univ) mN
    (fun z hz => (mF z hz).restrict) (fun _ h => h) (ae_of_all _ fun _ => mem_univ _) (node_inert (fun _ => v) id)).1

/-- The order of the coordinates. -/
theorem reorder (π : Measure ℕ) [IsProbabilityMeasure π] {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B)
    [SFinite μ] [SFinite ν] : MeasurePreserving (fun q : ℕ × (A × B) => (q.2.1, (q.1, q.2.2))) (π.prod (μ.prod ν)) (μ.prod (π.prod ν)) :=
  (measurePreserving_prodAssoc μ π ν).comp (((Measure.measurePreserving_swap (μ := π) (ν := μ)).prod (MeasurePreserving.id ν)).comp
    ((measurePreserving_prodAssoc π μ ν).symm MeasurableEquiv.prodAssoc))

/-- **All nodes with one cover.** -/
theorem all_loc (I : Inp) (hs : 0 < s) (c : ℝ) : ∃ μ : Measure (Fld dWin), LocGFF dWin μ ∧ ∀ B, MeasurableSet B → μ B = 0 →
    ∀ v, ∀ᵐ x ∂recursiveInputLaw s c, Conf (nmap c v x) dWin dWin → gv c v x ∉ B := by
  have := std_oth
  obtain ⟨π, hπ, h0⟩ := exists_full
  have pK := P101.K_prob P158.l44 (Or.inr rfl) hs
  let E := ℕ × (Fld dWin × (S07.Node → ℝ))
  let F : S05.D × E → ℂ → ℂ := fun w => nmap c (dec w.2.1) (w.1, w.2.2)
  let M : Measure (S05.D × E) := (S05.K 2 s).prod (π.prod (oth c))
  have r := reorder π (S05.K 2 s) (oth c)
  have q : MeasurePreserving (fun w : S05.D × E => ((w.1, w.2.2) : RecursiveInput)) M (recursiveInputLaw s c) :=
    (MeasurePreserving.id (S05.K 2 s)).prod (measurePreserving_snd (μ := π) (ν := oth c))
  have mF : ∀ z ∈ points dWin, AEMeasurable (fun w => F w z) M := fun z hz => by
    refine glue_ae (E := fun n : ℕ => {w : S05.D × E | w.2.1 = n}) (y := 0) (fun n => ?_) (fun n => measurable_snd.fst (measurableSet_singleton n))
      (ae_of_all _ fun w h => absurd rfl (h w.2.1))
    have a1 : AEMeasurable (fun w : S05.D × E => nmap c (dec n) (w.1, w.2.2) z) M :=
      (nmap_aem I hs c (dec n) hz).comp_quasiMeasurePreserving q.quasiMeasurePreserving
    refine a1.restrict.congr ?_
    refine (ae_restrict_iff' (measurable_snd.fst (measurableSet_singleton n))).2 (ae_of_all _ fun w hw => ?_)
    have hw' : w.2.1 = n := hw
    show nmap c (dec n) _ z = nmap c (dec w.2.1) _ z
    rw [hw']
  have mN : NullMeasurableSet {w | Conf (F w) dWin dWin} M := by
    have e : {w | Conf (F w) dWin dWin} = {w | F w 0 = F w (1 / 2)}ᶜ := by ext w; exact conf_iff _ _
    rw [e]; exact (nullMeasurableSet_eq_fun (mF 0 z0_mem) (mF _ zh_mem)).compl
  obtain ⟨k1, k2⟩ := loc_master hs (E := E) (η := π.prod (oth c)) (F := F) (N := {w | Conf (F w) dWin dWin}) (A := univ) mN
    (fun z hz => (mF z hz).restrict) (fun _ h => h) (ae_of_all _ fun _ => mem_univ _) (node_inert (fun e : E => dec e.1) fun e => e.2)
  refine ⟨_, k2, fun B hB hB0 v => ?_⟩
  have h1 := (ae_restrict_iff'₀ mN).1 (ae_of_ae_map k1 (measure_eq_zero_iff_ae_notMem.1 hB0))
  have h2 := Measure.ae_ae_of_ae_prod (r.quasiMeasurePreserving.ae h1)
  have h3 := (ae_iff_of_countable.1 h2) (Encodable.encode v) (h0 _)
  filter_upwards [h3] with x hx hc
  have hx' : Conf (nmap c (dec (Encodable.encode v)) x) dWin dWin → gv c (dec (Encodable.encode v)) x ∉ B := hx
  rw [dec_encode] at hx'
  exact hx' hc

theorem jumpBranch_eq {w : RecursiveInput × ST3.LoopCollection} {a : List ℕ} {v : S07.Node} (h : jnode c a w.1 = some v) :
    jumpBranch c w a = nbr c v w.1 := by
  unfold jumpBranch
  rw [show jumpNode c w a = some v from h]; rfl

/-- **`S44.NodeField`** for every coupling with the right input. -/
theorem nodeField (I : Inp) (hG : Q13_grid) (hs : 0 < s) {Q : Measure (RecursiveInput × ST3.LoopCollection)}
    (hQ : Q.map Prod.fst = recursiveInputLaw s c) : S44.NodeField Q c := by
  intro a A _ hp
  have q1 : Measure.QuasiMeasurePreserving Prod.fst Q (recursiveInputLaw s c) := ⟨measurable_fst, hQ ▸ Measure.AbsolutelyContinuous.refl _⟩
  let Ev : S07.Node → Set (RecursiveInput × ST3.LoopCollection) := fun v => Prod.fst ⁻¹' {w | jnode c a w = some v}
  have mE : ∀ v, NullMeasurableSet (Ev v) Q := fun v => (jnode_null I hs c a v).preimage q1
  let f : RecursiveInput × ST3.LoopCollection → Fld dWin := fun w => unitField 2 (jumpBranch c w a).parent.disk.1
  have hf : ∀ᵐ w ∂Q, ∀ v, w ∈ Ev v → f w = gv c v w.1 ∧ Conf (nmap c v w.1) dWin dWin := by
    filter_upwards [q1.ae (all_ok I hG hs c)] with w hO v hv
    obtain ⟨st, hst⟩ := jnode_some c a w.1 v hv
    have hc := (hO v st hst).conf
    refine ⟨?_, by rw [nmap_some hst]; exact hc⟩
    show unitField 2 (jumpBranch c w a).parent.disk.1 = _
    rw [jumpBranch_eq hv, nbr_some c hst]
    exact nmap_field hst hc
  have hA : ∀ᵐ w ∂Q, w ∈ A → w ∈ ⋃ v, Ev v := (ae_imp_of_ae_restrict hp).mono fun w h hw => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h hw)
    exact mem_iUnion.2 ⟨v, hv⟩
  have m1 : AEMeasurable f (Q.restrict A) := by
    refine AEMeasurable.mono_measure ?_ (Measure.restrict_mono_ae hA)
    refine aemeasurable_iUnion_iff.2 fun v => ?_
    obtain ⟨g, mg, hg⟩ := gv_aem (c := c) I hs v
    refine ⟨fun w => g w.1, mg.comp measurable_fst, (ae_restrict_iff'₀ (mE v)).2 ?_⟩
    filter_upwards [hf, q1.ae (ae_imp_of_ae_restrict hg)] with w h1 h2 hw
    rw [(h1 v hw).1]; exact h2 (h1 v hw).2
  obtain ⟨μ, k1, k2⟩ := all_loc I hs c
  refine S03S2.loc_mono k1 (Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_)
  refine measure_eq_zero_iff_ae_notMem.2 ((ae_map_iff m1 hB.compl).2 ?_)
  refine ae_mono (Measure.restrict_mono_ae hA) ((ae_restrict_iff'₀ (NullMeasurableSet.iUnion mE)).2 ?_)
  filter_upwards [hf, ae_all_iff.2 fun v => q1.ae (k2 B hB h0 v)] with w h2 h4 hw
  obtain ⟨v, hv⟩ := mem_iUnion.1 hw
  rw [(h2 v hv).1]; exact h4 v (h2 v hv).2

end CriticalFK.P475
