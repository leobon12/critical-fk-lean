import CriticalFK.P1791
import CriticalFK.P1791Short

/-! P1791: the plan of P1695 with the clause `Short`: first node of a named branch, and the two reconstruction statements, from the pieces 1 to 4 of
P1695 alone. The proofs are those of `P1695Defs`, `P1695Main`, `P1695Plan`; only the source is new. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1791
open I01 S08 P1153 P1163 P560 P1695

/-- `P1695.Gap6'` for trees whose sources are at most 1. -/
def Gap6Repaired : Prop :=
  P560.Gap1 → ∀ c : FiniteChartCode, c.Separable → ∀ e P x m P' x' m' t t' C f f', Twin c e P x m P' x' m' t t' C f f' →
    Short t → Short t' → Run' c P x m t C → Run' c P' x' m' t' C →
      (headOf (subtree (f e) t), pathOf (subtree (f e) t)) = (headOf (subtree (f' e) t'), pathOf (subtree (f' e) t'))

theorem Gap6Repaired_plan (g1 : CriticalFK.P1695.Gap1) (g2 : CriticalFK.P1695.Gap2) (g3 : CriticalFK.P1695.Gap3) (g4 : CriticalFK.P1695.Gap4) :
    Gap6Repaired := by
  intro h1 c hc e P x m P' x' m' t t' C f f' tw q q' r r'
  obtain ⟨v, hv, -⟩ := r.run.fine.good.node (f e)
  obtain ⟨v', hv', -⟩ := r'.run.fine.good.node (f' e)
  have S : Spot c P x m t C e (f e) v := ⟨r, tw.mem, tw.at_ e tw.mem, hv⟩
  have S' : Spot c P' x' m' t' C e (f' e) v' := ⟨r', tw.mem, tw.at' e tw.mem, hv'⟩
  obtain ⟨s, b, ι, hs⟩ := g1 h1 c e ⟨_, _, _, _, _, _, _, S⟩
  obtain ⟨val, T, K, D, l, sg⟩ := hs _ _ _ _ _ _ _ S
  obtain ⟨val', T', K', D', l', sg'⟩ := hs _ _ _ _ _ _ _ S'
  obtain ⟨hp, hsv⟩ := chain_unique K K' (same_times S S' T T' K K')
    (fun n y z hn => NNReal.coe_injective ((D n y z hn).trans (D' n y z hn).symm)) fun i hi => by
      obtain ⟨q, h2, h3, h4⟩ := cut_request (r.run.real 0) hi
      rw [← K.cut, ← K'.cut]
      rcases jumpCut_kind h2 h3 h4 with ⟨κ, rfl⟩ | h5
      · exact g3 h1 g1 g2 c e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tw S S' T T' i hi κ h2
      · exact g4 h1 g1 c e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tw S S' T T' i hi q h2 h3 h5
  have hsrc := Gap5Repaired_of h1 g1 c e _ _ _ _ _ _ _ _ _ _ _ _ _ q q' S S' hp
  have hl : life v = life v' := by rw [l, l', hsv]
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (sg.symm.trans sg')
  have e1 : subtree (f e) t [] = .inr (Encodable.encode ([] : S12.Address), v.2) := by
    unfold subtree rekey; rw [P1695.below_nil, hv]; rfl
  have e2 : subtree (f' e) t' [] = .inr (Encodable.encode ([] : S12.Address), v'.2) := by
    unfold subtree rekey; rw [P1695.below_nil, hv']; rfl
  refine Prod.ext ?_ ?_
  · change headOf _ = headOf _
    simp only [headOf, e1, e2, Sum.map_inr, headFun]
    change v.2.2.2.2.1 = v'.2.2.2.2.1 at hl
    rw [hs1, hs2, hsrc, hl]
  · change P1163.pathOf _ = P1163.pathOf _
    simp only [P1163.pathOf, e1, e2, Sum.elim_inr]
    exact hp

/-- The cut of a repaired run determines its tree, if the sources are at most 1. -/
def RebuildRepaired : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ P x m P' x' m' t t' C, Short t → Short t' → Run' c P x m t C → Run' c P' x' m' t' C → t = t'

theorem rebuildRepaired_plan (h1 : P560.Gap1) (h6 : Gap6Repaired) (h7 : P560.Gap7) (h8 : P560.Gap8) : RebuildRepaired := by
  intro c hc P x m P' x' m' t t' C q q' r r'
  have h := r.run
  have h' := r'.run
  obtain ⟨f, f0, f1, hf⟩ := h.places
  obtain ⟨f', f0', f1', hf'⟩ := h'.places
  obtain ⟨K, hK⟩ : ∃ K, ∀ e ∈ names c, e.length ≤ K :=
    ⟨(names c).sup List.length, fun e he => Finset.le_sup (f := List.length) he⟩
  have key : ∀ k, ∀ e ∈ names c, K - e.length ≤ k → subtree (f e) t = subtree (f' e) t' := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro e he hk
      have tw : Twin c e P x m P' x' m' t t' C f f' := ⟨h, h', he, hf, hf', fun g hg hab => by
        have l1 := above_length hab
        have l2 := hK g hg
        exact ih (K - g.length) (by omega) g hg le_rfl⟩
      obtain ⟨r1, r2⟩ := Prod.mk.inj (h6 h1 c hc e P x m P' x' m' t t' C f f' tw q q' r r')
      have r3 := h7 h1 c hc e P x m P' x' m' t t' C f f' tw r2
      have r4 := h8 h1 c hc e P x m P' x' m' t t' C f f' tw ⟨r1, r2, r3⟩
      rw [← rebuild_eq _ (h.fine.area (f e)), ← rebuild_eq _ (h'.fine.area (f' e)), r1, r2, r3, r4]
  have e0 := key _ [] (nil_mem c) le_rfl
  have e1 := key _ [0] (red_mem c) le_rfl
  rw [f0, f0'] at e0
  rw [f1, f1'] at e1
  rw [← joinCentral_subtrees t h.births, ← joinCentral_subtrees t' h'.births, e0, e1]

theorem rebuild_set (h : RebuildRepaired) {c : FiniteChartCode} (hc : c.Separable) {R : Set (S12.PrimaryInput × ChartCut c)} (mR : MeasurableSet R)
    (hR : ∀ v ∈ R, Short v.1 ∧ ∃ P x m, Run' c P x m v.1 v.2) :
    ∃ g : OutsideData × (Fin c.blocks → TreeArray) → ChartInput, Measurable g ∧ ∀ v ∈ R, g (packCut c v.2) = (v.1, v.2.1) := by
  have : Nonempty (S12.PrimaryInput × ChartCut c) :=
    ⟨S12.emptyPrimary, (fun _ => 0, fun _ => 0, fun _ => stepWordPath 0 []), fun _ _ => freshMode, fun _ _ => S12.emptyPrimary⟩
  obtain ⟨g, mg, hg⟩ := inverse_of_injOn (a := fun v : S12.PrimaryInput × ChartCut c => v.2) mR measurable_snd fun v hv w hw e => by
      obtain ⟨q, P, x, m, r⟩ := hR v hv
      obtain ⟨q', P', x', m', r'⟩ := hR w hw
      change v.2 = w.2 at e
      rw [← e] at r'
      exact Prod.ext (h c hc P x m P' x' m' _ _ _ q q' r r') e
  refine ⟨fun u => ((g (unpackCut c u)).1, u.1.1), (mg.comp (measurable_unpackCut c)).fst.prodMk measurable_fst.fst, fun v hv => ?_⟩
  simp only [unpackCut_packCut, hg v hv]
  rfl

/-- Almost every limit is the limit of a repaired run whose tree has sources at most 1. -/
theorem reached_short {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} (h : Kind p) (hb : F.Borel)
    (hL : ActualBlockLimits p F L) (hB : ChartCutBorel) (hR : BlockReadoutBorel) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hF : FineTrees') (hQ : Quality) {c : FiniteChartCode} (hc : c.Separable) :
    ∃ R : Set (S12.PrimaryInput × ChartCut c), MeasurableSet R ∧ (∀ v ∈ R, Short v.1 ∧ ∃ P x m, Run' c P x m v.1 v.2) ∧
      ∀ᵐ z ∂allChartMeasure p c, limitTreeCut p L c z ∈ R := by
  obtain ⟨R, mR, r1, r2⟩ := reached' h hb hL hB hR h1 h3 hF hQ hc
  refine ⟨R ∩ Prod.fst ⁻¹' {t | Short t}, mR.inter (measurable_fst short_measurable), fun v hv => ⟨hv.2, r1 v hv.1⟩, ?_⟩
  filter_upwards [r2, P1163.ae_chart (short_ae h)] with z h5 h6 using ⟨h5, h6⟩

/-- **The reconstruction** from the pieces 1 to 4 of P1695 and the other pieces of P560. -/
theorem TreeChartReconstruct_plan (g1 : CriticalFK.P1695.Gap1) (g2 : CriticalFK.P1695.Gap2) (g3 : CriticalFK.P1695.Gap3)
    (g4 : CriticalFK.P1695.Gap4) (h2 : CriticalFK.P1695.FineTrees') (h3 : CriticalFK.P560.Gap3) (h7 : CriticalFK.P560.Gap7)
    (h8 : CriticalFK.P560.Gap8) (h1 : CriticalFK.P560.Gap1) (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem)
    (k3 : CriticalFK.I01.ChartCutBorel) (k4 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.I01.TreeChartReconstruct := by
  intro Ω _ p F L hp c hc
  obtain ⟨R, mR, r1, r2⟩ := reached_short (Or.inl hp.1) hp.2.1.1 hp.2.2.2 k3 k4 k1 k2 h2 (h3 h1) hc
  obtain ⟨g, mg, hg⟩ := rebuild_set (rebuildRepaired_plan h1 (Gap6Repaired_plan g1 g2 g3 g4) h7 h8) hc mR r1
  exact ⟨g, mg, r2.mono fun z hz => hg _ hz⟩

/-- The same for maps of random and of exact size with one common map (`P594.Gap7`). -/
theorem PairReconstruct_plan (g1 : CriticalFK.P1695.Gap1) (g2 : CriticalFK.P1695.Gap2) (g3 : CriticalFK.P1695.Gap3)
    (g4 : CriticalFK.P1695.Gap4) (h2 : CriticalFK.P1695.FineTrees') (h3 : CriticalFK.P560.Gap3) (h7 : CriticalFK.P560.Gap7)
    (h8 : CriticalFK.P560.Gap8) (h1 : CriticalFK.P560.Gap1) (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem)
    (k3 : CriticalFK.I01.ChartCutBorel) (k4 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.P594.PairReconstruct := by
  intro n Ω Ω' _ _ x y T T' F L N hx hy _ c hc
  obtain ⟨R, mR, r1, r2⟩ := reached_short (Or.inl hx.1.1.1) hx.2.2.2.1 hx.2.2.2.2.2.1 k3 k4 k1 k2 h2 (h3 h1) hc
  obtain ⟨R', mR', r1', r2'⟩ := reached_short (Or.inr ⟨n, hy.1.1⟩) hy.2.2.2.1 hy.2.2.2.2.2.1 k3 k4 k1 k2 h2 (h3 h1) hc
  obtain ⟨g, mg, hg⟩ := rebuild_set (rebuildRepaired_plan h1 (Gap6Repaired_plan g1 g2 g3 g4) h7 h8) hc (mR.union mR')
    fun v hv => hv.elim (r1 v) (r1' v)
  exact ⟨g, mg, r2.mono fun z hz => hg _ (Or.inl hz), r2'.mono fun z hz => hg _ (Or.inr hz)⟩

end CriticalFK.P1791
#print axioms CriticalFK.P1791.Gap6Repaired_plan
#print axioms CriticalFK.P1791.TreeChartReconstruct_plan
#print axioms CriticalFK.P1791.PairReconstruct_plan
