import CriticalFK.P609Plan
import CriticalFK.P468CellMatch
import CriticalFK.P467Beads
import CriticalFK.P729Lines

/-! P985: identify the two independently defined alternating trees. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P985
open P25 P609 P468

def state : Kn → PrefixState
  | .root => .root
  | .bd s e => .bead s e
  | .old t => .standard t

theorem state_next (k : Kn) (s : Side) :
    state (k.nxt s) = PrefixState.next true (state k) s := by
  cases k with
  | root => rfl
  | bd t e =>
      by_cases h : s = t <;> simp [Kn.nxt, PrefixState.next, h, state, cv, oldType]
  | old t => rfl

theorem state_sta : ∀ ν : Nd, state (sta .root ν) = cutState ν
  | [] => rfl
  | i :: ν => by rw [sta, state_next, state_sta]; rfl

theorem state_split (k : Kn) : (state k).split true = k.spl := by
  cases k with
  | root => rfl
  | bd s e => rfl
  | old t => rfl

theorem dls_one (S : Spl) : dls S (fun _ => 1) = S := by
  cases S
  simp only [dls, dil_one, Function.comp_id]

theorem tree_eq : Tr0 = cuttingTree := by
  change Tr.mk _ _ = Tr.mk _ _
  congr 1
  funext ν
  change dls (sta .root ν).spl (fun _ => 1) = (cutState ν).split true
  rw [dls_one, ← state_sta, state_split]

theorem state_leaf (k : Kn) : criticalPm.Leaf (state k).ty ↔ k.Lf := by
  cases k with
  | root => simp [state, PrefixState.ty, Pm.Leaf, criticalPm, Kn.Lf, lm4_pos.ne']
  | bd s e => cases s <;> cases e <;> simp [state, PrefixState.ty, beadType, Pm.Leaf, Kn.Lf]
  | old t => rfl

theorem interior_eq : Nn .root = cuttingInterior 0 := by
  ext ν
  change (¬ (sta .root ν).Lf) ↔ ¬ (0 < ν.length ∧ criticalPm.Leaf (cutState ν).ty)
  rw [← state_sta, state_leaf]
  cases ν with
  | nil => simp [sta, Kn.Lf]
  | cons i ν => simp only [List.length_cons, Nat.zero_lt_succ, true_and]

theorem kernel_chars {N : Kernel Om HField} (hN : Ker .root one N) :
    ∀ n ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂N ω =
      Complex.exp (∑' μ, cuttingTree.term Φ (cuttingInterior n) ω μ) := by
  intro n ω Φ
  rw [P468.cutting_sum_eq, hN.ch]
  change gc (Tr0.rg (Nn .root) ω) (Tr0.vf (Nn .root) ω) Φ = _
  rw [tree_eq, interior_eq]

theorem bead_state (s : Side) {σ : List ℕ} (hσ : σ ≠ []) :
    sta .root (beadAddress s σ) = .bd s (decide (Even σ.length)) := by
  have h := (state_sta (beadAddress s σ)).trans (beadAddress_state s hσ)
  cases hk : sta .root (beadAddress s σ) <;> simp_all [state]

theorem disk_address {s : Side} {e : Bool} {ν : Nd} (hν : IsDisk s e ν) :
    ∃ σ j, σ ≠ [] ∧ ν = (s, j) :: beadAddress s σ ∧ e = decide (Even σ.length) := by
  obtain ⟨i, μ, rfl, hμ, hi⟩ := hν
  have h : cutState μ = .bead s e := by rw [← state_sta, hμ]; rfl
  obtain ⟨σ, hσ, rfl, he⟩ := beadAddress_classify h
  exact ⟨σ, i.2, hσ, by rw [← hi], he⟩

theorem same_chart {v : S44.Node} {ν : Nd} {ω : Om}
    (hν : ω ∈ cuttingTree.ex ν)
    (hc : ∃ a : ℝ, 0 < a ∧ ChartMatch v.chart (cuttingTree.ch ν ω) a) :
    SameChart v ν ω := by
  unfold SameChart
  rw [tree_eq]
  exact ⟨hν, hc⟩

/-- The probabilistic input: good canonical nodes, the root line, the
measurable normalized lines, and complete pocket lists. The deterministic
forward and backward matching theorems of P468 supply all three conclusions. -/
def Events : Prop := S41.C2 → ∀ N : Kernel Om HField, Ker .root one N →
  ∀ᵐ z ∂S41.D2.prod (cuttingTree.P ⊗ₘ N),
    (∀ s σ v, S44.bead s (z.1, z.2.2) σ = some v → S44.GoodNode s σ.length v) ∧
    S44.line z.2.2 = z.2.1 [] ∧ TreeLines z.1 z.2.2 z.2.1 ∧ TreePockets z.2.1

/-- Compiled outline: the target follows from the single probabilistic input. -/
theorem Gap2_of_events (h : Events) : P609.Gap2 := by
  intro c2 N hN
  rw [tree_eq]
  filter_upwards [h c2 N hN] with z ⟨hg, hr, hl, hp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s σ v hσ hv
    obtain ⟨τ, hm⟩ := bead_match_forward (hg s) hr hl hp hv
    have hτ : τ ≠ [] := fun he => hσ (hm.empty_iff.2 he)
    refine ⟨beadAddress s τ, ?_, same_chart hm.occupied ?_⟩
    · rw [hm.length]
      exact bead_state s hτ
    · obtain ⟨a, ha, hc, -⟩ := hm.chart
      exact ⟨a, ha, hc⟩
  · intro s σ v hv
    obtain ⟨τ, j, hm⟩ := cell_match_forward (hg s) hr hl hp hv
    refine ⟨(s, j) :: beadAddress s τ, ?_, same_chart hm.occupied hm.chart⟩
    refine ⟨(s, j), beadAddress s τ, rfl, ?_, rfl⟩
    rw [hm.length]
    exact bead_state s hm.nonempty
  · intro s e ν hν hex
    obtain ⟨τ, j, hτ, rfl, rfl⟩ := disk_address hν
    obtain ⟨σ, v, hv, hm⟩ := cell_match_backward (hg s) hr hl hτ hex
    exact ⟨σ, v, by rw [hm.length], hv, same_chart hm.occupied hm.chart⟩

theorem events : Events := by
  intro c2 N hN
  have := hN.mar
  have := cuttingTree_ok.prob
  obtain ⟨K, hK, hc, hs, hm⟩ := loop_coupling
  have := hK
  have hKN : K = N := by
    ext ω : 1
    exact P609.field_ext fun Φ => (hc 0 ω Φ).trans (kernel_chars hN 0 ω Φ).symm
  subst K
  have hf : (cuttingTree.P ⊗ₘ N).map Prod.fst = cuttingTree.P := Measure.fst_compProd _ N
  have hp : ∀ᵐ q ∂cuttingTree.P ⊗ₘ N, TreePockets q.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hf.symm ▸ ae_treePockets)
  have hb : ∀ᵐ q ∂cuttingTree.P ⊗ₘ N, S44.line q.2 = q.1 [] ∧ TreePockets q.1 := by
    filter_upwards [hm, hp] with q hq hp using ⟨hq.1, hp⟩
  have hmap : (S41.D2.prod (cuttingTree.P ⊗ₘ N)).map
      (fun z : HField × (Om × HField) => (z.1, z.2.2)) = S44.duoLaw := by
    change (S41.D2.prod (cuttingTree.P ⊗ₘ N)).map (Prod.map id Prod.snd) = S44.duoLaw
    rw [← Measure.map_prod_map S41.D2 (cuttingTree.P ⊗ₘ N) measurable_id measurable_snd,
      Measure.map_id, hs]
    rfl
  have hg := ae_of_ae_map (measurable_fst.prodMk measurable_snd.snd).aemeasurable
    (hmap.symm ▸ (P467.Q14_beads_of c2).1)
  have hl : ∀ᵐ z ∂S41.D2.prod (cuttingTree.P ⊗ₘ N), TreeLines z.1 z.2.2 z.2.1 :=
    (Measure.ae_prod_iff_ae_ae P729.measurable_lines).2
      (ae_of_all _ fun φ => ae_treeLines N (kernel_chars hN) φ)
  have hb' : ∀ᵐ z ∂S41.D2.prod (cuttingTree.P ⊗ₘ N),
      S44.line z.2.2 = z.2.1 [] ∧ TreePockets z.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae hb
  filter_upwards [hg, hl, hb'] with z hg hl hb using ⟨hg, hb.1, hl, hb.2⟩

/-- The surfaces of S44 are exactly the indicated P609 tree nodes, up to
positive dilations of their charts. No additional hypotheses are required. -/
theorem Gap2_of : P609.Gap2 := Gap2_of_events events

end CriticalFK.P985

#print axioms CriticalFK.P985.tree_eq
#print axioms CriticalFK.P985.kernel_chars
#print axioms CriticalFK.P985.Gap2_of_events
#print axioms CriticalFK.P985.Gap2_of
