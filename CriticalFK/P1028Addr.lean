import CriticalFK.P987Tree

/-! P1028: addresses below a node of the tree, and the transfer of almost sure statements to the fresh trees below the nodes. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1028
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201 CriticalFK.P609
open ST3 (LoopCollection Loop Occurrence occurrenceLoop mapCollection)

/-! ## Addresses -/

theorem ch_app (k : Kn) (ν κ : Nd) (ω : Om) :
    (TK k one).ch (κ ++ ν) ω = (TK k one).ch ν ω ∘ (TK (sta k ν) one).ch κ (sb ν ω) := by
  rw [sub_ch, sub_TK]

theorem bd_below {k : Kn} {ν : Nd} (hν : ¬ (sta k ν).Lf) {ω : Om} (hx : ω ∈ (TK k one).ex ν) (κ : Nd) :
    (TK k one).bd (Nn k) ω (κ ++ ν) ↔ (TK (sta k ν) one).bd (Nn (sta k ν)) (sb ν ω) κ := by
  have hn : ∀ κ : Nd, κ ++ ν ∈ Nn k ↔ κ ∈ Nn (sta k ν) := fun κ => by
    show ¬ _ ↔ ¬ _; rw [sta_app]
  have ht : ∀ κ : Nd, tl (Nn k) (κ ++ ν) ↔ tl (Nn (sta k ν)) κ := fun κ => by
    induction κ with
    | nil => exact ⟨fun _ => trivial, fun _ => P987.ancestors_nonfinal k ν hν⟩
    | cons j κ ih => exact and_congr ih (hn κ)
  have hx' := sub_ex (TK k one) ν ω κ
  rw [sub_TK] at hx'
  show ((_ ∧ _) ∧ _) ↔ ((_ ∧ _) ∧ _)
  rw [ht, hn, hx']
  exact and_congr_right fun _ => and_iff_right hx

/-- A node whose region meets the region of an earlier node is below it. -/
theorem below {T : Tr} {B : ℝ} (h : T.Ok B) {ω : Om} {z : ℂ} {ν : Nd} (hx : ω ∈ T.ex ν) (hz : z ∈ V (T.ch ν ω)) :
    ∀ μ : Nd, ω ∈ T.ex μ → z ∈ V (T.ch μ ω) → ν.length ≤ μ.length → ∃ κ, μ = κ ++ ν
  | [], h1, h2, h3 => ⟨[], h.same_gen (le_antisymm (Nat.zero_le _) h3) h1 hx h2 hz⟩
  | i :: μ, h1, h2, h3 => by
    rcases h3.eq_or_lt with h4 | h4
    · exact ⟨[], (h.same_gen h4 hx h1 hz h2).symm⟩
    · obtain ⟨κ, e⟩ := below h hx hz μ h1.1 (h.V_mono _ _ _ h2) (Nat.lt_succ_iff.1 h4)
      exact ⟨i :: κ, congrArg (List.cons i) e⟩

/-- A final node is below a nonfinal node, or the regions are disjoint. -/
theorem below_or {k : Kn} (hk : k.Vk) {ν μ : Nd} (hν : ¬ (sta k ν).Lf) {ω : Om} (hx : ω ∈ (TK k one).ex ν)
    (hμ : (TK k one).bd (Nn k) ω μ) :
    (∃ κ, μ = κ ++ ν) ∨ Disjoint (V ((TK k one).ch μ ω)) (V ((TK k one).ch ν ω)) := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 h2
  rcases le_or_gt ν.length μ.length with hl | hl
  · obtain ⟨κ, e⟩ := below (ok1 hk) hx hz' μ hμ.2 hz hl
    exact h1 κ e
  · obtain ⟨κ, e, hA, hκ, hzκ⟩ := (ok1 hk).anc (P987.ancestors_nonfinal k ν hν) hx hz' hl
    exact hμ.1.2 ((ok1 hk).same_gen e hκ hμ.2 hzκ hz ▸ hA)

theorem zero_nonfinal {k : Kn} (h : k.val = (0, 0)) : ¬ k.Lf := fun hl => by
  obtain ⟨x, -, h2, h3⟩ := leaf_val hl
  have := lm4_pos
  have h4 : x = 0 := congrArg Prod.fst (h2.symm.trans h)
  rcases h3 with h3 | h3 <;> linarith

/-- An almost sure statement on fresh trees holds below every node of value zero. -/
theorem ae_below {k : Kn} (hk : k.Vk) {R : Kn → Om → HField → Prop}
    (h : ∀ k : Kn, k.Vk → k.val = (0, 0) → ∀ N : Kernel Om HField, Ker k one N → ∀ᵐ q ∂(TK k one).P ⊗ₘ N, R k q.1 q.2)
    {N : Kernel Om HField} (hN : Ker k one N) : ∀ᵐ q ∂(TK k one).P ⊗ₘ N, ∀ ν : Nd, (sta k ν).val = (0, 0) → q.1 ∈ (TK k one).ex ν →
      R (sta k ν) (sb ν q.1) (pr ((TK k one).ch ν q.1) q.2) := by
  have ho := ok1 hk
  have := ho.prob
  have := hN.mar
  refine ae_all_iff.2 fun ν => ?_
  by_cases h0 : (sta k ν).val = (0, 0)
  · obtain ⟨N', hN', he⟩ := fresh_k hk hN ν
    have := hN'.mar
    have := (ok1 (sta_vk hk ν)).prob
    have hp : ∀ᵐ q ∂(((TK k one).P.restrict ((TK k one).ex ν)).map (cut ν)).prod ((TK (sta k ν) one).P ⊗ₘ N'),
        R (sta k ν) q.2.1 q.2.2 := Measure.quasiMeasurePreserving_snd.ae (h _ (sta_vk hk ν) h0 N' hN')
    rw [← he] at hp
    have hm : Measurable fun q : Om × HField => (cut ν q.1, (sb ν q.1, pr ((TK k one).ch ν q.1) q.2)) :=
      ((meas_cut ν).comp measurable_fst).prodMk (((meas_sb ν).comp measurable_fst).prodMk (P468.measurable_nodeField ho ν))
    have hE : MeasurableSet {q : Om × HField | q.1 ∈ (TK k one).ex ν} := measurable_fst (ho.mex ν)
    filter_upwards [(ae_restrict_iff' hE).1 (ae_of_ae_map hm.aemeasurable hp)] with q hq _ hx using hq hx
  · exact ae_of_all _ fun _ h1 => (h0 h1).elim

end CriticalFK.P1028
