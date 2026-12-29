import CriticalFK.P365Chain
import CriticalFK.P366Covers

/-! P365: U9.upper-chain and U9.small-circuits, without hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P365
open CriticalFK.S17

/-- The ledger of all complete steps of the march. -/
def ledger {O : Window} (D : P02.Distance O) (γ : C(unitInterval, O)) (m : ℕ)
    (T : ℕ → unitInterval) (σ : ℕ → S15.Shell) : ChainLedger :=
  ⟨m, fun i => σ i, fun i => T i, fun i => T (i + 1), fun i => D (γ (T i), γ (T (i + 1)))⟩

theorem ledger_weight {O : Window} (D : P02.Distance O) (γ : C(unitInterval, O)) (m : ℕ)
    (T : ℕ → unitInterval) (σ : ℕ → S15.Shell) (ξ : ℝ) :
    (ledger D γ m T σ).weightSum ξ = ∑ i ∈ Finset.range m, S18.weight ξ (σ i).label :=
  Fin.sum_univ_eq_sum_range (fun i => S18.weight ξ (σ i).label) m

/-- The ledger pays the first term of the cost by reference length. -/
theorem ledger_cost {O : Window} {D : P02.Distance O} {γ : C(unitInterval, O)}
    {S : Finset S15.Shell} {L : ChainLedger} {a ξ K₀ : ℝ} (ha : 0 < a) (hK : 0 < K₀)
    (h : UpperLedger D γ S L a ξ) :
    ENNReal.ofReal (K₀ * L.weightSum ξ) ≤ ENNReal.ofReal (K₀ / a) * P02.curveLength D γ := by
  obtain ⟨-, -, h1, h2⟩ := h
  have h3 : ENNReal.ofReal (a * L.weightSum ξ) ≤ P02.curveLength D γ := by
    refine le_trans ?_ h2
    rw [ChainLedger.weightSum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
      fun i _ => mul_nonneg ha.le (P366.weight_pos ξ _).le]
    exact Finset.sum_le_sum fun i _ => h1 i
  calc ENNReal.ofReal (K₀ * L.weightSum ξ)
      = ENNReal.ofReal (K₀ / a) * ENNReal.ofReal (a * L.weightSum ξ) := by
        rw [← ENNReal.ofReal_mul (div_pos hK ha).le]
        congr 1; field_simp
    _ ≤ _ := by gcongr

/-- U9.upper-chain, with geometric constant 1. -/
theorem U9_upper_chain_of : CriticalFK.S17.U9_upper_chain := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro Ω O W E hS hpu ω D _ _ g K S r a K₀ ξ hg _ ha hK₀ _ hr _ hU γ p hγK _ _ hp
  obtain ⟨-, ρ, hρ, hfol⟩ := hp
  have hout : 0 < g.outer := by obtain ⟨h1, h2, h3, -⟩ := hg; linarith
  have hsmall : ∀ᶠ N in atTop, 2 * (g.outer * r N) < ρ := by
    have := (hr.const_mul g.outer).const_mul 2
    simp only [mul_zero] at this
    exact this.eventually_lt_const hρ
  filter_upwards [hsmall] with N hN
  obtain ⟨hcov, hshell⟩ := hU N
  obtain ⟨m, T, σ, hT, hT0, hT1, hσ, hin, hch⟩ := exists_march hg hcov γ hγK
  have hled : UpperLedger D γ (S N) (ledger D γ m T σ) a ξ := by
    refine ⟨⟨fun i => hT (Nat.le_succ _), fun i k hik => hT hik⟩, fun i => (hσ i).1,
      fun i => (hshell _ (hσ i).1).2 _ (hσ i).2 _ (hch i i.2), ?_⟩
    calc (∑ i, (ledger D γ m T σ).charge i)
        = ∑ i ∈ Finset.range m, D (γ (T i), γ (T (i + 1))) :=
          Fin.sum_univ_eq_sum_range (fun i => D (γ (T i), γ (T (i + 1)))) m
      _ ≤ ∑ i ∈ Finset.range (m + 1), D (γ (T i), γ (T (i + 1))) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ m))
      _ ≤ _ := by
          refine le_iSup₂_of_le (m + 1) T ?_
          rw [iSup_pos hT, iSup_pos hT0, iSup_pos hT1]
  refine ⟨ledger D γ m T σ, hled, fun η hη => ?_⟩
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hev : ∀ᶠ j in atTop, ∀ s ∈ S N, ∃ w : W j, E.available ω j w ∧
      SimpleCircuit (E.draw ω j w) ∧ Winds g s (E.draw ω j w) ∧
      E.cost ω j w ≤ ENNReal.ofReal (K₀ * S18.weight ξ s.label + η / (m + 1)) :=
    (Finset.eventually_all (S N)).2 fun s hs => (hshell s hs).1 _ (div_pos hη hm)
  filter_upwards [hev] with j hj
  have : Nonempty (W j) := (hj _ (hσ 0).1).nonempty
  choose! c hc1 _ hc3 hc4 using hj
  obtain ⟨w, hw, hsh, hcost⟩ := chain_walk hS hg (δ := ρ) (fun s hs => (hcov.2 s hs).1)
    (fun s hs => by
      have := mul_le_mul_of_nonneg_left (hcov.2 s hs).2.1 hout.le
      linarith) (fun s hs => ⟨hc1 s hs, hc3 s hs⟩) γ hT hT0 hT1 (fun i => (hσ i).1) hin
  have hterm : 0 ≤ terminalWeight ξ (S N) := P366.terminalWeight_nonneg ξ _
  have hwpos : ∀ s : S15.Shell, 0 < S18.weight ξ s.label := fun s => P366.weight_pos ξ _
  have hreal : (E.edges ω j w : ℝ) / E.denominator j ≤
      K₀ * (ledger D γ m T σ).weightSum ξ + (1 * K₀ * terminalWeight ξ (S N) + η) := by
    have h1 : ∀ i, (E.edges ω j (c (σ i)) : ℝ) / E.denominator j ≤
        K₀ * S18.weight ξ (σ i).label + η / (m + 1) := fun i =>
      (ENNReal.ofReal_le_ofReal_iff (add_pos (mul_pos hK₀ (hwpos _)) (div_pos hη hm)).le).1
        (hc4 _ (hσ i).1)
    have h2 : (E.edges ω j w : ℝ) ≤
        ∑ i ∈ Finset.range (m + 1), (E.edges ω j (c (σ i)) : ℝ) := by exact_mod_cast hcost
    have h3 := div_le_div_of_nonneg_right h2 (hpu j).le
    rw [Finset.sum_div] at h3
    have h4 := h3.trans (Finset.sum_le_sum fun i _ => h1 i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_range_succ] at h4
    have h5 : ((m + 1 : ℕ) : ℝ) * (η / (m + 1)) = η := by push_cast; field_simp
    have h6 := mul_le_mul_of_nonneg_left (P366.weight_le_terminal ξ (hσ m).1) hK₀.le
    rw [h5] at h4
    rw [ledger_weight]
    linarith
  refine ⟨w, hw, hsh.follows hS.1 hw le_rfl hfol, ENNReal.ofReal_le_ofReal (by linarith), ?_⟩
  refine (ENNReal.ofReal_le_ofReal hreal).trans (ENNReal.ofReal_add_le.trans ?_)
  exact add_le_add (ledger_cost ha hK₀ hled) le_rfl

/-- U9.small-circuits; the proof is that of P366. -/
theorem U9_small_circuits_of : CriticalFK.S17.U9_small_circuits := P366.U9_small_circuits_of

end CriticalFK.P365
