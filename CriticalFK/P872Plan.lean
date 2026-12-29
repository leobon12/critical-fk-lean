import CriticalFK.P872StepChart
import CriticalFK.P872Ring
import CriticalFK.P872Root
import CriticalFK.P33Power

/-! P872: pieces of the plan for `P537.Gap1` (true since the contract contains `I01.ExplorationMesh`):
the convergence of one node (`Gap1`) and the schedule of one caller (`Gap3`). The geometry of one caller
(`P872StepChart`, `Gap4_of`), the central ring (`P872Ring`, `Gap2_of`) and the roots (`P872Root`) are
proved. The assembly stands in `P872Assembly`: since one mark cuts one axis only (`I01.MarksSeparate`) the
blocks of different callers need different mark keys, which `Gap3` does not promise; the
assembly takes the charts of `P873` (`P873.keyedBlock`), and needs `Gap1` only. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P872
open I01 P873

/-- Convergence of ONE node, no geometry, no mosaic. `PrimaryLabels` gives at the sample the J1
convergence of `callerPath` and of the lifetime; `RingBalance` (in `ExplorationMesh`) replaces the
maximum in `jumpIndices` by the outer length. So large steps are the large jumps of the limit
path; J1 convergence keeps their number, order, side, sign and times and merges no two of them.
Take a rational cutoff `κ < s` which is no jump size of the limit path, and rational time windows
between the finitely many jump times above it. `palmBlue / scale` tends to a positive number
(`D7_1`; path of `[]` at time 0), so `q` with `q * lim` in the same gap of jump sizes selects the
same steps. Children: finitely many ranks for sizes above a level; `PrimaryRequests` finds each
present child by one request (in both units), and different jumps have different limit times, so `kid n` is fixed. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    ∀ᵐ ω ∂p.law, ∀ a v, (p.limit ω).tree a = .inr v → ∀ t s : ℝ,
      0 < t → ENNReal.ofReal t < v.2.2.2.2.1 → 0 < s → CutsStabilize p ω a t s

/-- Schedule of one caller, deterministic, no geometry. `t` from `EndMesh`, `s` from `SweepMesh`
and `RingMesh`, cuts from `CutsStabilize`. Requests with the address `n`: a sweep in every gap (its
ends are `start`, marks, `beforeJump`, `afterJump`), one `.bridge` for a bridge jump, narrow
`.chunk`s from `start` to `stop` for a ring (at most `B * scale` long; long enough by
`RingBalance`), one `.terminal` at the last time. `K`: for the jump `(f, r)` the number
`encode (f, q, r)`, where `q` is the cutoff in the unit `palmBlue` (`descendMosaicCaller`); `idx`
gives `kid`. Since the callers agree, `mosaicTrace x n = requestTrace x a`, the same for states and
jump indices. Small: sweeps by `SweepMesh`, chunks by `RingMesh`, the terminal by `EndMesh`, a
bridge (one edge) by `FlagsSmall`. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω),
    Tendsto p.scale atTop atTop → (∀ j, 0 < p.scale j) → FlagsSmall p ω →
    SweepMesh p ω → EndMesh p ω → RingMesh p ω → RingBalance p ω →
    ∀ a v n, (p.limit ω).tree a = .inr v →
    (∀ᶠ j in atTop, mosaicCaller (p.finite j ω) n = finiteCaller (p.finite j ω) a) →
    (∀ t s : ℝ, 0 < t → ENNReal.ofReal t < v.2.2.2.2.1 → 0 < s → CutsStabilize p ω a t s) →
    ∀ δ : ℝ, 0 < δ → ∃ (b : Block) (K : Finset ℕ) (idx : ℕ → ℕ), b.Named n ∧
      ∀ u, InteriorSeeds u → ∀ᶠ j in atTop,
        (∃ pos T, StepChart (p.finite j ω) (p.scale j) u n b K pos T) ∧ BlockSmall p ω δ j u b ∧
        ∀ s ∈ K, mosaicCaller (p.finite j ω) (child n s) =
          finiteCaller (p.finite j ω) (child a (idx s))

theorem interior_ae : ∀ᵐ u ∂seedsLaw, InteriorSeeds u := by
  refine ae_all_iff.mpr fun k => ?_
  have h := measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) (4, [], k)
  have h0 : ∀ᵐ x ∂seedLaw, x ∈ Ioo (0 : ℝ) 1 := by
    rw [seedLaw, ← restrict_Ioo_eq_restrict_Ico]
    exact ae_restrict_mem measurableSet_Ioo
  exact h.quasiMeasurePreserving.ae h0

/-- Convergence of a node: absence, and presence with a route which has a step. -/
theorem present_ae {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address}
    (h : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ω).tree a))) :
    ((p.limit ω).tree a = .inl () → ∀ᶠ j in atTop, finiteCaller (p.finite j ω) a = none) ∧
    ∀ v, (p.limit ω).tree a = .inr v → 0 < v.2.2.2.2.1 →
      ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c ∧
        0 < (callerTrace (p.finite j ω).2.1 c).length := by
  constructor
  · intro ha
    filter_upwards [h (isOpen_range_inl.mem_nhds ⟨(), ha.symm⟩)] with j hj
    cases hc : finiteCaller (p.finite j ω) a with
    | none => rfl
    | some c => obtain ⟨x, hx⟩ := hj; simp [finitePrimary, hc] at hx
  · intro v ha hv
    have ho : IsOpen {w : S12.PrimaryNode | 0 < w.2.2.2.2.1} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [h ((isOpenMap_inr _ ho).mem_nhds ⟨v, hv, ha.symm⟩)] with j hj
    obtain ⟨w, hw, hj⟩ := hj
    cases hc : finiteCaller (p.finite j ω) a with
    | none => simp [finitePrimary, hc] at hj
    | some c =>
      refine ⟨c, rfl, ?_⟩
      by_contra h0
      have h0 : (callerTrace (p.finite j ω).2.1 c).length = 0 := by omega
      simp only [finitePrimary, hc, Sum.inr.injEq] at hj
      rw [mem_setOf_eq, hj] at hw
      simp [callerNode, h0] at hw

end CriticalFK.P872
