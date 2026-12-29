import CriticalFK.P909Calm
import CriticalFK.P910Main
import CriticalFK.P651

/-! P909: `P658.Gap3` (raw coupling one level deeper) from eight independent pieces. The contracts are in `P909Contracts`, the data in `P909Data`.
Proved in the files `P909*`: rings and pinches along the coupling (`P909Ring`, `P909Root`, `P909Calm`), frames of the leaves, and the assembly below. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P909
open S48 P658

/-- Fans for ALL start windows on ONE noise space. Take the numbers uniform, the root disk with `unitLaw`, and one uniform `U a` for each address; build the
nodes by recursion on the address: rim in coordinates (`P908.rimM`, `childM`), first eligible entry of the list, `P908.askAt`, then a jointly measurable redraw
(`P652.redraw_noise`, `P652.redraw_fibre`, `P652.redraw_ae`). The law clause of `IsFan` is the product form of the noise (compare `P660Redraw`, `P660Resample`,
`P908Couple`). Stability is `P908.stable_index` (finally all indices, births, origins and rates at one address agree, so the nodes are EQUAL), with
`P908.typical_ae` for the exceptional null set. `StartClose` never mixes births and windows. `P658.Gap2` (proved, P908) is the statement in law; here the
common space is needed. -/
def Gap1 : Prop := RootsFree → FanJumpSizes → MasterFan

/-- Conditional independence of the sub-fans given the PATH of the root, its source number and the visible part of its list. Given the path the shifts are iid
(`IsDiskTree`), so the disks of the children are free; a fresh child has its own numbers and a turned disk (`RootsFree`); an inherited child reads the
sublist of the entries inside of its window, which are iid uniform there given the board (thinning: `P841`, `SharedListLaw` method; `P660Law`). The entries
outside of a window in `M.marks` are extra independent uniforms, therefore `Q` lives on a larger space. Nodes: the conditional law clause of `IsFan` determines
the law of all nodes (`P908Agree`, `P908Joint`, `P660Law`). Tools for iid sublists and piece laws: `P910Law`, `P910LawStep`. Measurable windows: `P908.rankM`,
`P908.childM` (`P908Read`). Only limit objects occur. -/
def Gap2 : Prop := RootsFree → FanJumpSizes → LimitBranch

/-- The proof of `P842`/`P955`/`P956`/`P958` with a finer record: besides split, word, source number and the swallowing disk also the VALUES of all entries which no
inherited child keeps. `P842.childTapes` replaces only eligible slots of an inherited child, with jitter from the auxiliary tapes, so it does not see these values.
Refine the tags of `P956` (kept by the inherited child `i`, or value shown) and repeat `P956Core`, `P956Fibre`, `P956Global`; fresh keys from `P842.RawFactorization`
(`P955`), fillings from `P657.FillingFactorization`, words from `S48.WordGivenNumbers`; `sizeAt q.1 i` is `P657.perimeterAt`. Only finite objects
occur. -/
def Gap3 : Prop := FiniteBranch

/-- From the induction hypothesis: for each pair `c` = (perimeter, window) take a nearly optimal coupling of `fanLaw c.1` with the fan of `M` which starts with
`ratio c` and write it with one uniform variable (`P191.noise`); template `P488Kernel`. If `δ (c n)` did not go to 0, compare `M.fan (ratio (c n))` with
`M.fan s` on the same noise: `AllCoupled` for `M.fan s` (`Fits` from `StartClose`), `childNear_of_fanNear`, and the last clause of `Master.Good`. The
last clause is deterministic up to a null set: finitely many addresses and entries, equal nodes, near rims with the same birth, origin and rate (`P908.stable`),
no number at the end of a rim (`P908.Typical`). The bad set needs a measurable majorant (`toMeasurable`). -/
def Gap4 : Prop := RootsFree → FanJumpSizes → ChildKernel

/-- Deterministic analysis at ONE root, outside of a null set of the limit. The jump of rank `i` is matched with a step (`Level`, `LateSmall`), and all other
pieces are smaller, so it has rank `i` in `pick` (`P910Sort`, `P910Trace`, `P910.bySize_spec`). Windows: `P799.windows` counts what is left of the start window on
the two sides (`P799Final`, `P657.WindowGeometry`), its limit is `Rim.pass`; a rim is empty or not on both sides because the limit inequality is strict
(`P908Good`, `P908Landing`). Entries: numbers converge, no number is an end of a rim, every eligible entry except the target lands in a
jump (`P908Landing`), equal births from `CallerExplores`/`P656`. -/
def Gap5 : Prop := CallerExplores → RootsFree → FanJumpSizes → RootMatching

/-- Pure measure theory. Keep the joint law of the rich records of all roots and of the limit root. Draw `ν i` with `M.law` and uniforms `U n i`; give the detached disk
of rank `i` in the disk `n` the input `H c (ν i, U n i)`, `c` = its perimeter and window, and all others fresh inputs. By `FiniteBranch` and `LimitBranch` the pairs
(record, children) have the right laws, so roots and tapes are drawn back by regular conditional laws (`P191.noise`, templates `P488Recon`, `P488Laws`; good
seeds `P842.tapes_good`, `P842.raw_law`). The errors `δ` go to 0 by `RootMatch.step` and dominated convergence; Borel–Cantelli along a subsequence
(`P187.borel_cantelli`), then the last clause of `Kernels` with Fubini. Drop finitely many `n` to have `Fit`. -/
def Gap6 : Prop := FiniteBranch → LimitBranch → ChildKernel → LinkedCoupling

/-- Read the numbers one level deeper. Finite side: `P957.Gap3_of` (seed match of the explicit children) and `P843` (replay) carry the caller at `b` of the child over to
the address `i : b`; sign and direction of `[i]` are those of its step. Limit side: `Sub` gives sizes, births, rims, signs and places at `i : b` from those at `b`.
Root list: free entries from `RootMatch.free`; a kept entry is the `m`-th kept one on both sides (`RootMatch.board`), its slot is that of the child moved
by the height of the step (`JumpNear` in `RootMatch.step`, `P799.bridgeList`). Entries of other children are not on the rim (disjoint slots). Perimeters multiply;
for areas use `areaUnit` at the two perimeters. -/
def Gap7 : Prop := FanBranch → CallerExplores → RootsFree → FanJumpSizes → LinkedNumbers

/-- One node at a time, no recursion. `CallerExplores` gives tape, rerooting, pieces and `trace` (exact caps: `P481.CapSphere_of`, `I01.joinedDisk_spec`; the target
exists because the word is not empty). `PathNearLate` for all `ε`: a jump of the path is a step at the time `l t`, which gives `JumpNear` with `Calm`, hence
`MarkedPreterminal` and `Level` (`P488Jumps`, `P488Paths`, `P488Choice`, `P488Ends`). `LateSmall`: a large piece before the cutoff makes a large increment (`Calm`), after
it the side sum is small. `Ranked`: matched pieces have distinct limit sizes and all others are small (`P910Sort`, `P910Trace`, `P910.bySize_spec`). Regularity
of all shifted disks: `P660.node_law` with the product clause of `IsDiskTree`, `P910.FanRegular_of`. -/
def Gap8 : Prop := CallerExplores → FanJumpSizes → LevelsFromNumbers

theorem Gap3_plan (h1 : CriticalFK.P909.Gap1) (h2 : CriticalFK.P909.Gap2) (h3 : CriticalFK.P909.Gap3) (h4 : CriticalFK.P909.Gap4)
    (h5 : CriticalFK.P909.Gap5) (h6 : CriticalFK.P909.Gap6) (h7 : CriticalFK.P909.Gap7) (h8 : CriticalFK.P909.Gap8) : CriticalFK.P658.Gap3 := by
  intro hBranch _ hJumps hCaller hRoots _ _ hRoot _ Ω _ _ T d hd Z _ _ Φ hΦ k w hw
  obtain ⟨M, hM⟩ := h1 hRoots hJumps Ω T hΦ.1 hΦ.2.1
  have hK : Kernels d M := h4 hRoots hJumps Ω T d hd M hM
  -- the root, then the children
  obtain ⟨r, hr, Q, hQ, q1⟩ := hRoot Ω Z T Φ hΦ k w hw
  have hw1 := P910.approaches_sub hw hr
  have q2 := h5 hCaller hRoots hJumps Ω Z T Φ hΦ _ _ hw1 Q hQ q1
  obtain ⟨r', hr', Q', hQ', q3⟩ := h6 h3 (h2 hRoots hJumps) (h4 hRoots hJumps) Ω Z T Φ hΦ d M hM hK _ _ hw1 Q hQ q2
  have hw2 := P910.approaches_sub hw1 hr'
  have q4 := h7 hBranch hCaller hRoots hJumps Ω Z T Φ hΦ d M hM _ _ hw2 Q' hQ' q3
  -- no rings and no pinches along a subsequence
  obtain ⟨s, hs, q5⟩ := calm_sub hBranch hΦ (d + 1) hw2 (P910.joint_of hQ') (q4.mono fun _ h => h.1)
  have hw3 := P910.approaches_sub hw2 hs
  have hQ3 := sequenceLaw_sub hQ' s
  have := hQ'.1
  have q6 : ∀ᵐ z ∂Q'.map (reindex s), (NumberConvergence Φ z.1 ((w ∘ r) ∘ r' ∘ s) z.2 (d + 1) ∧ ∀ a : List ℕ, a.length < d + 1 → Calm z.1 ((w ∘ r) ∘ r' ∘ s) a) ∧
      ∀ a : List ℕ, a.length = d + 1 → AreaConvergence Φ z.1 ((w ∘ r) ∘ r' ∘ s) z.2 a ∧ Unpinched z.1 ((w ∘ r) ∘ r' ∘ s) a := by
    refine P192.ae_map_push (measurable_reindex s) ?_
    filter_upwards [q4, q5] with z z1 z2
    exact ⟨⟨P910.numberConvergence_sub z1.1 hs, z2.1⟩, fun a ha => ⟨P910.areaConvergence_sub (z1.2 a ha) hs, z2.2 a ha.le⟩⟩
  have q7 := h8 hCaller hJumps Ω Z T Φ hΦ d _ _ hw3 _ hQ3 (q6.mono fun _ h => h.1)
  refine ⟨r ∘ r' ∘ s, hr.comp (hr'.comp hs), Q'.map (reindex s), hQ3, ?_⟩
  have hreg : ∀ᵐ z ∂Q'.map (reindex s), Regular Φ z.2 := by
    have h := P910.FanRegular_of Ω Z T Φ hΦ
    rw [← hQ3.2.2] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hper : ∀ᵐ z ∂Q'.map (reindex s), ∀ n, (z.1 n).1.1 = k (r (r' (s n))) := ae_all_iff.2 fun n => by
    have h := fanLaw_perimeter (k (r (r' (s n))))
    have e := hQ3.2.1 n
    simp only [Function.comp_apply] at e
    rw [← e] at h
    exact ae_of_ae_map (Measurable.aemeasurable (by fun_prop)) h
  filter_upwards [q6, q7, hreg, hper] with z z1 z2 z3 z4
  have h0 : Tendsto (fun n => (z.1 n).1.1) atTop atTop := by simp only [z4]; exact hw3.1
  exact ⟨h0, z1.1.1, fun a ha => ⟨(z1.2 a ha).1,
    frames_of (P482.UnpinchedFrame_of P481.CapSphere_of) h0 z1.1.1 z3 ha.le (z1.2 a ha).2⟩, z2⟩

end CriticalFK.P909
#print axioms CriticalFK.P909.Gap3_plan
