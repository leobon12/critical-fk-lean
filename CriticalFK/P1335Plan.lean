import CriticalFK.P1335Final
import CriticalFK.P1335Central

/-! P1335: the plan for `P881.Gap2` (no integer relation between the discrepancies of the slices alone).

Proved here (files `P1335*.lean`): a chart coordinate `e` is a difference of two readings of one ring (`P1335Slice`, `P1335Read`). If a neutral mark has a
nonzero coefficient, moving only this mark shows that the relation holds on a null set (`P1335Mark`, `P1335Case`; uses gap 1). Otherwise the marks
cancel and a relation between whole rings is left (`P1335Algebra`, `P1335Chart`), which are distinct long loops of the sphere (`P1335Loops`; gap 3). Cut
the sphere at the deepest of them and redraw what is behind it: its perimeter there is determined by the front, which costs a factor of the order
`P^(-1/2)` (`P1335Swap`, `P1335Count`, `P1335Mean`, `P1335Pick`, `P1335Rare`; gaps 2, 4, 5, 6). The marked loop alone: `P1335Central`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

/-- Prefix discrepancies of rings take no level often (`Thin`, file `P1335Defs`).
Idea: as `P1311.SliceEstimate_of` (files `P1311Strand`, `P1311Slices`, `P1311Central`, `P1311Words`, `P1311Count`, `P1311Estimate`), with "a level is taken
at least `ε P` times" in place of "a slice is unbalanced by `ε P`". Localize to area at most `R P^2/log^2 P` and marked perimeters at most `R P` by
`P1361.Gap1_of` (`P1177.Gap1`); then a union over all loops, all starts and all levels by `P191.cut_intensity`: a uniform ring word of length `n` takes one level at
least `ε P` times with probability at most polynomial times `exp (-c ε^2 P^2 / n)`, and `P^2 / n ≥ log^2 P / R`. For free words this is the tail of a local
time: the returns to a level are independent, and a return needs more than `s` steps with probability at least `c / sqrt s`; pass to words with given
numbers of letters by counting words, as in `P1311.bad_count` and `P1311.kernel_bad`. The rings of the callers are strands of loops (`P1311.face_strand`, `ring_strand`); reading backwards sends level
sets to level sets. Normalization `P1311.mass_lower`, weights `P1311.weight_bound`. -/
def Gap1 : Prop := ∀ ε : ℝ, 0 < ε → Tendsto (fun P : ℝ => pairLaw P {x | ¬ Thin (ε * P) x}) atTop (𝓝 0)

/-- The loops form a tree seen from the marked loop (`Sep x A B`: `A` separates `B` from it, file `P1335Tree`), and every triangle lies on one loop.
Idea: by the cut (`P660.ring_law`, first clause, with `P84` or `P85.selected_exists`) the graph `sideGraph x L` has exactly two components and every edge crossed
by `L` joins them; write `near L` for the one of the marked loop and `far L` for the other. A loop `B` different from `A` lies in one component of `sideGraph x A`.
If `A` separates `B`, no edge crossed by `B` meets `near A`, so `near A` is connected without crossing `B` and `far B` is contained in `far A`: transitivity and
asymmetry. If `A` and `B` both separate `D` and neither separates the other, then `far A` is connected without crossing `B` and touches `A`, which lies in
`near B`; so `far A` and `far B` are disjoint, but both contain `D`. The last clause counts flags: `4 (x.1+1)` flags, two on each triangle (`S03.seam` is an
involution without fixed points, `P70Flags`), and a loop with `b` blue and `r` red triangles has `2 (b+r)` flags. Pure graph theory. -/
def Gap2 : Prop := ∀ x : PalmSample,
  (∀ A B D, Sep x A B → Sep x B D → Sep x A D) ∧ (∀ A B, Sep x A B → ¬ Sep x B A) ∧
  (∀ A B D, Sep x A D → Sep x B D → A = B ∨ Sep x A B ∨ Sep x B A) ∧ ∑ L, size x L = 2 * (x.1 + 1)

/-- The ring of a face step number `i` of the caller at the address `a` is a loop `φ a i`; its two perimeters are the numbers of outer and inner bases, up to
the exchange of colors; at most `a.length` loops separate it from the marked loop; two steps with one loop belong to one disk.
Idea: `P1118.caller_of_trace`, `P1118.mosaicCaller_fit`, `P1311.face_strand` give the strand of the ring, hence its loop and its perimeters (as in `P1177.Gap2`).
Depth by induction on the address: a bridge child lies in the disk of its parent and no new loop separates it, the child of a face step lies behind one new
loop, and all steps of one caller expose loops which touch the part of the disk joined to its boundary. Equal loops: disks of different callers are nested or
disjoint, and a child does not contain the ring which cut it off; use `P1343.ring_clash`, `P1343.central_clash` (`P1343Ring`, `P1343Keep`), `P656`,
`P874.central_split`. -/
def Gap3 : Prop := ∀ x : PalmSample, x.2.2.2 = false → ∃ φ : S12.Address → ℕ → Loop x,
  (∀ a i e side runs, (mosaicTrace x a)[i]? = some e → e.step = .face side runs →
    φ a i ≠ center x ∧ depth x (φ a i) ≤ a.length ∧
      ((blue x (φ a i) = runs.length ∧ red x (φ a i) = runs.sum) ∨ (blue x (φ a i) = runs.sum ∧ red x (φ a i) = runs.length))) ∧
  ∀ a i e side runs a' i' e' side' runs', (mosaicTrace x a)[i]? = some e → e.step = .face side runs →
    (mosaicTrace x a')[i']? = some e' → e'.step = .face side' runs' → φ a i = φ a' i' →
      (a = a' → i = i') ∧ ∃ c c', mosaicCaller x a = some c ∧ mosaicCaller x a' = some c' ∧ c.disk.key = c'.disk.key

/-- The cut at a loop `L` other than the marked one (`Cut`, file `P1335Tree`): every flag of `L` with bit `false` gives exactly one code (the disk in front with the dart
of the marked flag, perimeter and volume behind), and everything which `nearRead` reads is a function of the disk in front and this dart.
Idea: existence and uniqueness from the first clause of `P660.ring_law` and `P85.selected_exists`, `P85.selected_spec`, `S48.cutDarts_of_ringCut`; the identification
`e` is unique because the two permutations act transitively. Through `e` a path in `sideGraph x A` for a loop `A` of the front disk is a path in the front disk:
a detour behind `L` starts and ends at the boundary of that disk, which is connected by uncrossed edges. So components, perimeters and ancestors in front are
those of the disk alone; a loop in front which is no ancestor of `L` has nothing behind `L` behind it. The bit is the color of the start of a dart, and the
colors of a disk are given by its boundary. Behind: every triangle of the other disk lies on one loop, so the volume is the sum of the sizes. It is
independent of the measure. -/
def Gap4 : Prop :=
  (∀ (x : PalmSample) (L : Loop x), L ≠ center x →
    (Finset.univ.filter fun s => loopAt x s = L ∧ s.2 = false).card = size x L ∧
    ∀ s, loopAt x s = L → s.2 = false → ∃! t : Code × ℕ × ℕ, Cut x L s t.1 t.2.1 t.2.2) ∧
  ∃ Θ : Code → Bool × Reading, ∀ (x : PalmSample) (L : Loop x) s c l v, Cut x L s c l v →
    (x.2.2.2, nearRead x L) = Θ c ∧ near x L = c.2.1 ∧ far x L = l ∧ vol x L = v

/-- The mean number of cuts with a given code in front, and perimeter `l` and volume `v` behind, is a product.
Idea: `palmSource` sums over the number `n = x.1+1` of edges and counts the marked flag. For fixed `n` sum over the marked flag first: the cut `(w,D,E)` at a start of `L`
and a crossed dart of the front disk name exactly one marked flag. Then `P191.cut_intensity P660.ring_law` (or `P191.marked_cut_law`) gives
`ringPrefactor n k l` times uniform word times two critical disks with `vol D + vol E = 2 n - k - l`. The factor `normalizedZ n / (4 n)` cancels the part of
`S03.ringPrefactor` which depends on `n` (compare `P659.prefactor_cancel`), and `P659.unique_volume` removes the constraint when one sums over `n`. For the red
side in front exchange the colors (`S03.ringKernel` is symmetric). `B c` is `f k` times the critical weight of the front disk, or zero if its dart is not
crossed. Model: `P659.weighted_readCode` (`P659Law`). -/
def Gap5 : Prop := ∃ B : Code → ℝ≥0∞, ∀ (c : Code) (l v : ℕ),
  ∫⁻ x, ENNReal.ofReal (S03.normalizedZ (x.1 + 1) / (4 * (x.1 + 1))) *
    ∑ L ∈ Finset.univ.filter (fun L => L ≠ center x),
      ((Finset.univ.filter fun s => Cut x L s c l v).card : ℝ≥0∞) / (size x L : ℝ≥0∞) ∂palmSource =
    B c * farMass c.2.1 l {(v : ℤ)}

/-- Real analysis of the weight behind a ring, uniformly in the perimeter `k` in front between `δ P` and `P/δ`: a fixed good set of volumes has mass which
dominates every single perimeter `l`, and dominates small volumes.
Idea: `ringWeight k l = ringKernel k l * f l / (k+l)`. `P1335.kernel_le` (`P1335Kernel`) bounds each atom of the kernel by `1/sqrt (k+l+1)`; its total mass is 2 and
`S03.U3_ringConcentration` puts it on `|l-k| ≤ k^(3/4)`. There `f l` and `k+l` are comparable with their values at `k`, uniformly for `l` between `δ P` and `P/δ`
(`P494.disk_bounds`, `P1311.f_lower`, `P1335.kernel_le`). Volumes: `P484.volume_limit` (the scaled volume law converges, the limit has no atom at 0) gives `v₀`,
`R₁` with mass at least 1/2 in between, and `v` with small mass below, for all large `l`; `S03.v l` is comparable with `log^2 P/P^2`. -/
def Gap6 : Prop := ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ v₀ R₁ : ℝ, 0 < v₀ ∧ ∀ η : ℝ, 0 < η → ∃ v : ℝ, 0 < v ∧
  ∀ᶠ P : ℝ in atTop, ∀ k : ℕ, δ * P ≤ k → (k : ℝ) ≤ P / δ →
    (∀ l : ℕ, δ * P ≤ l → (l : ℝ) ≤ P / δ → ringWeight k l ≤ ENNReal.ofReal η *
      ∑ l ∈ Finset.range (⌊2 * P / δ⌋₊ + 1), farMass k l {j | v₀ * unit P ≤ j ∧ (j : ℝ) ≤ R₁ * unit P}) ∧
    ∑ l ∈ (Finset.range (⌊P / δ⌋₊ + 1)).filter (fun l => δ * P ≤ (l : ℕ)), farMass k l {j | (j : ℝ) < v * unit P} ≤ ENNReal.ofReal η *
      ∑ l ∈ Finset.range (⌊2 * P / δ⌋₊ + 1), farMass k l {j | v₀ * unit P ≤ j ∧ (j : ℝ) ≤ R₁ * unit P}

theorem Gap2_plan (h1 : CriticalFK.P1335.Gap1) (h2 : CriticalFK.P1335.Gap2) (h3 : CriticalFK.P1335.Gap3) (h4 : CriticalFK.P1335.Gap4)
    (h5 : CriticalFK.P1335.Gap5) (h6 : CriticalFK.P1335.Gap6) : CriticalFK.P881.Gap2 :=
  gap2_of_facts h1 h2 h3 h4 h5 h6 Central_of

end CriticalFK.P1335
