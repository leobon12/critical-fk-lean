import CriticalFK.P766JStops
import CriticalFK.P766JContin
import CriticalFK.P470Dil

/-! Copy of `P470Plan` for the path `jumpReadout` (P766).
P470: the plan. `S44.Q14_times` and `S44.Q14_pass` from eight independent pieces.

Everything lives on the sample space `sL z` (`P470Typ`): `w = (marked disk, field)`, with the exploration `ex w`, its lengths `Ln w`. `Typ z`: the split
`z` is typical (law of the lengths, independent jump disks); almost every split is (`Hyp.typ`). A letter `(a, r)` is the first passage `hit a r` of the
side `a` below the fraction `r` of its start; a word is a list of letters, `wt w` the iterated passage (`P470Path`). At a letter the target is
separated from the point with the split `cutT a r z`, and the remaining disk is a disk which the exploration towards this other point cuts off
(`P470Views`, `P470Sep`, `P470Mirror`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S05 S07 S11 S44
open P104 (cn ctest GoodD jInt)
open F04 (positiveQuadrant)

/-- THE LAW AT ONE PASSAGE. The remaining disk of the view `z` at `e = hit a r` is the disk of the jump `(e, !a)` of the view `z' = cutT a r z`.
Proof: `ae_double` (P470Contin) gives almost surely on `Pw (total z)` a pair of views `Dbl z z' ω`; `Dbl.at`, `Dbl.sep` (P470Contin, P470Mirror) give `e` in
both views, `SepAt` (the path of `z` up to `e` is `mir a (r*z_a) e` of the path of `z'`; the jump of `z'` at `e` on the side `!a` has the size of the
remaining perimeter), `Pair.post_pay` and `Pair.pay_lt` (P470Sep) turn the left side into payloads of the view `z'`: picks `Fin.snoc (p (mirror)) (e, !a)`,
last test `rootTest Φ (first length / total)`. Then `full_last` (P470Full) for `Typ z'` (its `hgood` from `rootG_of`, `rootTest_cont`, P470Root, and
`P470Corr` line 118 for the norm of the root), `K_test` (P470Root), and back with `Tst.swap` (P470Test) at `z`. Put into the weight the Borel set
of paths on which the picks are injective and jumps (`Jmp`), so that the hypothesis `hj` of `full_last` holds for every path. Integrals pass between
`sL z` and `Pw (total z)` by `inp_law` (P470Views). -/
def Gap1 : Prop := ∀ (_ : Hyp) (z : ℝ × ℝ) (a : Bool) (r : ℝ), 0 < r → r < 1 → Typ z → Typ (cutT a r z) → StrictLaw z (hit a r)

/-- LIMITS FROM THE RIGHT. From the laws at countably many times `σ k` to the law at `T`, if almost surely some `σ k` lies in each `(T, T + ε)`.
Proof: for `N` let `m_N` be the least `σ k > T` with `k < N`, and `k_N` the first index which attains it. The event `{k_N = k}` and, on it, the
weight and the picks of an open test at `T` are seen by the path up to `σ k` (if `σ j v > s` then `σ j v' > s`, by `StableC` from `v'`); replace the
picks by a constant off this event so that `Tst.Closed` holds, and put `(v.val (σ k)) ∈ positiveQuadrant` into the weight. Apply `StrictLaw z (σ k)`,
sum over `k < N`, let `N → ∞`: `post_right` (P470Test) on the left, `jInt_cont` (P470Law) and right continuity of the path on the right, dominated by
`post_bd`, `jInt_bd` (P470Test); measurability `Hyp.aem_post`, `Tst.aemW`, `measurable_jInt` (P470Test), `P104.measurable_eval`. -/
def Gap2 : Prop := ∀ (_ : Hyp) (z : ℝ × ℝ), Typ z → ∀ T : LengthPath → ℝ≥0∞, Measurable T → StableO T → ∀ σ : ℕ → LengthPath → ℝ≥0∞,
  (∀ k, Measurable (σ k)) → (∀ k, StableC (σ k)) → (∀ k, StrictLaw z (σ k)) →
  (∀ᵐ w ∂sL z, ∀ t : ℝ≥0, T (Ln w) = t → (Ln w).val t ∈ positiveQuadrant → ∀ ε : ℝ≥0, 0 < ε → ∃ k, (t : ℝ≥0∞) < σ k (Ln w) ∧ σ k (Ln w) < t + ε) →
  UptoLaw z T

/-- THE FRESH FIELD. Given the path up to the passage and the remaining disk, under any weight which sees the path and the jump disks up to the
passage, the field in the remaining disk is a fresh field. Proof: in the view `z' = cutT a r z` the remaining disk is the `n`-th cut disk, `n` the cut at
the time `e` on the side `!a` (unique: `RawOK.uniq`), and no loop (`NCut`); `Hyp.fresh_law` (P470Fresh) for `z'` says that its field `kF n` is
independent of the pair (marked disk, exploration) of the view `z'` with the law `levelLaw 0`. The path up to `e` (`Dbl.sep`: `mir`), the weight
(`Pair.pay_lt` before `e`, `Pair.pay_at` at `e`; at `e` only the side `a` jumps, `SepAt.jumpA`) and the remaining disk (`Dbl.at` in P470Contin; `xN`, `yN` and
`Hyp.marks_meas` in P470Child) are functions of this pair. Test on rectangles, sum over `n`; measurability in the pair by `aem_map_of` (P470An: `f ∘ X` a.e.
measurable implies `f` a.e. measurable for the image law, all spaces standard Borel, `sep_path` for the paths). First `ae_double` (P470Contin). About 350
lines. -/
def Gap3 : Prop := ∀ (_ : Hyp) (z : ℝ × ℝ) (a : Bool) (r : ℝ), 0 < r → r < 1 → Typ z → Typ (cutT a r z) → Fresh z a r

/-- AUTOMORPHISMS. A marked disk `d` and the model disk with the same canonical field and the same split differ by an automorphism `A` of the disk
(proof of `rep`, P470Law: `P104.canon_moved`, `H.rim.cov`, labels by `P601.label_covariance`); with the field `k` moved by the same `A` the readouts agree.
Proof: `P231.cov_of_marks`, `P231.chord_dil` (P231Dil): the chord field of the moved pair is `dil ρ` of the old one; `P231.similar_of_scale` (P231AllScale):
the explorations are scaled copies, as `FOK.scale` holds for almost every `k` (`Hyp.trans`: the chord field has the law `zeroLaw`, `Hyp.fok` in P470Base);
hence a link `Par (autMap A) (· / ρ²) d d' g g' 0 ⊤ ⊤` (P470Par; compare `P470LinkB` and the facts on `P100.Cov` in `P100*.lean`, `P230.Shifted`), and then
`RawOK.link` (P470Raw), `raw_same` (P470Lens), `raw_payload`, `raw_post` (P470Read) with `base 0 = 0`. The model disk is fine by `P158.fine_pulled`. About 350
lines. -/
def Gap4 : Prop := ∀ _ : Hyp, Mobius

/-- THE MARKOV PROPERTY AT A PASSAGE, from its three ingredients (these are hypotheses here). With `X = ((fr, cS), cK)` and `Q` the weighted law:
by `Contin` the left side is `∫ Ψ(X) dQ`, `Ψ(p, S, k) = Υ p (rd0 (value of p at e) S (gE (S, k)))`; by `Fresh` it is `∫ (∫ Ψ(p, S, k) dk) dQ`; by `Mobius` the
inner integral is `h(p, cn 2 S)`, `h(p, c) = ∫ Ψ(p, model 2 (c, value), k) dk` (`levelLaw 0` is invariant under automorphisms: `IGBlueprint.Lib.N79_2.
map_pullAdd_gffLaw`; `RawOK` for almost every `k` from `Contin` through `ae_map_of`, P470An). `UptoLaw` with the weights `θ · 1_C(fr)` says that the law of
`(fr, cn 2 cS)` under `Q` is that of `(fr, cn 2 d)`, `d` with the law `J 2 (value)` (`post_ctest`, `ctest_cn` in P470Read; bounded continuous tests determine
finite laws, as in `all_tests`, P470Kern). For these `d` go back with `Mobius` (`Hyp.ae_smp`, `P104.thet_facts` for `HasSplit`) and `rawLen_good`
(P470Lens). No measurability of `Υ` is needed beyond the two hypotheses: `aem_map_of` (P470An). -/
def Gap5 : Prop := ∀ (_ : Hyp) (z : ℝ × ℝ) (a : Bool) (r : ℝ), Typ z → Finite1 z a r → (∀ᵐ w ∂sL z, Typ (vE a r w)) → Contin z a r → Fresh z a r →
  Mobius → UptoLaw z (hit a r) → Markov z a r

/-- ONE MORE LETTER. From the Markov property at the first letter and the law at the word `w` from the split at the passage to the law at `(a, r) : w`.
Proof: sum over `κ: Fin n → Option ℕ`, `κ i = some m`: the pick `i` is the `m`-th jump of the path up to the passage (an enumeration of the jumps:
`S07.jumpEnumeration`, `P142.isJumpEnumeration`), `κ i = none`: the pick is after the passage. For fixed `κ` the first picks go into the test of
`Markov` (a function of the frozen path), the rest is `Υ (frozen path) (rd ..)`: weight and picks of `glueL (frozen path) e v'` (P470Path), payloads and the
post value at `wt w v'` from `rd`. After `Markov` use for almost every frozen path the law `StrictLaw (vE ..) (wt w)` for this inner test (reindex the
picks with `κ i = none` by some `Fin m`), which changes the post value to `jInt`, then `Markov` backwards. `wt_cons`, `wt_closed`, `glue_shift`,
`measurable_glueL` in P470Path, `measurable_glue` in P470Mirror. The second claim: `n = 0`, `Υ` the indicator of `wt w = ⊤`. -/
def Gap6 : Prop := ∀ (_ : Hyp) (z : ℝ × ℝ) (a : Bool) (r : Frac) (w : P470.Word), w ≠ [] → Typ z → Finite1 z a (r.1 : ℝ) → Markov z a (r.1 : ℝ) →
  (∀ᵐ x ∂sL z, Typ (vE a (r.1 : ℝ) x) ∧ StrictLaw (vE a (r.1 : ℝ) x) (wt w) ∧ ∀ᵐ y ∂sL (vE a (r.1 : ℝ) x), wt w (Ln y) < ⊤) →
  StrictLaw z (wt ((a, r) :: w)) ∧ ∀ᵐ x ∂sL z, wt ((a, r) :: w) (Ln x) < ⊤

/-- THE TRANSFER to the statement (`P470Stops.Transfer`). From the law at a time `T` of the path (tests `ctest`, disks of the jumps on both sides) to
`S05.MarkedFactorizationOn` on `cutLaw z` for every time `τ` of the exploration which is almost surely `T`. Proof: `cutLaw z` is the image of `sL z` under
`S44.signedSample 0` (`Hyp.trans`, third clause; `P104.setLIntegral_map_ae`); the event and the picks are Borel functions of `(τ, stopped path)`
(Doob–Dynkin, `Measurable.exists_eq_measurable_comp` or by hand from `comap`), so they give a `Tst` which is open at `T`; put the conditions of `Tst.Ok` into its
weight; `Tst.swap` (P470Test) gives the kernels of the jumps; `all_tests` (P470Kern) passes from `ctest` to all invariant tests, with `rep` (P470Law)
for the remaining disk (its lengths are `splitAt`: `lengths_val`, P470Vals). The model is `P104Main` for `γ < 2`. -/
def Gap7 : Prop := Transfer

/-- DENSITY of the words, for every regular path (`POK`, P470Ae: `P143.Regular` and `CornerRegular`), if all passages happen. (1) Just after the passage
`e` of the side `a` the side goes below its value at `e` (`P143.Regular.own`: `e` is a jump of this side and `¬ FwdAt`), say at `x < e + ε`; a fraction `r'`
with `r' z_a` between the values at `x` and `e` has its passage in `(e, x]`. (2) Suppose that no word has its time in `(t, t + ε)`, and let `s ≤ t` be the
supremum of the times of words which are `≤ t` (`[]` has the time 0). If `s` is the time of a word, then no side is below its value at `s` on `(s, t + ε)`,
otherwise one more letter (a rational fraction) gives a word with its time in between; so both sides have `FwdAt` at `s`, against `P143.Regular.common`.
If `s` is not attained, the same argument from words with times increasing to `s` gives both sides `FwdAt` at `s` with the left limits, again against
`common`. Needed: `wt (w ++ [l])`, `hit_eq`, `IsHit` (P470Path), `P143.Val`, `P143.Loc` (P143Dips). -/
def Gap8 : Prop := ∀ (z : ℝ × ℝ) (v : CornerPath), z ∈ positiveQuadrant → POK z v →
  ((∀ (a : Bool) (r : Frac), hit a (r.1 : ℝ) v.2 < ⊤) → ∀ (a : Bool) (r : Frac) (e : ℝ≥0), hit a (r.1 : ℝ) v.2 = e → (e : ℝ≥0∞) < v.1 →
    ∀ ε : ℝ≥0, 0 < ε → ∃ r' : Frac, (e : ℝ≥0∞) < hit a (r'.1 : ℝ) v.2 ∧ hit a (r'.1 : ℝ) v.2 < e + ε) ∧
  ((∀ w : P470.Word, wt w v.2 < ⊤) → ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → ∀ ε : ℝ≥0, 0 < ε → ∃ w : P470.Word, (t : ℝ≥0∞) < wt w v.2 ∧ wt w v.2 < t + ε)

/-! ## The assembly -/

theorem split_ratio {v : ℝ × ℝ} (hv : v ∈ positiveQuadrant) :
    ratio v ∈ Ioo (0 : ℝ) 1 ∧ 0 < total v ∧ v = (total v * ratio v, total v * (1 - ratio v)) := by
  have h1 : 0 < v.1 := hv.1
  have h2 : 0 < v.2 := hv.2
  have h3 : 0 < v.1 + v.2 := add_pos h1 h2
  refine ⟨⟨div_pos h1 h3, (div_lt_one h3).2 (by linarith)⟩, h3, Prod.ext ?_ ?_⟩
  · show v.1 = (v.1 + v.2) * (v.1 / (v.1 + v.2)); field_simp
  · show v.2 = (v.1 + v.2) * (1 - v.1 / (v.1 + v.2)); field_simp; ring

theorem cutT_ratio (a : Bool) (r : ℝ) (s u : ℝ) : cutT a r (s * u, s * (1 - u)) =
    if a then (s * (1 - (1 - r) * (1 - u)), s * (1 - (1 - (1 - r) * (1 - u)))) else (s * ((1 - r) * u), s * (1 - (1 - r) * u)) := by
  cases a
  · show ((1 - r) * (s * u), s * (1 - u) + r * (s * u)) = _
    simp only [Bool.false_eq_true, ite_false]
    exact Prod.ext (by ring) (by ring)
  · show (s * u + r * (s * (1 - u)), (1 - r) * (s * (1 - u))) = _
    simp only [ite_true]
    exact Prod.ext (by ring) (by ring)

/-- The class of ratios on which all words are used. -/
structure Cls (B : Set ℝ) : Prop where
  typ : ∀ u ∈ Ioo (0 : ℝ) 1, u ∉ B → ∀ s : ℝ, 0 < s → Typ (s * u, s * (1 - u))
  avoid : ∀ u ∈ Ioo (0 : ℝ) 1, u ∉ B → Avoid B u

theorem Cls.cut {B : Set ℝ} (C : Cls B) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hn : u ∉ B) {s : ℝ} (hs : 0 < s) (a : Bool) (r : Frac) :
    Typ (cutT a (r.1 : ℝ) (s * u, s * (1 - u))) := by
  have h0 : (0 : ℝ) < r.1 := by exact_mod_cast r.2.1
  have h1 : (r.1 : ℝ) < 1 := by exact_mod_cast r.2.2
  rw [cutT_ratio]
  cases a
  · simp only [Bool.false_eq_true, ite_false]
    refine C.typ _ ⟨mul_pos (by linarith) hu.1, ?_⟩ ((C.avoid u hu hn).left r) s hs
    nlinarith [hu.1, hu.2]
  · simp only [ite_true]
    refine C.typ _ ⟨?_, ?_⟩ ((C.avoid u hu hn).right r) s hs
    · nlinarith [hu.1, hu.2]
    · nlinarith [hu.1, hu.2, mul_pos (sub_pos.2 h1) (sub_pos.2 hu.2)]

theorem frac_pos (r : Frac) : (0 : ℝ) < r.1 ∧ (r.1 : ℝ) < 1 := ⟨by exact_mod_cast r.2.1, by exact_mod_cast r.2.2⟩

theorem wt_one (a : Bool) (r : Frac) : wt [(a, r)] = hit a (r.1 : ℝ) := by
  funext v; rw [wt_succ]; exact add_zero _

theorem wt_stable (w : P470.Word) : StableC (wt w) := fun _ _ _ h k => wt_closed w h k

/-- The law at one letter, with the disk at the passage itself. -/
theorem upto_letter (H : Hyp) (g1 : Gap1) (g2 : Gap2) (g8 : Gap8) {B : Set ℝ} (C : Cls B) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hn : u ∉ B) {s : ℝ} (hs : 0 < s)
    (a : Bool) (r : Frac) : UptoLaw (s * u, s * (1 - u)) (hit a (r.1 : ℝ)) := by
  have T := C.typ u hu hn s hs
  have hL : ∀ (a : Bool) (r : Frac), Finite1 (s * u, s * (1 - u)) a (r.1 : ℝ) ∧ StrictLaw (s * u, s * (1 - u)) (hit a (r.1 : ℝ)) := fun a r =>
    ⟨finite_of H _ a _ (frac_pos r).1 (frac_pos r).2 T (C.cut hu hn hs a r), g1 H _ a _ (frac_pos r).1 (frac_pos r).2 T (C.cut hu hn hs a r)⟩
  have hst : ∀ (a : Bool) (r : Frac), StableC (hit a (r.1 : ℝ)) := fun a r => by rw [← wt_one]; exact wt_stable _
  have : Nonempty Frac := ⟨r⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat Frac
  refine g2 H _ T _ (measurable_hit a _) (hst a r).open (fun k => hit a ((f k).1 : ℝ)) (fun k => measurable_hit a _) (fun k => hst a _) (fun k => (hL a _).2) ?_
  have h1 : ∀ᵐ w ∂sL (s * u, s * (1 - u)), ∀ (a : Bool) (r : Frac), hit a (r.1 : ℝ) (Ln w) < ⊤ := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun r => (hL a r).1.mono fun w ⟨e, h, _⟩ => ?_
    rw [h]; exact ENNReal.coe_lt_top
  filter_upwards [H.ae_smp T, h1, (hL a r).1] with w S k ⟨e, h2, h3, h4⟩ t ht hp ε hε
  obtain rfl : e = t := ENNReal.coe_injective (h2.symm.trans ht)
  obtain ⟨r', h5, h6⟩ := (g8 _ _ T.pos S.pok).1 k a r e h2 h3 ε hε
  obtain ⟨j, rfl⟩ := hf r'
  exact ⟨j, h5, h6⟩

/-- Almost surely the split at the passage is again in the class. -/
theorem next_typ {B : Set ℝ} (C : Cls B) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hn : u ∉ B) {s : ℝ} (hs : 0 < s) (H : Hyp) (a : Bool) (r : Frac)
    (hf : Finite1 (s * u, s * (1 - u)) a (r.1 : ℝ)) :
    ∀ᵐ w ∂sL (s * u, s * (1 - u)), ∃ u' ∈ Ioo (0 : ℝ) 1, u' ∉ B ∧ ∃ s' : ℝ, 0 < s' ∧ vE a (r.1 : ℝ) w = (s' * u', s' * (1 - u')) := by
  have T := C.typ u hu hn s hs
  have h1 := (C.avoid u hu hn).hit a r s hs
  rw [← T.path] at h1
  have h2 := ae_of_ae_map (measurable_branchPath.comp_aemeasurable T.meas) h1
  filter_upwards [h2, hf] with w k ⟨e, h3, h4, h5⟩
  have e1 : vE a (r.1 : ℝ) w = (Ln w).val e := by unfold vE eT; rw [h3, ENNReal.toNNReal_coe]
  obtain ⟨m1, m2, m3⟩ := split_ratio h5
  exact ⟨_, m1, k e (hit_eq.1 h3) h4, _, m2, by rw [e1]; exact m3⟩

/-- **The law at all words.** -/
theorem all_words (H : Hyp) (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g8 : Gap8) {B : Set ℝ} (C : Cls B) :
    ∀ w : P470.Word, w ≠ [] → ∀ u ∈ Ioo (0 : ℝ) 1, u ∉ B → ∀ s : ℝ, 0 < s →
      StrictLaw (s * u, s * (1 - u)) (wt w) ∧ ∀ᵐ x ∂sL (s * u, s * (1 - u)), wt w (Ln x) < ⊤
  | [], h, _, _, _, _, _ => absurd rfl h
  | [(a, r)], _, u, hu, hn, s, hs => by
    have h1 := finite_of H _ a _ (frac_pos r).1 (frac_pos r).2 (C.typ u hu hn s hs) (C.cut hu hn hs a r)
    rw [wt_one]
    exact ⟨g1 H _ a _ (frac_pos r).1 (frac_pos r).2 (C.typ u hu hn s hs) (C.cut hu hn hs a r),
      h1.mono fun w ⟨e, h, _⟩ => by rw [h]; exact ENNReal.coe_lt_top⟩
  | (a, r) :: (b :: w), _, u, hu, hn, s, hs => by
    have T := C.typ u hu hn s hs
    have T' := C.cut hu hn hs a r
    have hf := finite_of H _ a _ (frac_pos r).1 (frac_pos r).2 T T'
    have hnx := next_typ C hu hn hs H a r hf
    have hm := g5 H _ a _ T hf (hnx.mono fun x ⟨u', h1, h2, s', h3, h4⟩ => by rw [h4]; exact C.typ u' h1 h2 s' h3)
      (contin_of H _ a _ (frac_pos r).1 (frac_pos r).2 T T') (g3 H _ a _ (frac_pos r).1 (frac_pos r).2 T T') (g4 H) (upto_letter H g1 g2 g8 C hu hn hs a r)
    refine g6 H _ a r (b :: w) (List.cons_ne_nil _ _) T hf hm (hnx.mono fun x ⟨u', h1, h2, s', h3, h4⟩ => ?_)
    rw [h4]
    exact ⟨C.typ u' h1 h2 s' h3, all_words H g1 g2 g3 g4 g5 g6 g8 C (b :: w) (List.cons_ne_nil _ _) u' h1 h2 s' h3⟩

/-- **The law at all times of the path**, for the splits of the class. -/
theorem all_times (H : Hyp) (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g8 : Gap8) {B : Set ℝ} (C : Cls B)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hn : u ∉ B) {s : ℝ} (hs : 0 < s) (τ : LengthPath → ℝ≥0∞) (hτ : Measurable τ) (hO : StableO τ) :
    UptoLaw (s * u, s * (1 - u)) τ := by
  have T := C.typ u hu hn s hs
  have hw := fun w hne => all_words H g1 g2 g3 g4 g5 g6 g8 C w hne u hu hn s hs
  let r₀ : Frac := ⟨1 / 2, by norm_num, by norm_num⟩
  have : Nonempty {w : P470.Word // w ≠ []} := ⟨⟨[(false, r₀)], List.cons_ne_nil _ _⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat {w : P470.Word // w ≠ []}
  refine g2 H _ T τ hτ hO (fun k => wt (f k).1) (fun k => measurable_wt _) (fun k => wt_stable _) (fun k => (hw _ (f k).2).1) ?_
  have h1 : ∀ᵐ x ∂sL (s * u, s * (1 - u)), ∀ w : P470.Word, wt w (Ln x) < ⊤ := by
    refine ae_all_iff.2 fun w => ?_
    by_cases hne : w = []
    · subst hne; exact ae_of_all _ fun x => ENNReal.zero_lt_top
    · exact (hw w hne).2
  filter_upwards [H.ae_smp T, h1] with x S k t _ hp ε hε
  have hlt : (t : ℝ≥0∞) < (branchPath (bR x)).1 := by
    by_contra hc
    have h2 := S.pok.reg.2.2.2.2.2.1 t (not_lt.1 hc)
    change (Ln x).val t = 0 at h2
    rw [h2] at hp; exact lt_irrefl _ hp.1
  obtain ⟨w, h3, h4⟩ := (g8 _ _ T.pos S.pok).2 k t hlt ε hε
  have hne : w ≠ [] := fun h => by rw [h] at h3; exact absurd h3 (not_lt.2 zero_le)
  obtain ⟨j, hj⟩ := hf ⟨w, hne⟩
  refine ⟨j, ?_, ?_⟩
  · show _ < wt (f j).1 _; rw [hj]; exact h3
  · show wt (f j).1 _ < _; rw [hj]; exact h4

theorem Hyp.cls (H : Hyp) : ∃ B : Set ℝ, volume B = 0 ∧ Cls B := by
  obtain ⟨B₀, h0, hB₀⟩ := H.typ
  obtain ⟨B, hsub, -, hB0, hA⟩ := closed_null h0
  exact ⟨B, hB0, fun u hu hn s hs => hB₀ u hu (fun h => hn (hsub h)) s hs, hA⟩

/-- `S44.Q14_times` for the path of the jumps. -/
def JTimes : Prop := ForSplits fun z => MarkedPastLaw (cutLaw z) (cutReadout 2)
/-- `S44.Q14_pass` for the path of the jumps. -/
def JPass : Prop := (∀ a u T, S05.IsLengthStop (passBefore a u T)) ∧
  ForSplits fun z => ∀ a, ∀ᵐ u ∂volume.restrict (Ioo 0 (S05.sideValue z a)),
    S05.MarkedFactorizationOn 2 (cutLaw z) (fun p => (cutReadout 2 p).exploration) (passTime a u) (S05.lengthStopPast (passTime a u))

/-- THE RAW SPLIT AT A TIME: at a stable time of the path the raw split of the remaining disk is almost surely the value of the path. -/
def Gap9 : Prop := ∀ (_ : Hyp) (B : Set ℝ) (_ : Cls B) (u : ℝ), u ∈ Ioo (0 : ℝ) 1 → u ∉ B → ∀ s : ℝ, 0 < s → ∀ T : LengthPath → ℝ≥0∞, Measurable T → StableO T →
  UptoLaw (s * u, s * (1 - u)) T → RawAt (s * u, s * (1 - u)) T

theorem J_times_plan (H : Hyp) (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) (g8 : Gap8) (g9 : Gap9) : JTimes := by
  obtain ⟨B, hB0, C⟩ := H.cls
  intro s hs
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0] with u hn hu
  exact past_law H g7 (C.typ u hu hn s hs) (fun T mT hT => have h := all_times H g1 g2 g3 g4 g5 g6 g8 C hu hn hs T mT hT; ⟨h, g9 H B C u hu hn s hs T mT hT h⟩)

theorem J_pass_plan (H : Hyp) (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) (g8 : Gap8) (g9 : Gap9) : JPass := by
  obtain ⟨B, hB0, C⟩ := H.cls
  refine ⟨pass_stop, fun s hs => ?_⟩
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0] with u hn hu a
  refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_)
  exact pass_law H g7 (C.typ u hu hn s hs) (fun T mT hT => have h := all_times H g1 g2 g3 g4 g5 g6 g8 C hu hn hs T mT hT; ⟨h, g9 H B C u hu hn s hs T mT hT h⟩) a hx.1

end CriticalFK.P766.J
