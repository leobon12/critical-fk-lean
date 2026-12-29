import CriticalFK.P2017Path

/-! P2017. The filter of the good charts near a scale; the recorded integers in units of P along it; how a statement about sequences of charts
becomes a statement about all charts near a typical scale. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2017
open I01 P1402 P1893 P1957 P1986
open P1302 (callers readsTarget)
open P1925 (Good NearAt OneKind)

/-- Number of the scale, marks, sample. -/
abbrev Pt := ℕ × MosaicMarks × PalmSample

variable (c : FiniteChartCode) (bound : ℕ) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) (σ : List (List F14.Side))

def key (z : Pt) : RawChartKey c := keyOf c (P z.1) z.2.1 z.2.2
def scl (z : Pt) : ChartScales := keyScales c (P z.1) (key c P z)
def Adm (z : Pt) : Prop := Good c bound (P z.1) (key c P z) z.2.1 σ z.2.2 ∧ KeyFine c (P z.1) (key c P z) ∧ ok z.1 (key c P z)
/-- Good charts with large numbers and scales near s. -/
def L (s : ChartScales) : Filter Pt := comap Prod.fst atTop ⊓ comap (scl c P) (𝓝 s) ⊓ 𝓟 {z | Adm c bound P ok σ z}

instance (s : ChartScales) : (L c bound P ok σ s).IsCountablyGenerated := by unfold L; infer_instance

variable {c bound P ok σ} {s : ChartScales}

theorem L_fst : Tendsto Prod.fst (L c bound P ok σ s) atTop := tendsto_comap.mono_left (inf_le_left.trans inf_le_left)
theorem L_scl : Tendsto (scl c P) (L c bound P ok σ s) (𝓝 s) := tendsto_comap.mono_left (inf_le_left.trans inf_le_right)
theorem L_adm : ∀ᶠ z in L c bound P ok σ s, Adm c bound P ok σ z := (le_principal_iff.1 inf_le_right : _ ∈ _)

/-- A statement near s in explicit form. -/
theorem L_iff {S : Pt → Prop} : (∀ᶠ z in L c bound P ok σ s, S z) ↔ ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ z : Pt, n₀ ≤ z.1 → scl c P z ∈ V →
    Adm c bound P ok σ z → S z := by
  constructor
  · intro h
    obtain ⟨A, hA, B, hB, h⟩ := mem_inf_principal.1 h |> mem_inf_iff_superset.1
    obtain ⟨A', hA', h1⟩ := mem_comap.1 hA
    obtain ⟨B', hB', h2⟩ := mem_comap.1 hB
    obtain ⟨n₀, h3⟩ := mem_atTop_sets.1 hA'
    obtain ⟨V, h4, h5, h6⟩ := mem_nhds_iff.1 hB'
    exact ⟨V, h5, h6, n₀, fun z g1 g2 g3 => h ⟨h1 (h3 _ g1), h2 (h4 g2)⟩ g3⟩
  · rintro ⟨V, h1, h2, n₀, h⟩
    filter_upwards [L_fst.eventually_ge_atTop n₀, L_scl.eventually (h1.mem_nhds h2), L_adm] with z g1 g2 g3 using h z g1 g2 g3

/-- What holds near s holds near all scales of a neighbourhood. -/
theorem L_open {S : Pt → Prop} (h : ∀ᶠ z in L c bound P ok σ s, S z) : ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ s' ∈ V, ∀ᶠ z in L c bound P ok σ s', S z := by
  obtain ⟨V, h1, h2, h3⟩ := L_iff.1 h
  exact ⟨V, h1, h2, fun s' hs => L_iff.2 ⟨V, h1, hs, h3⟩⟩

theorem near_of {S : Pt → Prop} (h : ∀ᶠ z in L c bound P ok σ s, S z) :
    NearAt c P ok s fun j k => ∀ m x, Good c bound (P j) k m σ x → S (j, m, x) := by
  obtain ⟨V, h1, h2, n₀, h3⟩ := L_iff.1 h
  refine ⟨V, h1, h2, n₀, fun j hj k hk hok hV m x hG => ?_⟩
  have e := hG.key
  subst e
  exact h3 (j, m, x) hj hV ⟨hG, hk, hok⟩

/-- Sequences of charts which avoid countably many statements in turn. -/
theorem seq_ex {l : Filter Pt} [l.IsCountablyGenerated] {G : Set Pt} (hG : G ∈ l) {p : ℕ → Pt → Prop} (h : ∀ n, ∃ᶠ z in l, p n z) :
    ∃ z : ℕ → Pt, Tendsto z atTop l ∧ (∀ n, z n ∈ G) ∧ ∀ n, p n (z n) := by
  obtain ⟨B, hB⟩ := l.exists_antitone_basis
  have h1 : ∀ n, ∃ z, p n z ∧ z ∈ B n ∧ z ∈ G := fun n => ((h n).and_eventually ((show ∀ᶠ z in l, z ∈ B n from hB.mem n).and hG)).exists
  choose z h1 h2 h3 using h1
  exact ⟨z, hB.tendsto h2, h3, h1⟩

/-! ## Integers in units of P -/

variable (c) in
/-- Slices which are counted from inside, coefficients, constant. -/
abbrev Dat := Finset ℕ × (Ix c → ℤ) × ℤ
variable (c P) in
def val (d : Dat c) (z : Pt) : ℤ := ∑ i, d.2.1 i * rawOf c (P z.1) z.2.1 z.2.2 (d.1 : Set ℕ) i + d.2.2
variable (c) in
def form (v : Ix c → ℤ) (s : ChartScales) : ℝ := ∑ i, (v i : ℝ) * lims c s i

/-- No sweep has its least value at its end only. -/
def AllCalm (c : FiniteChartCode) (s : ChartScales) : Prop := ∀ i : Fin c.key.schema.sweeps, ∀ a, Calm s i a

theorem form_cont (h : AllCalm c s) (v : Ix c → ℤ) : ContinuousAt (form c v) s := by
  refine tendsto_finsetSum _ fun i _ => ContinuousAt.mul continuousAt_const ?_
  rcases i with q | ⟨i, a⟩
  · exact (cont_first q).continuousAt
  · exact runMin_cont (h i a)

section lim
variable (hc : c.Separable) (h1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
include h1

theorem min_eq (z : Pt) (i : Fin c.key.schema.sweeps) (a : Fin 2) :
    runMin (scl c P z) i a = (wl (keyWord c (keyOf c (P z.1) z.2.1 z.2.2) i) a : ℝ) / P z.1 := by
  rw [← word_min (h1 _)]
  simp only [scl, key, runMin, pathMin, keyScales, i.2, ite_true]

include hc hP

theorem disc_lim (k : ℕ) : Tendsto (fun z : Pt => (disc c (P z.1) z.2.1 z.2.2 k : ℝ) / P z.1) (L c bound P ok σ s) (𝓝 0) := by
  have h2 : Tendsto (fun z : Pt => P z.1 ^ (-(1/4) : ℝ)) (L c bound P ok σ s) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).comp (hP.comp L_fst)
  refine squeeze_zero_norm' (L_adm.mono fun z hz => ?_) h2
  have hp : 0 < P z.1 := by linarith [h1 z.1]
  have h3 : P z.1 ^ (3/4 : ℝ) / P z.1 = P z.1 ^ (-(1/4) : ℝ) := by rw [← Real.rpow_sub_one hp.ne']; norm_num
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, ← h3]
  refine div_le_div_of_nonneg_right ?_ hp.le
  unfold disc
  split_ifs with h
  · rw [← key_discrepancy hc hz.1.draft.1]; exact hz.2.1.2.1 ⟨k, h⟩
  · simp only [Int.cast_zero, abs_zero]; positivity

theorem raw_lim (h : AllCalm c s) (A : Set ℕ) (i : Ix c) :
    Tendsto (fun z : Pt => (rawOf c (P z.1) z.2.1 z.2.2 A i : ℝ) / P z.1) (L c bound P ok σ s) (𝓝 (lims c s i)) := by
  rcases i with q | ⟨i, a⟩
  · have g1 : Tendsto (fun z : Pt => (corr c (P z.1) z.2.1 z.2.2 A c.key.schema.first[q] : ℝ) / P z.1) (L c bound P ok σ s) (𝓝 0) := by
      cases c.key.schema.first[q] with
      | outer k =>
        by_cases hk : k ∈ A
        · simpa [corr, hk] using disc_lim hc h1 hP k
        · simpa [corr, hk] using tendsto_const_nhds
      | _ => simpa [corr] using tendsto_const_nhds
    have g2 := (((cont_first q).tendsto s).comp (L_scl (c := c) (bound := bound) (P := P) (ok := ok) (σ := σ))).add g1
    rw [add_zero] at g2
    refine g2.congr fun z => ?_
    simp only [Function.comp_apply, scl, key, keyScales, q.2, dite_true, rawOf]
    push_cast
    rw [add_div]; rfl
  · exact ((runMin_cont (h i a)).tendsto.comp L_scl).congr fun z => min_eq h1 z i a

/-- **A combination in units of P.** -/
theorem val_lim (h : AllCalm c s) (d : Dat c) : Tendsto (fun z : Pt => (val c P d z : ℝ) / P z.1) (L c bound P ok σ s) (𝓝 (form c d.2.1 s)) := by
  have g1 : Tendsto (fun z : Pt => ∑ i, (d.2.1 i : ℝ) * ((rawOf c (P z.1) z.2.1 z.2.2 (d.1 : Set ℕ) i : ℝ) / P z.1) + (d.2.2 : ℝ) / P z.1)
      (L c bound P ok σ s) (𝓝 (form c d.2.1 s + 0)) :=
    (tendsto_finsetSum _ fun i _ => (raw_lim hc h1 hP h _ i).const_mul _).add (tendsto_const_nhds.div_atTop (hP.comp L_fst))
  rw [add_zero] at g1
  refine g1.congr fun z => ?_
  unfold val
  push_cast
  rw [add_div, Finset.sum_div]
  simp only [mul_div_assoc]
end lim

/-- Only the slices of the chart matter. -/
theorem rawOf_congr {P : ℝ} {m : MosaicMarks} {x : PalmSample} {A A' : Set ℕ} (h : ∀ k < c.key.schema.chunks, k ∈ A ↔ k ∈ A') (i : Ix c) :
    rawOf c P m x A i = rawOf c P m x A' i := by
  rcases i with q | i
  · simp only [rawOf]
    congr 1
    cases c.key.schema.first[q] with
    | outer k =>
      simp only [corr]
      by_cases hk : k < c.key.schema.chunks
      · simp only [h k hk]
      · have : disc c P m x k = 0 := dite_eq_right hk
        simp [this]
    | _ => rfl
  · rfl

/-- A combination along a sequence of charts is one datum. -/
theorem dat_of (z : ℕ → Pt) (A : Set ℕ) (v : Ix c → ℤ) (q : ℤ) : ∃ d : Dat c, d.2.1 = v ∧ ∀ n, val c P d (z n) =
    ∑ i, v i * RR c (fun n => P (z n).1) (fun n => (z n).2.1) (fun n => (z n).2.2) A i n + q := by
  refine ⟨((Finset.range c.key.schema.chunks).filter (· ∈ A), v, q), rfl, fun n => ?_⟩
  unfold val RR
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rawOf_congr fun k hk => ?_]
  simp [hk]

end CriticalFK.P2017
