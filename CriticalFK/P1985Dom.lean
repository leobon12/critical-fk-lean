import CriticalFK.P1956Mean
import CriticalFK.P1955Sums

/-! P1985: the reference law of the first integers and ALL words (retained in a block or free) is dominated, on typical blocks, by one simple
measure: Gaussian integers, and independent words with the end points which the integers prescribe. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1985
open I01 P1298 P1431 P1956

variable (c : FiniteChartCode)

/-- The end point which the integers Y prescribe for the sweep number i. -/
def ends (Y : F07.IntVec c.firsts) (i : ℕ) : ℤ × ℤ := (firstValue c Y (.sweepLeft i), firstValue c Y (.sweepRight i))

theorem first_row (hc : c.Separable) (b : Fin c.blocks) (q : SlotRowQuery) (hq : q ∈ c.rows[b]) (hr : q.isRetainedCoordinate = true)
    (K : S12.CoordinateKey) (hK : P553.retainedKey q = K) (p : Fin (c.dim b)) (hp : c.rows[b][p] = q) (Y : F07.IntVec c.firsts) (e) :
    (compiledProgram c).eval Y e b p = firstValue c Y K := by
  obtain ⟨k, hk, hkey⟩ := List.getElem_of_mem (P553.retained_key_mem c hc.1 b _ hq hr)
  have h : ∃ i : Fin c.firsts, c.key.schema.first[i] = K := ⟨⟨k, hk⟩, hkey.trans hK⟩
  have h2 := P553.retained_compiled c hc.1 b p (by rw [hp]; exact hr) h.choose (by rw [hp, hK]; exact h.choose_spec)
  change (compiledRow c c.rows[b][p]).eval Y e = _
  rw [← S12.compile_eval, h2, S12.compile_eval, firstValue, dite_eq_left h]
  rfl

/-- The end point of a retained word is prescribed by Y. -/
theorem row_ends (hc : c.Separable) (b : Fin c.blocks) (j : Fin (compiledLayout c b).sweeps.length) (a : BlockAtoms c) (e) (Y : F07.IntVec c.firsts)
    (ha : a ∈ supported c) (hY : Y ∈ completionFiber c a e) : wordEndpoint (rawWord (a b).1.1 j) = ends c Y (compiledLayout c b).sweeps[j] := by
  have hl := P1298.sweep_row c b _ (List.getElem_mem j.isLt)
  have hr := (P1430.rows_ends c hc b _).1 hl
  obtain ⟨p, hp, hp'⟩ := List.getElem_of_mem hl
  obtain ⟨q, hq, hq'⟩ := List.getElem_of_mem hr
  have hn : (compiledLayout c b).sweeps.Nodup := List.nodup_dedup _
  have hf := P1430.find_index (compiledLayout c b).sweeps hn j
    (fun t => (compiledLayout c b).sweeps[t] = (compiledLayout c b).sweeps[j]) (by simp)
  have e1 : wordEndpoint (rawWord (a b).1.1 j) = rawEndpoint (a b).1.1 j := P1297.wordEndpoint_ofFn _
  have ho := ha b
  rw [e1]
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (first_row c hc b _ hl rfl _ rfl ⟨p, hp⟩ hp' Y (fun j => e j + ∑ b, localDiscrepancy (compiledLayout c b) (a b).1.1 j))
    refine Eq.trans ?_ (congrFun (hY b) ⟨p, hp⟩).symm
    refine (ho.2 ⟨p,hp⟩ _ ?_).symm
    change localRetainedRow (compiledLayout c b) _ (c.rows[b][(⟨p,hp⟩ : Fin (c.dim b))]).kind = _
    rw [show c.rows[b][(⟨p,hp⟩ : Fin (c.dim b))] = _ from hp']
    exact congrArg (Option.map fun i => (rawEndpoint (a b).1.1 i).1) hf
  · refine Eq.trans ?_ (first_row c hc b _ hr rfl _ rfl ⟨q, hq⟩ hq' Y (fun j => e j + ∑ b, localDiscrepancy (compiledLayout c b) (a b).1.1 j))
    refine Eq.trans ?_ (congrFun (hY b) ⟨q, hq⟩).symm
    refine (ho.2 ⟨q,hq⟩ _ ?_).symm
    change localRetainedRow (compiledLayout c b) _ (c.rows[b][(⟨q,hq⟩ : Fin (c.dim b))]).kind = _
    rw [show c.rows[b][(⟨q,hq⟩ : Fin (c.dim b))] = _ from hq']
    exact congrArg (Option.map fun i => (rawEndpoint (a b).1.1 i).2) hf

/-- A sweep is retained at one place only. -/
theorem retained_once (hc : c.Separable) {b b' : Fin c.blocks} {j : Fin (compiledLayout c b).sweeps.length} {j' : Fin (compiledLayout c b').sweeps.length}
    (h : (compiledLayout c b).sweeps[j] = (compiledLayout c b').sweeps[j']) : (⟨b, j⟩ : Σ b, Fin (compiledLayout c b).sweeps.length) = ⟨b', j'⟩ := by
  have hb : b = b' := by
    by_contra hne
    let d : S08.RawMove × StepDecoration := ((.left, 0), (.bridge .left 0, ⟨0, S03.pointDisk⟩))
    let a : BlockAtoms c := fun x => (((⟨fun _ => if x = b then 1 else 0, fun _ _ => d⟩, ⟨fun _ => 0, fun _ => []⟩), fun _ => 0), fun _ => ⟨0, S03.pointDisk⟩)
    have h1 := keyWord_retained c hc (a, (0, 0, fun _ => [])) b j.val j.isLt
    have h2 := keyWord_retained c hc (a, (0, 0, fun _ => [])) b' j'.val j'.isLt
    have h' : (compiledLayout c b).sweeps[j.val] = (compiledLayout c b').sweeps[j'.val] := h
    rw [← h', h1] at h2
    have h3 := congrArg List.length h2
    rw [List.length_ofFn, List.length_ofFn] at h3
    simp [a, Ne.symm hne] at h3
  subst hb
  have hn : (compiledLayout c b).sweeps.Nodup := List.nodup_dedup _
  rw [Fin.ext (hn.getElem_inj_iff.1 h)]

/-- Words of all sweeps as a function on ℕ. -/
def ext (u : Fin c.key.schema.sweeps → List S08.RawMove) (i : ℕ) : List S08.RawMove := if h : i < c.key.schema.sweeps then u ⟨i, h⟩ else []

theorem ext_word (hc : c.Separable) (k : RawChartKey c) : ext c (fun i => keyWord c k i) = keyWord c k := by
  funext i
  unfold ext
  split_ifs with h
  · rfl
  · have hr : ¬ c.sweepRetained i := fun ⟨b, hb⟩ => h (sweep_lt c hc b i hb)
    rw [keyWord_free c k i hr, dite_eq_right h]

theorem ext_update (u : Fin c.key.schema.sweeps → List S08.RawMove) (i : Fin c.key.schema.sweeps) (v) :
    ext c (Function.update u i v) = Function.update (ext c u) i.val v := by
  funext j
  by_cases hj : j = i.val
  · subst hj; simp [ext]
  · rw [Function.update_of_ne hj]
    unfold ext
    split_ifs with h
    · rw [Function.update_of_ne]; exact fun h => hj (congrArg Fin.val h)
    · rfl

/-- Weight of a word without its end point. -/
def mass (T : ℝ) (v : List S08.RawMove) : ℝ≥0∞ := S13.positiveCountMass T v.length * P1297.rawWordWeight v

theorem mass_ne_top (T : ℝ) (v : List S08.RawMove) : mass T v ≠ ∞ := by
  refine ENNReal.mul_ne_top ?_ ?_
  · unfold S13.positiveCountMass; split_ifs <;> simp
  · unfold P1297.rawWordWeight
    induction v with
    | nil => simp
    | cons a v ih => rw [List.map_cons, List.prod_cons]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ih

/-- Long words with the end point z. -/
def lay (δ T : ℝ) (z : ℤ × ℤ) (v : List S08.RawMove) : ℝ≥0∞ := if wordEndpoint v = z ∧ δ * T ≤ v.length then mass T v else 0

theorem lay_sum (P δ : ℝ) (Q : List S08.RawMove → Prop) (z) : ∑' v, (if Q v then lay δ (F05.peelingTime P) z v else 0) = layer P δ Q z := by
  rw [← layer_list]
  refine tsum_congr fun v => ?_
  unfold lay mass
  by_cases h1 : Q v <;> by_cases h2 : wordEndpoint v = z <;> by_cases h3 : δ * F05.peelingTime P ≤ v.length <;> simp [h1, h2, h3]

theorem layer_single (P δ : ℝ) (v : List S08.RawMove) (z) : layer P δ (fun w => w = v) z ≤ mass (F05.peelingTime P) v := by
  rw [← lay_sum, tsum_eq_single v fun w hw => by simp [hw], ite_eq_left rfl]
  unfold lay; split_ifs
  · exact le_rfl
  · exact zero_le

/-- All words, given the integers. -/
def bundle (δ P : ℝ) (E : F07.IntVec c.firsts → (ℕ → List S08.RawMove) → Prop) (Y : F07.IntVec c.firsts) : ℝ≥0∞ :=
  ∑' u : Fin c.key.schema.sweeps → List S08.RawMove, if E Y (ext c u) then ∏ i, lay δ (F05.peelingTime P) (ends c Y i.val) (u i) else 0

/-- Long keys with the event. -/
def longKeys (δ P : ℝ) (E : F07.IntVec c.firsts → (ℕ → List S08.RawMove) → Prop) : Set (RawChartKey c) :=
  {k | k.1 ∈ longBlocks c δ P ∧ (∀ i : FreeSweep c, δ * F05.peelingTime P ≤ ((k.2.2.2 i.1).length : ℝ)) ∧ E k.2.2.1 (keyWord c k)}

def chunkW (P : ℝ) (e : F07.IntVec c.key.schema.chunks) : ℝ≥0∞ :=
  ∏ j, if c.chunkRetained j then (if e j = 0 then 1 else 0) else ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P)))

/-- The free words of a family of words. -/
def freeWord (u : Fin c.key.schema.sweeps → List S08.RawMove) (i : Fin c.key.schema.sweeps) : List S08.RawMove := if c.sweepRetained i.val then [] else u i

/-- Blocks with prescribed long words, over the integers Y. -/
def wordBlocks (δ P : ℝ) (e : F07.IntVec c.key.schema.chunks) (Y : F07.IntVec c.firsts) (u : Fin c.key.schema.sweeps → List S08.RawMove) :
    Set (BlockAtoms c) := {a | a ∈ goodBlocks c δ P (fun i v => v = ext c u i) ∧ Y ∈ completionFiber c a e}

def freeTerm (δ P : ℝ) (E : F07.IntVec c.firsts → (ℕ → List S08.RawMove) → Prop) (e : F07.IntVec c.key.schema.chunks) (Y : F07.IntVec c.firsts)
    (u : Fin c.key.schema.sweeps → List S08.RawMove) : ℝ≥0∞ :=
  if E Y (ext c u) ∧ ∀ i : FreeSweep c, δ * F05.peelingTime P ≤ ((u i.1).length : ℝ) then
    chunkW c P e * S13.gaussianWeight P 1 0 Y * ∏ i, P1297.sweepWordMass c P Y i (freeWord c u i) else 0

theorem over_words (hc : c.Separable) (δ P : ℝ) (E) (a : BlockAtoms c) (e) (Y) :
    ∑' w, (if (a, (e, Y, w)) ∈ longKeys c δ P E then nuisanceMass c P a (e, Y, w) else 0) ≤
      ∑' u, (wordBlocks c δ P e Y u).indicator (fun _ => freeTerm c δ P E e Y u) a := by
  have h1 : ∀ w, (if (a, (e, Y, w)) ∈ longKeys c δ P E then nuisanceMass c P a (e, Y, w) else 0) ≤
      ∑' u, if w = freeWord c u then (wordBlocks c δ P e Y u).indicator (fun _ => freeTerm c δ P E e Y u) a else 0 := by
    intro w
    split_ifs with hk
    swap; · exact zero_le
    rw [nuisance_free]
    split_ifs with hY
    swap; · exact zero_le
    by_cases hw : ∃ i : Fin c.key.schema.sweeps, c.sweepRetained i.val ∧ w i ≠ []
    · obtain ⟨i, hi, hw⟩ := hw
      have : freeMass c P (e, Y, w) = 0 := by
        rw [freeMass, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [P1297.sweepWordMass, hi, hw]), mul_zero]
      rw [this]; exact zero_le
    push Not at hw
    obtain ⟨k1, k2, k3⟩ := hk
    set u : Fin c.key.schema.sweeps → List S08.RawMove := fun i => keyWord c (a, (e, Y, w)) i with hu
    have hfree : ∀ i : Fin c.key.schema.sweeps, ¬ c.sweepRetained i.val → u i = w i := fun i hi => by
      have := keyWord_free c (a, (e, Y, w)) i.val hi
      rw [dite_eq_left i.isLt] at this; exact this
    have hwu : w = freeWord c u := by
      funext i
      unfold freeWord
      split_ifs with hi
      · exact hw i hi
      · exact (hfree i hi).symm
    have hext : ext c u = keyWord c (a, (e, Y, w)) := ext_word c hc _
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum u)
    rw [ite_eq_left hwu, indicator_of_mem, freeTerm, ite_eq_left, ← hwu]
    · rfl
    · refine ⟨by rw [hext]; exact k3, fun i => ?_⟩
      rw [hfree i.1 i.2]; exact k2 i
    · refine ⟨fun b j => ⟨k1 b j, ?_⟩, hY⟩
      rw [hext]
      exact (keyWord_retained c hc (a, (e, Y, w)) b j.val j.isLt).symm
  refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun u => tsum_ite_eq _ _

/-- Products over the retained places are products over the retained sweeps. -/
theorem prod_retained (hc : c.Separable) (f : ℕ → ℝ≥0∞) : ∏ b, ∏ j : Fin (compiledLayout c b).sweeps.length, f (compiledLayout c b).sweeps[j] =
    ∏ i : {i : Fin c.key.schema.sweeps // c.sweepRetained i.val}, f i.1.val := by
  rw [← Fintype.prod_sigma' fun b (j : Fin (compiledLayout c b).sweeps.length) => f (compiledLayout c b).sweeps[j]]
  let g : (Σ b, Fin (compiledLayout c b).sweeps.length) → {i : Fin c.key.schema.sweeps // c.sweepRetained i.val} := fun x =>
    ⟨⟨(compiledLayout c x.1).sweeps[x.2], sweep_lt c hc x.1 _ (List.getElem_mem x.2.isLt)⟩, x.1, List.getElem_mem x.2.isLt⟩
  refine Fintype.prod_bijective g ⟨fun x y h => ?_, fun i => ?_⟩ _ _ fun x => rfl
  · exact retained_once c hc (congrArg (fun i => i.1.val) h)
  · obtain ⟨⟨i, hi⟩, b, hb⟩ := i
    obtain ⟨j, hj, h⟩ := List.getElem_of_mem hb
    exact ⟨⟨b, ⟨j, hj⟩⟩, Subtype.ext (Fin.ext h)⟩

/-- The mean of the long keys, by the simple measure. -/
theorem mean_bundle (hc : c.Separable) (δ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 < P → ∀ E (ζ : ℝ), 0 ≤ ζ →
    ∑' Y, S13.gaussianWeight P 1 0 Y * bundle c δ P E Y ≤
      ENNReal.ofReal ζ * (ENNReal.ofReal (4 * Real.exp 1 * P) ^ c.firsts * ENNReal.ofReal (F05.peelingTime P / P ^ 2) ^ c.key.schema.sweeps) →
    ∫⁻ a, completionScale c P * ∑' n, (if (a, n) ∈ longKeys c δ P E then nuisanceMass c P a n else 0) ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤
      ENNReal.ofReal (C * ζ) := by
  choose G hG hblock using block_event c hc
  have hGG : 0 < ∏ b, G b := Finset.prod_pos fun b _ => hG b
  refine ⟨(4 * Real.exp 1) ^ Fintype.card (FreeChunk c) * (4 * Real.exp 1) ^ c.firsts * ∏ b, G b, by positivity, fun P hP E ζ hζ hsum => ?_⟩
  have := fun b => blockLaw_probability c b P
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  have hT : 0 < F05.peelingTime P := peelingTime_pos hP
  set T := F05.peelingTime P with hTdef
  have hP0 : 0 < P := by linarith
  have hS : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  let ι := {i : Fin c.key.schema.sweeps // c.sweepRetained i.val}
  set K0 : ℝ≥0∞ := ∏ b, ENNReal.ofReal (G b * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) with hK0
  set ρ : ℝ≥0∞ := ENNReal.ofReal (P ^ 2 / T) with hρ
  have hterm : ∀ e Y u, freeTerm c δ P E e Y u * μ (wordBlocks c δ P e Y u) ≤ chunkW c P e * (S13.gaussianWeight P 1 0 Y *
      (if E Y (ext c u) then ∏ i, lay δ T (ends c Y i.val) (u i) else 0) * (K0 * ρ ^ Fintype.card ι)) := by
    intro e Y u
    unfold freeTerm
    split_ifs with h1 h2 h2
    · obtain ⟨-, h1⟩ := h1
      by_cases h3 : ∀ i : ι, wordEndpoint (u i.1) = ends c Y i.1.val ∧ δ * T ≤ ((u i.1).length : ℝ)
      · let wt (v : List S08.RawMove) : ℝ := (mass T v).toReal * (P ^ 2 / T)
        have hwt : ∀ v, 0 ≤ wt v := fun v => by positivity
        have hwt' : ∀ v, ENNReal.ofReal (wt v) = mass T v * ρ := fun v => by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (mass_ne_top T v)]
        have b1 : μ (wordBlocks c δ P e Y u) ≤ K0 * ((∏ i : ι, mass T (u i.1)) * ρ ^ Fintype.card ι) := by
          refine (fibre_event c hc δ P hP (fun i v => v = ext c u i) (fun b => G b * ∏ j : Fin (compiledLayout c b).sweeps.length,
            wt (ext c u (compiledLayout c b).sweeps[j])) (fun b o n d => ?_) e Y).trans (le_of_eq ?_)
          · refine hblock b P δ hP (fun j v => v = ext c u (compiledLayout c b).sweeps[j]) (fun j => wt (ext c u (compiledLayout c b).sweeps[j]))
              (fun j => hwt _) (fun j z => (layer_single P δ _ z).trans (le_of_eq ?_)) o n d
            have h5 : wt (ext c u (compiledLayout c b).sweeps[j]) * (T / P ^ 2) = (mass T (ext c u (compiledLayout c b).sweeps[j])).toReal := by
              simp only [wt]; field_simp
            rw [← hTdef, h5, ENNReal.ofReal_toReal (mass_ne_top T _)]
          · have h6 : ∀ b, ENNReal.ofReal (G b * (∏ j : Fin (compiledLayout c b).sweeps.length, wt (ext c u (compiledLayout c b).sweeps[j])) *
                (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) =
                ENNReal.ofReal (G b * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
                  ∏ j : Fin (compiledLayout c b).sweeps.length, ENNReal.ofReal (wt (ext c u (compiledLayout c b).sweeps[j])) := fun b => by
              rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => hwt _, ← ENNReal.ofReal_mul (by have := hG b; positivity)]
              congr 1; ring
            rw [Finset.prod_congr rfl fun b _ => h6 b, Finset.prod_mul_distrib, prod_retained c hc fun i => ENNReal.ofReal (wt (ext c u i))]
            congr 1
            have h7 : ∀ i : ι, ENNReal.ofReal (wt (ext c u i.1.val)) = mass T (u i.1) * ρ := fun i => by
              rw [hwt']; simp only [ext, i.1.isLt, dite_true]
            rw [Finset.prod_congr rfl fun i _ => h7 i, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        have b2 : (∏ i, P1297.sweepWordMass c P Y i (freeWord c u i)) = ∏ i : FreeSweep c, lay δ T (ends c Y i.1.val) (u i.1) := by
          rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps => c.sweepRetained i.val)]
          rw [Finset.prod_eq_one (fun i _ => by simp [P1297.sweepWordMass, freeWord, i.2]), one_mul]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hl : δ * T ≤ ((u i.1).length : ℝ) := h1 i
          simp only [P1297.sweepWordMass, freeWord, i.2, ite_false, lay, hl, and_true]
          rfl
        have b3 : (∏ i, lay δ T (ends c Y i.val) (u i)) = (∏ i : ι, mass T (u i.1)) * ∏ i : FreeSweep c, lay δ T (ends c Y i.1.val) (u i.1) := by
          rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps => c.sweepRetained i.val)]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [lay, ite_eq_left (h3 i)]
        rw [b2, b3]
        refine (mul_le_mul_right b1 _).trans (le_of_eq ?_)
        ring
      · push Not at h3
        obtain ⟨⟨⟨i, hi⟩, b, hb⟩, h3⟩ := h3
        obtain ⟨j, hj, hji⟩ := List.getElem_of_mem hb
        have hz : μ (wordBlocks c δ P e Y u) = 0 := by
          refine measure_mono_null (fun a ha => ?_) (blocks_supported c hc P hP)
          intro hs
          have g1 := ha.1 b ⟨j, hj⟩
          have g2 := row_ends c hc b ⟨j, hj⟩ a e Y hs ha.2
          have g3 : rawWord (a b).1.1 ⟨j, hj⟩ = u ⟨i, hi⟩ := by
            rw [g1.2]
            have : (compiledLayout c b).sweeps[(⟨j, hj⟩ : Fin _)] = i := hji
            rw [this]; simp [ext, hi]
          have g4 : (compiledLayout c b).sweeps[(⟨j, hj⟩ : Fin _)] = i := hji
          rw [g3, g4] at g2
          refine absurd (h3 g2) (not_lt.2 ?_)
          have g5 := congrArg List.length g3
          rw [rawWord, List.length_ofFn] at g5
          rw [← g5]; exact g1.1
        rw [hz, mul_zero]; exact zero_le
    · exact absurd h1.1 h2
    · rw [zero_mul]; exact zero_le
    · rw [zero_mul]; exact zero_le
  have a1 : ∫⁻ a, completionScale c P * ∑' n, (if (a, n) ∈ longKeys c δ P E then nuisanceMass c P a n else 0) ∂μ ≤
      completionScale c P * ((∑' e, chunkW c P e) * ((∑' Y, S13.gaussianWeight P 1 0 Y * bundle c δ P E Y) * (K0 * ρ ^ Fintype.card ι))) := by
    rw [lintegral_const_mul _ (measurable_of_countable _)]
    refine mul_le_mul_right ?_ _
    calc _ ≤ ∫⁻ a, ∑' e, ∑' Y, ∑' u, (wordBlocks c δ P e Y u).indicator (fun _ => freeTerm c δ P E e Y u) a ∂μ := by
          refine lintegral_mono fun a => ?_
          rw [ENNReal.tsum_prod']
          refine ENNReal.tsum_le_tsum fun e => ?_
          rw [ENNReal.tsum_prod']
          exact ENNReal.tsum_le_tsum fun Y => over_words c hc δ P E a e Y
      _ = ∑' e, ∑' Y, ∑' u, freeTerm c δ P E e Y u * μ (wordBlocks c δ P e Y u) := by
          rw [lintegral_tsum fun _ => (measurable_of_countable _).aemeasurable]
          refine tsum_congr fun e => ?_
          rw [lintegral_tsum fun _ => (measurable_of_countable _).aemeasurable]
          refine tsum_congr fun Y => ?_
          rw [lintegral_tsum fun _ => (measurable_of_countable _).aemeasurable]
          exact tsum_congr fun u => lintegral_indicator_const (Set.to_countable _).measurableSet _
      _ ≤ ∑' e, ∑' Y, ∑' u, chunkW c P e * (S13.gaussianWeight P 1 0 Y *
            (if E Y (ext c u) then ∏ i, lay δ T (ends c Y i.val) (u i) else 0) * (K0 * ρ ^ Fintype.card ι)) :=
          ENNReal.tsum_le_tsum fun e => ENNReal.tsum_le_tsum fun Y => ENNReal.tsum_le_tsum fun u => hterm e Y u
      _ = _ := by
          simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, bundle, ← hTdef]
  refine a1.trans ?_
  have a2 : ENNReal.ofReal (T / P ^ 2) ^ c.key.schema.sweeps * ρ ^ Fintype.card ι = ENNReal.ofReal (T / P ^ 2) ^ Fintype.card (FreeSweep c) := by
    have h1 := Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps => c.sweepRetained i.val) (fun _ => ENNReal.ofReal (T / P ^ 2))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ENNReal.ofReal (T / P ^ 2) * ρ = 1 := by
      rw [hρ, ← ENNReal.ofReal_mul (by positivity), show T / P ^ 2 * (P ^ 2 / T) = 1 by field_simp, ENNReal.ofReal_one]
    rw [← h1, mul_right_comm, ← mul_pow, h2, one_pow, one_mul]
  have a3 : K0 = ENNReal.ofReal ((∏ b, G b) * (P ^ ∑ b, Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) := by
    rw [hK0, ← ENNReal.ofReal_prod_of_nonneg fun b _ => mul_nonneg (hG b).le (by positivity)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  calc _ ≤ completionScale c P * (ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) *
        (ENNReal.ofReal ζ * (ENNReal.ofReal (4 * Real.exp 1 * P) ^ c.firsts * ENNReal.ofReal (T / P ^ 2) ^ c.key.schema.sweeps) *
          (K0 * ρ ^ Fintype.card ι))) :=
        mul_le_mul_right (mul_le_mul' (chunk_free_sum c P hP) (mul_le_mul_left hsum _)) _
    _ = completionScale c P * ((ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) *
        (ENNReal.ofReal (4 * Real.exp 1 * P) ^ c.firsts * (ENNReal.ofReal ζ * ENNReal.ofReal (T / P ^ 2) ^ Fintype.card (FreeSweep c)))) * K0) := by
        rw [← a2]; ring
    _ ≤ _ := by
        rw [a3, completionScale, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul hζ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
        refine ENNReal.ofReal_le_ofReal ((powers P T (Real.sqrt P) (4 * Real.exp 1) ζ _ hP.le hT hS (by positivity) hζ hGG.le _ _ _ _ _ (rank_le c)).trans
          (le_of_eq (by ring)))

end CriticalFK.P1985
