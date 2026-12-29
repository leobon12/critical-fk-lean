import CriticalFK.P504
import CriticalFK.P390ManyToOne

/-! P1257: fresh tests at the nodes of the balanced recursion (p. 176, last line of the proof of
P10.6). The probability that some node of band `k`, reached before a crossing, has a bad code is at
most the largest probability of a bad code in one disk of that band, times the expected number of
nodes. No hypothesis is used; `Bad` is any set of codes, so the boundary colour does not enter. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P1257
open I01 F14 S19

/-- Sum over the nodes of generation `n`: a function of the perimeters on the ancestry line
times a mark of the code of the node. -/
def codeSum (b : DiskCode → ℝ≥0∞) : ℕ → (List ℕ → ℝ≥0∞) → DiskCode → ℝ≥0∞
  | 0, F, d => F [d.perimeter] * b d
  | n + 1, F, d => ((recursiveChildren d).map (codeSum b n fun l => F (d.perimeter :: l))).sum

/-- Mean of a mark in one disk of perimeter `q`. -/
def meanMark (b : DiskCode → ℝ≥0∞) (q : ℕ) : ℝ≥0∞ := ∑' d, diskMass q d * b d

theorem filter_sum (l : List DiskCode) (v : DiskCode → ℝ≥0∞) :
    ((l.filter fun e => 0 < e.perimeter).map v).sum =
      (l.map fun e => if 0 < e.perimeter then v e else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : 0 < a.perimeter
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ih,
        List.map_cons, List.sum_cons, ite_eq_left h]
    · rw [List.filter_cons_of_neg (by simpa using h), ih, List.map_cons, List.sum_cons,
        ite_eq_right h, zero_add]

/-- One generation of the recursion on codes. -/
theorem code_step {p : ℕ} (hp : 0 < p) (v : DiskCode → ℝ≥0∞) :
    ∑' d, diskMass p d * ((recursiveChildren d).map v).sum =
      ∑' w, wordMass p w * ((children p w).map fun q =>
        ∑' d, diskMass q d * if 0 < d.perimeter then v d else 0).sum := by
  set u : DiskCode → ℝ≥0∞ := fun e => if 0 < e.perimeter then v e else 0
  have h1 : ∀ d, diskMass p d * ((recursiveChildren d).map v).sum =
      ∑' w, diskMass p d * (if (balancedSegment d).word = w then
        ((balancedSegment d).fillings.map u).sum else 0) := by
    intro d
    rw [ENNReal.tsum_mul_left, tsum_ite_eq', recursiveChildren, filter_sum]
  simp only [h1]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  rw [P504.segment_event hp w fun ds => (ds.map u).sum,
    tupleWeight_moment diskMass u _ fun q _ => diskMass_sum q (partition_finite q).ne]

/-- A mark may be replaced by its mean, given the perimeters on the ancestry line. -/
theorem code_many (b : DiskCode → ℝ≥0∞) (n : ℕ) : ∀ (F : List ℕ → ℝ≥0∞) (p : ℕ), 0 < p →
    ∑' d, diskMass p d * codeSum b n F d =
      ∑' d, diskMass p d * codeSum (fun d => meanMark b d.perimeter) n F d := by
  induction n with
  | zero =>
    intro F p _
    have h : ∀ (c : DiskCode → ℝ≥0∞) d, diskMass p d * codeSum c 0 F d =
        F [p] * (diskMass p d * c d) := by
      intro c d
      by_cases hd : diskMass p d = 0
      · simp [hd]
      · rw [codeSum, (diskMass_ne_zero hd).2]; ring
    have h2 : ∀ d, diskMass p d * meanMark b d.perimeter = diskMass p d * meanMark b p := by
      intro d
      by_cases hd : diskMass p d = 0
      · simp [hd]
      · rw [(diskMass_ne_zero hd).2]
    simp only [h, ENNReal.tsum_mul_left, h2, ENNReal.tsum_mul_right,
      diskMass_sum p (partition_finite p).ne, one_mul]
    rfl
  | succ n ih =>
    intro F p hp
    have h : ∀ (c : DiskCode → ℝ≥0∞), ∑' d, diskMass p d * codeSum c (n+1) F d =
        ∑' d, diskMass p d *
          ((recursiveChildren d).map (codeSum c n fun l => F (p :: l))).sum := by
      intro c
      refine tsum_congr fun d => ?_
      by_cases hd : diskMass p d = 0
      · simp [hd]
      · rw [codeSum, (diskMass_ne_zero hd).2]
    rw [h, h, code_step hp, code_step hp]
    refine tsum_congr fun w => ?_
    congr 2
    refine List.map_congr_left fun q _ => ?_
    have hq : ∀ (v : DiskCode → ℝ≥0∞), (∑' d, diskMass q d * if 0 < d.perimeter then v d else 0) =
        if 0 < q then ∑' d, diskMass q d * v d else 0 := by
      intro v
      split_ifs with hq
      · refine tsum_congr fun d => ?_
        by_cases hd : diskMass q d = 0
        · simp [hd]
        · rw [(diskMass_ne_zero hd).2, ite_eq_left hq]
      · refine ENNReal.tsum_eq_zero.2 fun d => ?_
        by_cases hd : diskMass q d = 0
        · simp [hd]
        · rw [(diskMass_ne_zero hd).2, ite_eq_right hq, mul_zero]
    rw [hq, hq]
    split_ifs with h0
    · exact ih _ q h0
    · rfl

/-! ### Addresses -/

/-- Perimeters on the ancestry line of an address of the code. -/
def codeLine (d : DiskCode) (a : List ℕ) : List ℕ :=
  (List.range (a.length + 1)).map fun i => ((codeAt (a.take i) d).map DiskCode.perimeter).getD 0

theorem codeLine_cons {d e : DiskCode} {i : ℕ} (h : (recursiveChildren d)[i]? = some e)
    (a : List ℕ) : codeLine d (i :: a) = d.perimeter :: codeLine e a := by
  rw [codeLine, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, codeLine]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp [codeAt, h]

theorem list_index (l : List DiskCode) (h : DiskCode → ℝ≥0∞) :
    (l.map h).sum = ∑' i : ℕ, (l[i]?).elim 0 h := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [tsum_eq_zero_add' ENNReal.summable, List.map_cons, List.sum_cons, ih]
    simp

theorem codeSum_eq (b : DiskCode → ℝ≥0∞) (n : ℕ) (F : List ℕ → ℝ≥0∞) (d : DiskCode) :
    codeSum b n F d = ∑' a : List ℕ, if a.length = n then
      (codeAt a d).elim 0 fun c => F (codeLine d a) * b c else 0 := by
  induction n generalizing F d with
  | zero =>
    rw [P390.tsum_list]
    simp [codeSum, codeLine, codeAt]
  | succ n ih =>
    rw [P390.tsum_list, codeSum, list_index]
    rw [ite_eq_right (by simp), zero_add]
    refine tsum_congr fun i => ?_
    rcases h : (recursiveChildren d)[i]? with _ | e
    · simp [codeAt, h]
    · rw [Option.elim_some, ih]
      refine tsum_congr fun a => ?_
      simp [codeLine_cons h, codeAt, h]

/-- All generations together. -/
theorem codeSum_all (b : DiskCode → ℝ≥0∞) (F : List ℕ → ℝ≥0∞) (d : DiskCode) :
    ∑' n, codeSum b n F d =
      ∑' a : List ℕ, (codeAt a d).elim 0 fun c => F (codeLine d a) * b c := by
  simp only [codeSum_eq]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single a.length fun n hn => ite_eq_right hn.symm, ite_eq_left rfl]

/-- The line of an address in the band `k` below the barrier `P`. -/
def Reached (P : ℝ) (k : ℕ) (l : List ℕ) : Prop :=
  (∀ q ∈ l, (q : ℝ) ≤ P) ∧ InPerimeterBand P k (l.getLastD 0)

theorem codeLine_last (d : DiskCode) (a : List ℕ) :
    (codeLine d a).getLastD 0 = ((codeAt a d).map DiskCode.perimeter).getD 0 := by
  simp [codeLine, List.range_succ]

/-- The number of reached codes is the band count of the recursion tree. -/
theorem reached_count (P : ℝ) (k : ℕ) {p : ℕ} (x : S03.Disk p × (ℕ → Bool)) :
    (∑' a : List ℕ, (codeAt a (diskCode x.1 x.2)).elim 0 fun _ =>
      if Reached P k (codeLine (diskCode x.1 x.2) a) then (1 : ℝ≥0∞) else 0) =
      bandCount P k ((diskRealization p).recursion x) := by
  have h : ∀ a, (codeAt a (diskCode x.1 x.2)).map DiskCode.perimeter =
      (nodeAt a ((diskRealization p).recursion x)).map RecursionTree.perimeter :=
    (P504.tape_pathwise p x).2.2.2.2.2.2.2.2.2.2.1
  have hl : ∀ a, codeLine (diskCode x.1 x.2) a =
      P390.perims ((diskRealization p).recursion x) a := by
    intro a
    refine List.map_congr_left fun i _ => ?_
    rw [h]; rfl
  refine tsum_congr fun a => ?_
  have ha := h a
  rw [hl, Reached, P390.last_perims]
  by_cases hn : nodeAt a ((diskRealization p).recursion x) = none
  · have hc : codeAt a (diskCode x.1 x.2) = none := by
      rw [hn] at ha; simpa using ha
    rw [hc]; exact (ite_eq_right fun h' => h'.1.1 hn).symm
  · have hc : codeAt a (diskCode x.1 x.2) ≠ none := by
      intro hc; rw [hc] at ha; exact hn (by simpa using ha.symm)
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hc
    rw [hc, Option.elim_some]
    simp only [P390.before_iff, hn, ne_eq, not_false_eq_true, true_and]
    split_ifs <;> rfl

/-- **Fresh tests at the nodes.** -/
theorem node_union {P : ℝ} {k p : ℕ} (hp : 0 < p) (Bad : Set DiskCode) (δ : ℝ≥0∞)
    (hbad : ∀ q, InPerimeterBand P k q →
      diskLaw q {x | diskCode x.1 x.2 ∈ Bad} ≤ δ) :
    diskLaw p {x | ∃ a c, codeAt a (diskCode x.1 x.2) = some c ∧
      Reached P k (codeLine (diskCode x.1 x.2) a) ∧ c ∈ Bad} ≤
      δ * ∫⁻ t, bandCount P k t ∂treeLaw p := by
  let F : List ℕ → ℝ≥0∞ := fun l => if Reached P k l then 1 else 0
  let b : DiskCode → ℝ≥0∞ := fun c => if c ∈ Bad then 1 else 0
  let N : DiskCode → ℝ≥0∞ := fun d =>
    ∑' a : List ℕ, (codeAt a d).elim 0 fun _ => F (codeLine d a)
  have hm : ∀ q, InPerimeterBand P k q → meanMark b q ≤ δ := fun q hq =>
    (P504.code_event q Bad).symm.trans_le (hbad q hq)
  have h1 : diskLaw p {x | ∃ a c, codeAt a (diskCode x.1 x.2) = some c ∧
      Reached P k (codeLine (diskCode x.1 x.2) a) ∧ c ∈ Bad} ≤
      ∑' d, diskMass p d * ∑' n, codeSum b n F d := by
    refine (P504.code_event p {d | ∃ a c, codeAt a d = some c ∧
      Reached P k (codeLine d a) ∧ c ∈ Bad}).trans_le (ENNReal.tsum_le_tsum fun d => ?_)
    refine mul_le_mul_right ?_ _
    split_ifs with hd
    · obtain ⟨a, c, hc, hr, hb⟩ := hd
      rw [codeSum_all]
      refine le_trans ?_ (ENNReal.le_tsum a)
      simp [hc, F, b, hr, hb]
    · exact zero_le
  have h2 : ∑' d, diskMass p d * ∑' n, codeSum b n F d =
      ∑' d, diskMass p d * ∑' n, codeSum (fun d => meanMark b d.perimeter) n F d := by
    simp only [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_comm.trans (Eq.trans ?_ ENNReal.tsum_comm)
    exact tsum_congr fun n => code_many b n F p hp
  have h3 : ∀ d, ∑' n, codeSum (fun d => meanMark b d.perimeter) n F d ≤ δ * N d := by
    intro d
    rw [codeSum_all, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    cases hc : codeAt a d with
    | none => simp
    | some c =>
      simp only [Option.elim_some, F]
      split_ifs with hr
      · rw [one_mul, mul_one]
        refine hm _ ?_
        have := hr.2
        rwa [codeLine_last, hc] at this
      · simp
  have h4 : ∑' d, diskMass p d * N d = ∫⁻ t, bandCount P k t ∂treeLaw p := by
    have hr : Measurable (diskRealization p).recursion :=
      (P504.realization_measurable P503.DiskEncoding_of p).2.1
    have hcode := P504.code_measurable P503.DiskEncoding_of p
    have e1 : ∫⁻ d, N d ∂P504.codeLaw p = ∑' d, diskMass p d * N d := by
      rw [P504.codeLaw, lintegral_sum_measure]
      exact tsum_congr fun d => by rw [lintegral_smul_measure, lintegral_dirac]; rfl
    rw [← e1, ← P504.code_law P503.DiskEncoding_of, lintegral_map (measurable_of_countable _) hcode,
      ← P504.recursion_law, lintegral_map Measurable.of_discrete hr]
    exact lintegral_congr fun x => reached_count P k x
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ ∑' d, δ * (diskMass p d * N d) := ENNReal.tsum_le_tsum fun d => by
        rw [mul_left_comm]; exact mul_le_mul_right (h3 d) _
    _ = _ := by rw [ENNReal.tsum_mul_left, h4]

#print axioms node_union
end CriticalFK.P1257
