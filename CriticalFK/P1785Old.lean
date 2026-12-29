import CriticalFK.P1785Closed
import CriticalFK.P1785Share

/-! P1785: the root of an entry which continues a list is `Old` at almost every sample of every chart. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1785
open S03 S08 S48 I01 P656 P1153 P1291 P559
open P964 (Clear)

section node
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- For primary callers. -/
def Was (p : PrimaryData Ω) (ω : Ω) (ε : ℝ) : Prp p ω := fun n j d =>
  (1 < p.scale j → StepLow (p.finite j ω).2.1 d (p.scale j) ε ((n : ℝ) + 1)⁻¹) ∧
    Aim (p.finite j ω).2.1 n d ∧ Clear (p.finite j ω).2.1 d

/-- For the entries. -/
def Is (p : PrimaryData Ω) (ω : Ω) (ε : ℝ) : Prp p ω := fun n j d =>
  (1 < p.scale j → ∀ t, d.target (p.finite j ω).2.1 = some t →
    StepLow (p.finite j ω).2.1 d (p.scale j) ε ((n : ℝ) + 1)⁻¹) ∧
    Aim (p.finite j ω).2.1 n d ∧ Full (x := (p.finite j ω).2.1) d

theorem inv_mono {n n' : ℕ} (h : n ≤ n') : ((n' : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := by
  have : (n : ℝ) ≤ n' := by exact_mod_cast h
  gcongr

theorem Aim.mono {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {n n' : ℕ} (h : n ≤ n')
    (H : Aim x n c) : Aim x n' c := fun t ht => by
  obtain ⟨i, hi, h1⟩ := H t ht
  exact ⟨i, hi.trans h, h1⟩

theorem passes (Y : P1697.Typ p ω) (g : P1311.Good p ω) (hf : Falling p ω) {ε : ℝ} (hε : 0 < ε) :
    Passes p ω (Was p ω ε) (Is p ω ε) where
  mono j d h H := ⟨fun hP => (H.1 hP).mono hP (inv_mono h), H.2.1.mono h, H.2.2⟩
  mono' j d h H := ⟨fun hP t ht => (H.1 hP t ht).mono hP (inv_mono h), H.2.1.mono h, H.2.2⟩
  weak j d H := ⟨fun hP t _ => H.1 hP, H.2.1, fun t h1 h2 => (H.2.2.el t).2 ⟨h1, h2⟩⟩
  stop j d l z hd hz H := ⟨fun hP t ht => (H.1 hP).stop hd.1 hz ht, aim_stopped hd.1 hz H.2.1, full_stopped H.2.2 hz⟩
  node a := by
    obtain ⟨v, hv, -⟩ := P964.present Y.conv.good a
    obtain ⟨δ, hδ, hlow⟩ := (hf a v hv).low (half_pos hε)
    have h1 := node_low g.scale hv (g.node a) (g.life a v hv) hε hδ hlow
    obtain ⟨B, hB⟩ := P1697.rooted Y a
    obtain ⟨k, hk⟩ := (Y.keyed a).some
    have h2 := P964.pick_stable g.scale Y.conv Y.keyed hB k
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 4 by positivity)
    rw [one_div] at hn
    refine ⟨max n k, ?_⟩
    filter_upwards [h1, h2, hB] with j h1 h2 ⟨c, b, a1, _, _, _, _, a6⟩ d hd
    obtain rfl := Option.some.inj (a1.symm.trans hd)
    exact ⟨fun hP => (h1 c hd).mono hP ((inv_mono (le_max_left n k)).trans hn.le),
      (aim_of_pick ((h2 c hd).2 hk)).mono (le_max_right n k), a6⟩
end node

/-! ### One finite map -/

section finite
variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {i : ℕ}

/-- Is entry number i a terminal? -/
def term (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) : Bool := decide (i < (compiledLayout c b).terminals.length)

theorem disk_kind (hi : ¬ (blockDisks (actualBlockAtom c b x P m)).length ≤ i) :
    (blockDiskAt (actualBlockAtom c b x P m) i).2.1 = !term c b i := by
  have hat : (blockDisks (actualBlockAtom c b x P m))[i]? = some (blockDiskAt (actualBlockAtom c b x P m) i) := by
    unfold blockDiskAt; rw [List.getElem?_eq_getElem (not_le.1 hi)]; rfl
  unfold blockDisks at hat
  rw [List.getElem?_append] at hat
  simp only [List.length_ofFn] at hat
  unfold term
  split_ifs at hat with h1
  · obtain ⟨k, hk⟩ := List.mem_ofFn.1 (List.mem_of_getElem? hat)
    rw [decide_eq_true h1, ← hk]; rfl
  · have h2 := List.mem_of_getElem? hat
    rw [List.mem_mergeSort] at h2
    obtain ⟨r, -, h2⟩ := List.mem_flatMap.1 h2
    obtain ⟨k, hk⟩ := List.mem_ofFn.1 h2
    rw [decide_eq_false h1, ← hk]; rfl

theorem entry_signs {d} (hd : blockEntry c b x P m i = some d) (hf : d.fresh = false) :
    (d.positive, callerDirection x.2.1 d) =
      signs (term c b i) (signedMode (cutSign c x P m (some b) i) (callerMode x.2.1 d)) := by
  have hmode : (callerMode x.2.1 d).2.1 = (d.positive, callerDirection x.2.1 d) := by
    unfold callerMode; rw [ite_eq_right (by simp [hf])]; rfl
  unfold blockEntry at hd
  split_ifs at hd with hi
  have hk := disk_kind (c := c) (b := b) (x := x) (P := P) (m := m) hi
  dsimp only at hd
  cases ht : term c b i with
  | true =>
    rw [ht] at hk
    simp only [hk, Bool.not_true, Bool.false_eq_true, ite_false] at hd
    obtain ⟨t, -, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨q, -, hd⟩ := Option.bind_eq_some_iff.1 hd
    unfold terminalEntry at hd
    obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
    split_ifs at hd with h3
    · obtain rfl := Option.some.inj hd
      rw [h3.2] at hf; cases hf
    · obtain rfl := Option.some.inj hd
      simp [signs, callerDirection]
  | false =>
    rw [ht] at hk
    have hs : cutSign c x P m (some b) i = none := by
      unfold cutSign
      simp only [hi, ite_false, hk, Bool.not_false, ite_true]
    rw [hs]
    exact hmode.symm

theorem vec_error {ε : ℝ} (hP : 1 < P) (hε : 1 / P ≤ ε) {q n : ℕ} (hq0 : 0 < q) (hq : q < n) :
    ∀ a : Fin 2, |(WithLp.toLp 2 ![((q - 1 : ℕ) : ℝ) / P, ((n - q - 1 : ℕ) : ℝ) / P] : EuclideanSpace ℝ (Fin 2)) a -
      (n : ℝ) / P * vec ((q : ℝ) / n) a| ≤ ε := by
  have hP0 : 0 < P := by linarith
  have hn : (n : ℝ) ≠ 0 := by have : 0 < n := by omega
                              exact_mod_cast this.ne'
  have ei : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub hq0]; simp
  have ep : ((n - q - 1 : ℕ) : ℝ) = n - q - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_sub hq.le]; simp
  have key : |-(1 / P)| ≤ ε := by rw [abs_neg, abs_of_pos (by positivity)]; exact hε
  intro a
  fin_cases a
  · show |((q - 1 : ℕ) : ℝ) / P - (n : ℝ) / P * ((q : ℝ) / n)| ≤ ε
    rw [ei, show ((q : ℝ) - 1) / P - (n : ℝ) / P * ((q : ℝ) / n) = -(1 / P) by field_simp; ring]; exact key
  · show |((n - q - 1 : ℕ) : ℝ) / P - (n : ℝ) / P * (1 - (q : ℝ) / n)| ≤ ε
    rw [ep, show ((n : ℝ) - q - 1) / P - (n : ℝ) / P * (1 - (q : ℝ) / n) = -(1 / P) by field_simp; ring]; exact key

/-- **The closed conditions at finite size.** -/
theorem finite_approx {d : FanCaller (ST1.representative x.2.1.1.1)} (hP : 1 < P) (hd : blockEntry c b x P m i = some d)
    (hf : d.fresh = false) (hI : Inherited c b x P m i d) (hp : 0 < d.disk.filling.1) {ε : ℝ} {n : ℕ} (hε : 1 / P ≤ ε)
    (hn : 2 ≤ ((n : ℝ) + 1)⁻¹ * F05.peelingTime P)
    (h1 : ∀ t, d.target x.2.1 = some t → StepLow x.2.1 d P ε ((n : ℝ) + 1)⁻¹) (h2 : Aim x.2.1 n d) (h3 : Full (x := x.2.1) d) :
    Approx (term c b i) ε (2 * n + 1) (signedMode (cutSign c x P m (some b) i) (callerMode x.2.1 d),
      (d.disk.filling.1 : ℝ) / P, callerTree x.2.1 d P (pairAreaUnit P)) := by
  have hP0 : 0 < P := by linarith
  have hlab : (signedMode (cutSign c x P m (some b) i) (callerMode x.2.1 d)).2.2 =
      (callerNode x.2.1 d 0 P (pairAreaUnit P)).2.2.2.2.2.2.2 := by
    unfold callerMode; rw [ite_eq_right (by simp [hf])]; rfl
  have hlab' : (signedMode (cutSign c x P m (some b) i) (callerMode x.2.1 d)).2.2.1 = lab x.2.1 d := by rw [hlab]; rfl
  refine ⟨⟨_, rfl, rfl, entry_signs hd hf, ite_eq_right (by simp [hf]), hlab.symm⟩, ?_⟩
  change Still ε _ _ _ ∨ (_ ∧ Low ε _ (callerPath x.2.1 d P, ENNReal.ofReal ((callerTrace x.2.1 d).length / F05.peelingTime P)))
  cases ht : d.target x.2.1 with
  | none =>
    left
    obtain ⟨e1, e2⟩ := start_none hI.good.1 hp hI.source ht
    refine ⟨fun l => ?_, ?_, fun q a => ?_⟩
    · dsimp only
      rw [hlab']
      refine flat_of h3 hI.good.1 hI.source hp fun h => ?_
      unfold FanCaller.target at ht
      rw [dite_eq_left ⟨l, h⟩] at ht
      obtain ⟨t, h4, -⟩ := Nat.find_spec (p := fun j => ∃ t, d.targetAt x.2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active) ⟨l, h⟩
      rw [h4] at ht; cases ht
    · change ENNReal.ofReal ((callerTrace x.2.1 d).length / F05.peelingTime P) = 0
      rw [e1]; simp
    · change |callerPath x.2.1 d P q a - _| ≤ ε
      rw [P661.callerPath_eq]
      have ei : ((d.disk.filling.1 - 1 : ℕ) : ℝ) = d.disk.filling.1 - 1 := by rw [Nat.cast_sub hp]; simp
      fin_cases a
      · show |P661.sidesPath P (P661.callerSides x.2.1 d) q 0 - (d.disk.filling.1 : ℝ) / P * 1| ≤ ε
        rw [path_zero hP, e2]
        show |((d.disk.filling.1 - 1 : ℕ) : ℝ) / P - _| ≤ ε
        rw [ei, show ((d.disk.filling.1 : ℝ) - 1) / P - (d.disk.filling.1 : ℝ) / P * 1 = -(1 / P) by ring, abs_neg,
          abs_of_pos (by positivity)]
        exact hε
      · show |P661.sidesPath P (P661.callerSides x.2.1 d) q 1 - (d.disk.filling.1 : ℝ) / P * (1 - 1)| ≤ ε
        rw [path_one hP, e2]
        have : (0 : ℝ) ≤ ε := le_trans (by positivity) hε
        simpa using this
  | some t =>
    right
    have H : Ready x.2.1 d t := ⟨hI.good.1, hI.good.2, hI.source, ht⟩
    obtain ⟨l, hl, e1, e2, e3⟩ := start_some h3 H h2
    have hq := H.index_lt
    have hq0 := H.index_pos
    have hp' : (0 : ℝ) < d.disk.filling.1 := by exact_mod_cast hp
    refine ⟨⟨l, by omega, fun l' h => by dsimp only; rw [hlab']; exact e1 l' h, _, ?_, by dsimp only; rw [hlab']; exact e2, ?_⟩, ?_⟩
    · exact ⟨by positivity, (div_le_one hp').2 (by exact_mod_cast hq.le)⟩
    · intro a
      have := vec_error hP hε hq0 hq a
      rw [show rootPath (callerTree x.2.1 d P (pairAreaUnit P)) = callerPath x.2.1 d P from rfl, P661.callerPath_eq,
        show P661.sidesPath P (P661.callerSides x.2.1 d) 0 = WithLp.toLp 2
          ![((d.disk.boundary.idxOf t - 1 : ℕ) : ℝ) / P, ((d.disk.filling.1 - d.disk.boundary.idxOf t - 1 : ℕ) : ℝ) / P] by
          rw [P661.sidesPath_apply hP]; simp [e3]]
      exact this
    · have h5 : StepLow x.2.1 d P ε (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) := by push_cast; exact h1 t ht
      have h6 := low_of_steps hP (δ := ((n : ℝ≥0) + 1)⁻¹) (by push_cast; exact hn) h5
      convert h6 using 1
      push_cast
      field_simp
      ring

end finite
end CriticalFK.P1785
