import CriticalFK.P1502Record
import CriticalFK.P578Plan

/-! Fifth piece of the plan for L10.15: a quiet word shows its record and all strict
buffers hold, without an aperture or with the label on the initial wall. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1502
open CriticalFK.I01 CriticalFK.P578

theorem least_gt {K : ℝ} {lo hi : ℕ} {f : ℕ → ℤ} {q : ℤ} (hq : lo ≤ hi ∨ K < q)
    (h : ∀ u, lo ≤ u → u ≤ hi → K < f u) : K < leastOn lo hi f q := by
  unfold leastOn
  split_ifs with hne
  · obtain ⟨u,hu,he⟩ := Finset.exists_mem_eq_inf' hne f
    rw [he]; rw [Finset.mem_Icc] at hu; exact h u hu.1 hu.2
  · rcases hq with hq | hq
    · exact (hne (Finset.nonempty_Icc.2 hq)).elim
    · exact hq

theorem sup_lt {I : Type*} {S : Finset I} {f : I → ℕ} {K : ℝ} (hK : 0 < K)
    (h : ∀ i ∈ S, (f i : ℝ) < K) : ((S.sup f : ℕ) : ℝ) < K := by
  rw [← Nat.lt_ceil, Finset.sup_lt_iff (by simpa using hK)]
  exact fun i hi => Nat.lt_ceil.2 (h i hi)

theorem toNat_gt {K : ℝ} {x : ℤ} (h : K < x) : K < (x.toNat : ℝ) := by
  have : (x : ℝ) ≤ (x.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat x
  linarith

theorem Gap5_of : CriticalFK.P578.Gap5 := by
  intro e d he hk
  obtain ⟨r₀,hr0,hunit⟩ := unit_large 1
  refine ⟨r₀, fun r hr => ?_⟩
  intro P R hR hpl A Gm Gp Z hw hA hZ
  have hP : 1 ≤ P := hunit r hr
  have hr1 : 1 ≤ r := hr0.trans hr
  have hP0 : 0 < P := by linarith
  have hh : e.hasHelper = false := by rcases hk with h | h <;> simp [PassageCase.hasHelper, h]
  have C := cuts hw hA hZ
  obtain ⟨p1,p2,p3,p4,p5⟩ := places he hr1
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
  have r2 : R.before.moves.length = cutLength e r false := hR.2.1
  have r4 : R.after.moves.length = cutLength e r true := hR.2.2.2.1
  have r2' : R.before.moves.length = outerCut e r false - innerCut e r := r2
  have r4' : R.after.moves.length = outerCut e r true - innerCut e r := r4
  have lA : A.length = centre e r - outerCut e r false := hw.1
  have lZ : Z.length = tailLength r := hw.2.1
  have wm := hw.2.2.1.1
  have wp := hw.2.2.2.1
  have hN : A.length + R.before.moves.length + innerCut e r = centre e r := by omega
  have hlen : (mainWord R A Gm Gp Z).length = A.length + R.before.moves.length + innerCut e r +
      innerCut e r + R.after.moves.length + Z.length := by
    simp only [mainWord, List.length_append, block_length, wm, wp]; omega
  refine ⟨fun j hj a => ?_, fun y hy => ?_⟩
  · have := all_small he hP hR r2 r4 C (hlen ▸ hj) a
    linarith
  obtain ⟨y1,-,y3,y4⟩ := hy
  have hrec := record_read he hk hr1 hR hpl hw hA hZ (w := targetedView e r y) y3 y4
  refine ⟨?_, hrec⟩
  -- the path at all times of the word
  set T := y.trace with hT
  have hper : (T.perimeter : ℝ) = y.main.1 := rfl
  have hx : ∀ s ≤ (mainWord R A Gm Gp Z).length, ∀ a, T.path (s : ℤ) a =
      wsum ((mainWord R A Gm Gp Z).take s) a := fun s hs a => trace_path y4 hs a
  have small : ∀ s ≤ (mainWord R A Gm Gp Z).length, ∀ a,
      |(T.path (s : ℤ) a : ℝ)| ≤ (jump e : ℝ) * P / 8 := fun s hs a => by
    rw [hx s hs]; exact all_small he hP hR r2 r4 C (hlen ▸ hs) a
  have central : ∀ s, A.length + R.before.moves.length ≤ s →
      s ≤ centre e r + innerCut e r → ∀ a,
      |(T.path (s : ℤ) a - T.path (centre e r : ℤ) a : ℝ)| < (e.regime.v : ℝ) * P / 10 :=
    fun s h1 h2 a => by
      have := central_small hR C h1 (by omega) a
      rw [hx s (by omega), hx (centre e r) (by omega), ← hN]
      linarith
  have hwid : ∀ s ≤ (mainWord R A Gm Gp Z).length, ∀ s' ≤ (mainWord R A Gm Gp Z).length,
      (jump e : ℝ) * P < T.path (s : ℤ) 0 + T.path (s' : ℤ) 1 + ((T.perimeter : ℝ) - 1) :=
    fun s hs s' hs' => by
      have h1 := abs_le.1 (small s hs 0)
      have h2 := abs_le.1 (small s' hs' 1)
      rw [hper]; linarith [h1.1, h2.1]
  have hlab : (targetedView e r y).label e = T.label (centre e r) e.half.coordinate := by
    unfold PassageView.label; rw [← y3]; rfl
  -- the label is far from both ends during the preparation
  have ends : e.kind = .initialWall → ∀ s ≤ A.length,
      (e.regime.exterior : ℝ) * P + 3 / 2 * ((e.regime.inset : ℝ) * P) <
        ((T.height s - T.label (centre e r) e.half.coordinate : ℤ) : ℝ) ∧
      (e.regime.exterior : ℝ) * P + 3 / 2 * ((e.regime.inset : ℝ) * P) <
        ((T.label (centre e r) e.half.coordinate - T.floor s : ℤ) : ℝ) := by
    intro hi s hs
    have hf := he.2.2.2.2.1 (Or.inr hi)
    have h0 := lead_high he hP hR r2 (by simp [hi]) hf C hs
    rw [hN, ← hx s (by omega), ← hx (centre e r) (by omega)] at h0
    have w1 := hwid s (by omega) (centre e r) (by omega)
    have w2 := hwid (centre e r) (by omega) s (by omega)
    unfold SegmentTrace.label
    rcases (show e.half.coordinate = 0 ∨ e.half.coordinate = 1 by omega) with h | h
    · rw [h] at h0
      rw [ite_eq_left h]
      unfold SegmentTrace.height SegmentTrace.floor
      push_cast
      constructor <;> linarith
    · rw [h] at h0
      rw [ite_eq_right (by simp [h])]
      unfold SegmentTrace.height SegmentTrace.floor
      push_cast
      constructor <;> linarith
  have ap : (targetedView e r y).aperture = ⟨e.kind,0⟩ := by
    change y.aperture e r = _
    unfold TargetedSample.aperture
    rcases hk with hk | hk
    · rw [ite_eq_left hk, hk]
    · have hf := he.2.2.2.2.1 (Or.inr hk)
      have ins : ∀ s ≤ A.length, T.Inside (T.label (centre e r) e.half.coordinate) s := by
        intro s hs
        obtain ⟨a1,a2⟩ := ends hk s hs
        have b1 : (0:ℝ) < ((T.height s - T.label (centre e r) e.half.coordinate : ℤ) : ℝ) := by
          linarith
        have b2 : (0:ℝ) < ((T.label (centre e r) e.half.coordinate - T.floor s : ℤ) : ℝ) := by
          linarith
        have c1 := Int.cast_pos.1 b1
        have c2 := Int.cast_pos.1 b2
        exact ⟨by omega, by omega⟩
      rw [ite_eq_right (by simp [hk]), hf, y3]
      simp only [Bool.false_eq_true, ite_false, Bool.not_false]
      rw [← lA, ← hT]
      unfold SegmentTrace.aperture
      have hl := y4.length_le
      rw [ite_eq_right (by rw [not_or]; exact ⟨not_not.2 (ins _ le_rfl), by omega⟩),
        ite_eq_left rfl]
      dsimp only
      rw [dite_eq_right, hk]
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff]
      intro v hv
      rw [Finset.mem_range] at hv
      exact not_not.2 (ins v hv.le)
  have fits : (targetedView e r y).Fits e := by
    refine ⟨?_, by simp [hh]⟩
    rw [ap]; rcases hk with h | h <;> simp [h]
  have hbig : (e.regime.exterior : ℝ) * P + (e.regime.inset : ℝ) * P <
      ((⌈((e.regime.exterior : ℝ) + e.regime.inset + 1) * P⌉ + 1 : ℤ) : ℝ) := by
    have := Int.le_ceil (((e.regime.exterior : ℝ) + e.regime.inset + 1) * P)
    push_cast; linarith
  have hbase : (targetedView e r y).base = centre e r := y3
  have htr : (targetedView e r y).trace = T := rfl
  change S20.Buffered _ _ _ _ _ _ _
  unfold buffersOf
  rw [ite_eq_right (not_not.2 fits)]
  simp only [hh, hbase, htr, ap, hlab, S20.Buffered, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨by linarith, hP0, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · have hK : 0 < ((e.regime.v : ℝ) / 5 - e.regime.inset) * P := by linarith
    refine sup_lt hK fun j hj => sup_lt hK fun a _ => ?_
    rw [Finset.mem_Icc] at hj
    obtain ⟨s,hs⟩ : ∃ s : ℕ, (centre e r : ℤ) + j = s :=
      ⟨((centre e r : ℤ) + j).toNat, by omega⟩
    rw [hs, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    have := central s (by omega) (by omega) a
    linarith
  · intro i
    have h3 : ((e.regime.exterior : ℝ) + e.regime.inset) * P <
        ((leastOn (centre e r - outerCut e r false) (centre e r + outerCut e r true)
          (fun u => T.height u - T.floor u) 0 - 2 * recordBound e P : ℤ) : ℝ) := by
      have hb : (recordBound e P : ℝ) < e.bound * P + 1 := Nat.ceil_lt_add_one s7.le
      have : (jump e : ℝ) * P < leastOn (centre e r - outerCut e r false)
          (centre e r + outerCut e r true) (fun u => T.height u - T.floor u) 0 := by
        refine least_gt (Or.inl (by omega)) fun u _ hu => ?_
        have := hwid u (by omega) u (by omega)
        unfold SegmentTrace.height SegmentTrace.floor
        push_cast; linarith
      push_cast; linarith
    by_cases hi : i = 3
    · rw [ite_eq_left hi]; exact h3
    rw [ite_eq_right hi]
    rcases hk with hk | hk
    · rw [ite_eq_left hk]; linarith
    have hf := he.2.2.2.2.1 (Or.inr hk)
    simp only [hk, hf, reduceCtorEq, Bool.false_eq_true, ite_false, ite_true, true_or]
    split_ifs
    · exact least_gt (Or.inl (Nat.zero_le _)) fun u _ hu => by
        have := (ends hk u (by omega)).1
        linarith
    · exact least_gt (Or.inl (Nat.zero_le _)) fun u _ hu => by
        have := (ends hk u (by omega)).2
        linarith
    · obtain ⟨a1,a2⟩ := ends hk 0 (Nat.zero_le _)
      rw [Int.cast_min, Int.cast_abs, Int.cast_abs, lt_min_iff]
      rw [Int.cast_sub] at a1 a2
      have b1 := neg_le_abs ((T.label (centre e r) e.half.coordinate - T.height 0 : ℤ) : ℝ)
      have b2 := le_abs_self ((T.label (centre e r) e.half.coordinate - T.floor 0 : ℤ) : ℝ)
      rw [Int.cast_sub] at b1 b2
      push_cast
      constructor <;> linarith
  · intro ht
    have hw' : e.kind = .initialWall := by
      rcases hk with h | h
      · simp [h] at ht
      · exact h
    obtain ⟨a1,a2⟩ := ends hw' 0 (Nat.zero_le _)
    rw [ite_eq_left hw', ite_eq_left hw']
    refine ⟨toNat_gt (by linarith), toNat_gt (by linarith), ?_⟩
    have b1 := toNat_gt hbig
    have b2 := Nat.le_ceil (((e.regime.separation : ℝ) + e.regime.inset) * P)
    push_cast at b1 b2 ⊢
    linarith
  · have h1 : (0:ℝ) < e.regime.eta := by exact_mod_cast he.1.1
    push_cast; positivity
  · push_cast; linarith
  · have hl := y4.length_le
    have h1 : centre e r + outerCut e r true + tailLength r ≤ T.steps.length := by omega
    have h2 : (centre e r : ℝ) + outerCut e r true + tailLength r ≤ T.steps.length := by
      exact_mod_cast h1
    push_cast; linarith

end CriticalFK.P1502
