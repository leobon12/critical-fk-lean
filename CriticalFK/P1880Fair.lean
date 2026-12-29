import CriticalFK.P1880Step

/-! P1880: what is used of one caller at finite size; it is kept by stopping, and it gives the condition on the jumps. -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1880
open I01 S08 S48 P1153 P656
open P1294 (jumpSize)

variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {P : ℝ}

/-- Ring balance, small last survivor, bounded duration, different sizes of large jumps. -/
structure Fair (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (P ε : ℝ) (n : ℕ) : Prop where
  ring : ∀ e ∈ callerTrace x c, ∀ side runs, e.step = .face side runs → |(runs.length : ℝ) - runs.sum| < ε * P
  last : ∀ i, (callerTrace x c).length ≤ i → ∀ a : F14.Side, ((P661.callerSides x c i).get a : ℝ) ≤ ε * P
  long : ((callerTrace x c).length : ℝ) ≤ n * F05.peelingTime P
  apart : ∀ i i', i ≠ i' → ε ≤ rise x c P i → ε ≤ rise x c P i' → 1 / ((n : ℝ) + 1) ≤ |rise x c P i - rise x c P i'|

theorem Fair.mono (hP : 1 < P) {ε : ℝ} {n n' : ℕ} (h : n ≤ n') (H : Fair x c P ε n) : Fair x c P ε n' where
  ring := H.ring
  last := H.last
  long := H.long.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (P163.clock_pos hP).le)
  apart i i' a b c := le_trans (by have : (n : ℝ) ≤ n' := by exact_mod_cast h
                                   gcongr) (H.apart i i' a b c)

theorem Fair.stop (hc : CallerValid c) {ε : ℝ} {n l : ℕ} {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) (h : Fair x c P ε n) {t : ℕ}
    (hd : (P1291.stopped c z).target x = some t) : Fair x (P1291.stopped c z) P ε n := by
  obtain ⟨h1, -⟩ := P1291.stopped_trace hc hz hd
  have h2 := P1291.stopped_sides hc hz hd
  have h3 : ∀ i, rise x (P1291.stopped c z) P i = rise x c P (l + i) := fun i => by
    unfold rise sum; rw [h2, h2, add_assoc]
  refine ⟨fun e he => h.ring e ?_, fun i hi a => ?_, le_trans ?_ h.long, fun i i' hne a b => ?_⟩
  · rw [h1] at he; exact List.mem_of_mem_drop he
  · rw [h2]
    rw [h1, List.length_drop] at hi
    exact h.last _ (by omega) a
  · rw [h1, List.length_drop]; exact_mod_cast Nat.sub_le _ _
  · rw [h3] at a b ⊢
    rw [h3]
    exact h.apart _ _ (by omega) a b

/-- The last survivor is small. -/
theorem Fair.rest {ε : ℝ} {n : ℕ} (h : Fair x c P ε n) {d} (hd : terminalCaller x c = some d) :
    (d.disk.filling.1 : ℝ) ≤ 2 * (ε * P) + 2 := by
  have key : d.disk.filling.1 ≤ (P661.callerSides x c (callerTrace x c).length).left +
      (P661.callerSides x c (callerTrace x c).length).right + 2 := by
    by_cases h0 : callerTrace x c = []
    · have h1 : d.disk = c.disk := by
        unfold terminalCaller at hd
        cases ht : c.target x with
        | none => simp [ht] at hd
        | some t =>
          simp only [ht, Option.bind_eq_bind, Option.bind_some, h0, List.getLast?_nil, Option.map_none, Option.getD_none] at hd
          split_ifs at hd
          cases hd; rfl
      have h2 : P661.callerSides x c (callerTrace x c).length = callerSplit x c := by
        unfold P661.callerSides; rw [h0]; simp
      rw [h1, h2, ← boundary_length]
      exact (P873.frame_lengths _ _ _).2
    · have h1 := P910.terminal_perimeter hd h0
      have h2 := P661.callerSides_run x c (callerTrace x c).length
      rw [List.take_of_length_le (by simp [callerSteps])] at h2
      rw [h2] at h1
      simp only [Option.map_some, Option.getD_some, SideLengths.perimeter] at h1
      omega
  have a1 := h.last _ le_rfl .left
  have a2 := h.last _ le_rfl .right
  have : (d.disk.filling.1 : ℝ) ≤ (P661.callerSides x c (callerTrace x c).length).left +
      (P661.callerSides x c (callerTrace x c).length).right + 2 := by exact_mod_cast key
  simp only [SideLengths.get] at a1 a2
  linarith

/-- **The child of number i** at finite size. -/
theorem Fair.spec (hP : 1 < P) {ε : ℝ} (hε : 2 / P ≤ ε) {n : ℕ} (h : Fair x c P ε n) {i : ℕ} {d}
    (hd : (callerChildren x c)[i]? = some d) : Spec i (n + 1) (4 * ε) (callerPath x c P, (d.disk.filling.1 : ℝ) / P) := by
  have hP0 : 0 < P := by linarith
  have hT := P163.clock_pos hP
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have near : ∀ {i' : ℕ} {e}, (callerTrace x c)[i']? = some e → |rise x c P i' - (e.child.filling.1 : ℝ) / P| ≤ 2 * ε := fun he =>
    (rise_child hP0 hε0.le he (h.ring _ (List.mem_of_getElem? he))).trans (by linarith)
  obtain ⟨c1, c2⟩ := sorted_count hd
  constructor
  · intro hbig
    dsimp only at hbig
    rw [count_split (fun m => d.disk.filling.1 ≤ m)] at c1
    have h0 : (terminalCaller x c).toList.countP (fun a => decide (d.disk.filling.1 ≤ a.disk.filling.1)) = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      have h1 := h.rest (Option.mem_toList.1 ha)
      rw [decide_eq_true_iff, not_le]
      have h2 : 3 * (4 * ε) * P ≤ d.disk.filling.1 := (le_div_iff₀ hP0).1 hbig
      have h3 : 2 ≤ ε * P := (div_le_iff₀ hP0).1 hε
      have h4 : 0 < ε * P := by positivity
      have : (a.disk.filling.1 : ℝ) < d.disk.filling.1 := by nlinarith
      exact_mod_cast this
    rw [h0, add_zero] at c1
    obtain ⟨s, s1, s2⟩ := count_set (callerTrace x c) (fun e => decide (d.disk.filling.1 ≤ e.child.filling.1))
    rw [← s1] at c1
    obtain ⟨s', s3, s4⟩ := Finset.exists_subset_card_eq c1
    refine ⟨s'.map ⟨tick P, tick_inj hP⟩, by rw [Finset.card_map, s4], fun τ hτ => ?_⟩
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hτ
    obtain ⟨e, he, hq⟩ := s2 i' (s3 hi')
    change _ ≤ jumpSize (callerPath x c P) (tick P i')
    rw [size_tick hP]
    have h5 : (d.disk.filling.1 : ℝ) / P ≤ e.child.filling.1 / P :=
      div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hq) hP0.le
    have := (abs_le.1 (near he)).1
    dsimp only; linarith
  · intro s hs
    dsimp only at hs
    rw [count_split (fun m => d.disk.filling.1 < m)] at c2
    have h1 : ∀ τ ∈ s, ∃ i' < (callerTrace x c).length, τ = tick P i' := fun τ hτ => size_pos hP (by
      have h2 := hs τ hτ
      have h3 : (0 : ℝ) ≤ (d.disk.filling.1 : ℝ) / P := by positivity
      exact ne_of_gt (by linarith))
    choose! g g1 g2 using h1
    have hinj : InjOn g s := fun τ hτ τ' hτ' he => by rw [g2 τ hτ, g2 τ' hτ', he]
    rw [← Finset.card_image_of_injOn hinj]
    refine (P1665.count_at (callerTrace x c) (fun e => decide (d.disk.filling.1 < e.child.filling.1)) 0 _ fun i' hi' => ?_).trans
      ((Nat.le_add_right _ _).trans c2)
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hi'
    refine ⟨Nat.zero_le _, _, List.getElem?_eq_getElem (g1 τ hτ), decide_eq_true ?_⟩
    have h2 := hs τ hτ
    rw [g2 τ hτ, size_tick hP] at h2
    have h3 := (abs_le.1 (near (List.getElem?_eq_getElem (g1 τ hτ)))).2
    have h4 : (d.disk.filling.1 : ℝ) / P < ((callerTrace x c)[g τ]'(g1 τ hτ)).child.filling.1 / P := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hP0).1 h4
  · intro σ τ hne h1 h2
    dsimp only at h1 h2 ⊢
    obtain ⟨i1, -, rfl⟩ := size_pos hP (ne_of_gt (show 0 < jumpSize (callerPath x c P) σ by linarith))
    obtain ⟨i2, -, rfl⟩ := size_pos hP (ne_of_gt (show 0 < jumpSize (callerPath x c P) τ by linarith))
    rw [size_tick hP] at h1 h2 ⊢
    rw [size_tick hP]
    refine le_trans ?_ (h.apart i1 i2 (fun he => hne (by rw [he])) (by linarith) (by linarith))
    push_cast; gcongr; linarith
  · intro τ hτ
    by_contra h0
    obtain ⟨i', hi', rfl⟩ := size_pos hP h0
    rw [tick_coe hP, le_div_iff₀ hT] at hτ
    have h1 : (i' : ℝ) + 1 ≤ (callerTrace x c).length := by exact_mod_cast hi'
    push_cast at hτ
    nlinarith [h.long]

end CriticalFK.P1880
