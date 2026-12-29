import CriticalFK.P1394Disk

/-! P1394 (Gap6 of the plan P575): what one finite sample shows behind a protected aperture. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1394
open I01 F14 S19 P587 S20 P580

variable {d : ℕ} {z : HelperSample} {t : Fin d → ℤ} {r P : ℝ} {a : Fin d} {i : Fin 2} {past : Bool}

theorem seed_read {y : ℕ} (hA : ¬ ((readAperture z t r a i past).kind = .none ∨
      (readAperture z t r a i past).kind = .initialWall))
    (hy : z.trace.apertureSlot (readAperture z t r a i past).step (z.trace.label (t a).toNat i) = some y)
    (k : ℕ) : (helperReading z t r P a i past k).seedDistance =
      seedDist z t (readAperture z t r a i past).step y k / ENNReal.ofReal P := by
  unfold readAperture at hA hy ⊢
  unfold helperReading seedDist
  dsimp only
  rw [ite_eq_right hA, hy]
  dsimp only
  generalize seedSlot z t _ k = o
  cases o with
  | none => rw [ENNReal.top_div]; simp; cases chargeAt z t r a i past k <;> rfl
  | some x => cases chargeAt z t r a i past k <;> rfl

theorem charge_read {k : ℕ} {q : Charge} (h : chargeAt z t r a i past k = some q) :
    (helperReading z t r P a i past k).available = true ∧
    (helperReading z t r P a i past k).perimeter = (q.run.filling.1 : ℝ≥0∞) / ENNReal.ofReal P ∧
    (helperReading z t r P a i past k).offset = (((q.offset : ℝ) / P : ℝ) : EReal) := by
  obtain ⟨h1,h2,h3,-⟩ := charge_data h
  rw [h1] at h2 h3
  unfold readAperture at h2 h3
  unfold helperReading
  dsimp only
  rw [ite_eq_right h2, h3]
  dsimp only
  rw [h]
  exact ⟨rfl,rfl,rfl⟩

/-- The prescription which asks for the target itself. -/
theorem own_seed (u : ℕ) : seedSlot z t u (2*a.val + i.val) =
    z.trace.apertureSlot u (z.trace.label (t a).toNat i) := by
  have h1 : (2*a.val + i.val) / 2 = a.val := by omega
  have h2 : (if (2*a.val + i.val) % 2 = 0 then (0:Fin 2) else 1) = i := by
    split_ifs with h <;> omega
  unfold seedSlot
  rw [dite_eq_left (by omega : (2*a.val + i.val) / 2 < d), h2]
  congr 4
  exact Fin.ext h1

/-- Every slot of a label is a slot of the disk. -/
theorem slot_lt {u y : ℕ} {H : ℤ} (h : z.trace.apertureSlot u H = some y) : y < (z.trace.fillingAt u).1 := by
  cases hx : z.trace.steps[u]?.map Prod.fst with
  | none =>
    unfold SegmentTrace.apertureSlot at h
    rw [hx] at h
    dsimp only at h
    split_ifs at h with h1
    obtain ⟨rfl,h1,h2⟩ := h1
    obtain rfl := Option.some.inj h
    have hv : ValidWord z.trace.perimeter (z.trace.steps.map Prod.fst) := by
      change ValidWord (balancedTrace z.main.code).perimeter ((balancedTrace z.main.code).steps.map Prod.fst)
      rw [P574.trace_word]; exact run_valid _ _ _ (code_facts z.main.disk.1 z.main.disk.2).1
    have hw := width z.trace hv le_rfl
    have hJ : (z.trace.fillingAt z.trace.steps.length).1 =
        endPerimeter z.trace.perimeter (z.trace.steps.map Prod.fst) := by
      refine (disk_perimeter z.main z.trace.steps.length).trans ?_
      change childPerimeter z.trace.perimeter (z.trace.steps.map Prod.fst) z.trace.steps.length = _
      conv_lhs => rw [← List.length_map (f := Prod.fst) (as := z.trace.steps)]
      exact child_end _ _
    rw [List.take_of_length_le (by simp), ← hJ] at hw
    omega
  | some x =>
    have hc : (z.trace.fillingAt u).1 = x.child := child_size z.main rfl hx
    rw [hc]
    unfold SegmentTrace.apertureSlot at h
    rw [hx] at h
    rcases x with ⟨side,j⟩ | ⟨side,runs⟩ <;> cases side <;> dsimp only at h <;> split_ifs at h with h1 <;>
      obtain rfl := Option.some.inj h <;> simp only [Step.child]
    · omega
    · omega
    · exact Nat.mod_lt _ h1.1
    · rw [← List.sum_reverse] at h1 ⊢
      exact Nat.mod_lt _ h1.1

theorem seed_lt {u k x : ℕ} (h : seedSlot z t u k = some x) : x < (z.trace.fillingAt u).1 := by
  unfold seedSlot at h
  split_ifs at h <;> exact slot_lt h

/-- Behind a protected aperture the disk is large and has a slot for the target. -/
theorem protected_disk {K : ℕ} {D : ℝ} (hr : 1 ≤ r) (hP : 1 ≤ P) (hD : 3 ≤ D)
    (hkind : (apertureReading z t r P a i past).kind ≠ .initialWall)
    (hmargin : ENNReal.ofReal (D+2) < (apertureReading z t r P a i past).margin K)
    (hcross : ENNReal.ofReal (K+3) < (apertureReading z t r P a i past).crossing)
    (hgood : ∀ u side runs, z.trace.steps[u]?.map Prod.fst = some (.face side runs) →
      u + 1 < z.trace.steps.length → runs ∉ P394.badChunks D 1 P) :
    ¬ ((readAperture z t r a i past).kind = .none ∨ (readAperture z t r a i past).kind = .initialWall) ∧
    ∃ y, z.trace.apertureSlot (readAperture z t r a i past).step (z.trace.label (t a).toNat i) = some y ∧
      y < (z.trace.fillingAt (readAperture z t r a i past).step).1 ∧
      (D-2)*P ≤ (z.trace.fillingAt (readAperture z t r a i past).step).1 := by
  have hP0 : 0 < P := by linarith
  have hr0 : 0 < r := by linarith
  have hK : (0:ℝ) ≤ K := Nat.cast_nonneg K
  obtain ⟨hk,hclear⟩ := margin_clear hP0 hmargin
  have hwall : ¬ ((readAperture z t r a i past).kind = .none ∨
      (readAperture z t r a i past).kind = .initialWall) := by
    rintro (h | h)
    · exact hk h
    · exact hkind h
  refine ⟨hwall,?_⟩
  have hfar : (K+3)*r < |((t a).toNat : ℝ) - (readAperture z t r a i past).step| := by
    have h : ENNReal.ofReal (K+3) < ENNReal.ofReal |((t a).toNat : ℝ) -
      (readAperture z t r a i past).step| / ENNReal.ofReal r := hcross
    exact div_lt hr0 h
  have hclear' : ∀ u ≤ z.trace.steps.length,
      (if past then (readAperture z t r a i past).step ≤ u ∧ (u:ℝ) + (K+1)*r ≤ (t a).toNat
        else ((t a).toNat:ℝ) + (K+1)*r ≤ u ∧ u ≤ (readAperture z t r a i past).step+1) →
      (D+2)*P < |((z.trace.height u - z.trace.label (t a).toNat i : ℤ) : ℝ)| ∧
        (D+2)*P < |((z.trace.label (t a).toNat i - z.trace.floor u : ℤ) : ℝ)| := hclear
  have hDP : (3:ℝ) ≤ D*P := by nlinarith
  have hN1 := Nat.floor_le (show (0:ℝ) ≤ D*P by linarith)
  have hN2 := Nat.lt_floor_add_one (D*P)
  set N := ⌊D*P⌋₊ with hN
  have hB : (N:ℝ) + 2 ≤ (D+2)*P := by nlinarith
  have hNP : (D-2)*P ≤ N - P := by nlinarith
  have hceil := Nat.ceil_lt_add_one hr0.le
  have hKr : 0 ≤ K*r := mul_nonneg hK hr0.le
  have hready : readAperture z t r a i past = z.trace.aperture (z.trace.label (t a).toNat i) past
    (if past then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊) := rfl
  generalize readAperture z t r a i past = A at *
  generalize z.trace.label (t a).toNat i = H at *
  have hstep : ∀ {u : ℕ} (hu : u < z.trace.steps.length),
      z.trace.steps[u]?.map Prod.fst = some (z.trace.steps[u].1) := by
    intro u hu
    rw [List.getElem?_eq_getElem hu]; rfl
  cases past with
  | true =>
    simp only [ite_true] at hready hclear'
    have hc := aperture_past_cases z.trace (H := H) ((t a).toNat - ⌈r⌉₊)
    rw [← hready] at hc
    rcases hc with h | ⟨h,-⟩ | ⟨-,h1,h2,h3,h4⟩
    · exact absurd (Or.inl h) hwall
    · exact absurd (Or.inr h) hwall
    have hle : (A.step:ℝ) ≤ (t a).toNat := by exact_mod_cast (by omega : A.step ≤ (t a).toNat)
    rw [abs_of_nonneg (by linarith)] at hfar
    have h5 : A.step + 1 + ⌈r⌉₊ < (t a).toNat := by
      have : ((A.step + 1 + ⌈r⌉₊ : ℕ):ℝ) < (t a).toNat := by push_cast; nlinarith
      exact_mod_cast this
    have hlast : A.step + 1 < z.trace.steps.length := by omega
    obtain ⟨y,g1,g2,g3⟩ := ring_disk z.main rfl hB (hstep (u := A.step) (by omega))
      (hclear' A.step (by omega) ⟨le_rfl,by nlinarith⟩)
      (hclear' (A.step+1) hlast.le ⟨by omega,by push_cast; nlinarith⟩) (ε := P) (by nlinarith)
      (fun side runs hx l hl x y hxy hyl hlen => by
        have := good_chunk hl (hgood A.step side runs (by rw [← hx]; exact hstep (by omega)) hlast) hxy hyl (by
          have : ((y-x : ℕ) : ℝ) ≤ N := by exact_mod_cast hlen
          linarith)
        rwa [one_mul] at this) h3 (h4 _ (by omega) (by omega))
    exact ⟨y,g1,g2,hNP.trans g3⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hready hclear'
    have hc := aperture_future_cases z.trace (H := H) ((t a).toNat + ⌈r⌉₊)
    rw [← hready] at hc
    have hge : ∀ {u : ℕ}, (t a).toNat + ⌈r⌉₊ ≤ A.step → A.step ≤ u →
        ((t a).toNat:ℝ) + (K+1)*r ≤ u := by
      intro u h1 h2
      have h3 : ((t a).toNat:ℝ) ≤ A.step := by exact_mod_cast (by omega : (t a).toNat ≤ A.step)
      have h4 : (A.step:ℝ) ≤ u := by exact_mod_cast h2
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hfar
      nlinarith
    rcases hc with h | ⟨-,h1,h2,h3⟩ | ⟨-,h1,h2,h3,h4⟩
    · exact absurd (Or.inl h) hwall
    · have h5 := hclear' A.step h1.le ⟨hge (by omega) le_rfl,by omega⟩
      have h6 := h3 A.step (by omega) h1.le
      rw [h1] at h5 h6 ⊢
      obtain ⟨y,g1,g2,g3⟩ := survivor_disk z.main rfl hB h5 h6
      have g3' : (N:ℝ) ≤ (z.trace.fillingAt z.trace.steps.length).1 := by exact_mod_cast g3
      exact ⟨y,g1,g2,by linarith⟩
    · obtain ⟨y,g1,g2,g3⟩ := loss_disk z.main rfl hB (hstep h2)
        (hclear' A.step h2.le ⟨hge h1 le_rfl,by omega⟩)
        (hclear' (A.step+1) h2 ⟨hge h1 (by omega),le_rfl⟩) (h4 _ h1 le_rfl) h3
      have g3' : (N:ℝ) ≤ (z.trace.fillingAt A.step).1 := by exact_mod_cast g3
      exact ⟨y,g1,g2,by linarith⟩

/-- A prescription close to the target, with no earlier consumption near it, is available. -/
theorem helper_ready {y κ M : ℕ} {ε : ℝ} (hP : 1 ≤ P) (hM : 2 ≤ M) (hε : ε ≤ 1)
    (hA : ¬ ((readAperture z t r a i past).kind = .none ∨ (readAperture z t r a i past).kind = .initialWall))
    (hy : z.trace.apertureSlot (readAperture z t r a i past).step (z.trace.label (t a).toNat i) = some y)
    (hyJ : y < (z.trace.fillingAt (readAperture z t r a i past).step).1)
    (hJ : (2*M+1)*P ≤ (z.trace.fillingAt (readAperture z t r a i past).step).1)
    (hseed : (helperReading z t r P a i past κ).seedDistance < ENNReal.ofReal ε)
    (hcons : ∀ k < κ, ENNReal.ofReal (2*M) < (helperReading z t r P a i past k).consumption) :
    (helperReading z t r P a i past κ).available = true ∧
    ((M:ℕ):ℝ≥0∞) ≤ (helperReading z t r P a i past κ).perimeter ∧
    ∃ v : ℝ, |v| ≤ ε ∧ (helperReading z t r P a i past κ).offset = (v : EReal) := by
  have hP0 : 0 < P := by linarith
  have hM' : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hf1 := Nat.floor_le (show (0:ℝ) ≤ M*P by positivity)
  have hf2 := Nat.lt_floor_add_one (M*P)
  set K := ⌊(M:ℝ)*P⌋₊ with hK
  rw [seed_read hA hy] at hseed
  unfold seedDist at hseed
  cases hx : seedSlot z t (readAperture z t r a i past).step κ with
  | none => rw [hx] at hseed; simp [ENNReal.top_div] at hseed
  | some x₀ =>
    rw [hx] at hseed
    have hsep := lt_div hP0 hseed
    have hU := untouched_of (z.trace.fillingAt (readAperture z t r a i past).step)
      (seedSlot z t (readAperture z t r a i past).step)
      (fun k => (runTape z d (readAperture z t r a i past).step k).coins) (κ := κ) (M := 2*K) hyJ
      (fun k hk x hxJ h5 h6 => by
        have h7 := hcons k hk
        rw [consumption_read hA hy] at h7
        have h8 := div_lt hP0 (h7.trans_le (ENNReal.div_le_div_right (iInf₂_le x ⟨hxJ,h5,h6⟩) _))
        push_cast; linarith)
    obtain ⟨q,hq,h1,h2⟩ := charge_near (M := K) hA hy hyJ (by
        have : (2*(K:ℝ)) < (z.trace.fillingAt (readAperture z t r a i past).step).1 := by nlinarith
        exact_mod_cast this) hx (seed_lt hx) hsep.le (by nlinarith) hU
    obtain ⟨g1,g2,g3⟩ := charge_read (P := P) hq
    refine ⟨g1,?_,_,?_,g3⟩
    · rw [g2, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hP0).ne') (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (2*(K:ℝ)) < q.run.filling.1 := by exact_mod_cast h1
      nlinarith
    · rw [abs_div, abs_of_pos hP0]
      exact (div_le_iff₀ hP0).2 h2

end CriticalFK.P1394
