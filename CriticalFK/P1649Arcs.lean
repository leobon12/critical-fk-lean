import CriticalFK.P1649Read

/-! P1649: an arc of the rim between two marked places is a good interface. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 P965 P873 P1514

variable {X : ℕ → PalmSample} {P : ℕ → ℝ} {h : ℕ} {m : MosaicMarks} {N : Set S12.Address} {n : S12.Address} {A B y : ℕ → ℤ} {v v' : ℕ → ℕ}

/-- `RimM.home` for places up to the length of the rim. -/
theorem RimM.homeZ (C : Ctx X P h m N) (hn : n ∈ N) (H : RimM X P h m n y)
    (hr : ∀ᶠ j in atTop, 0 ≤ y j ∧ y j ≤ rimLen (X j) n ∧ (y j < rimLen (X j) n ∨ 0 < sourceAt (X j) n))
    (hv : ∀ᶠ j in atTop, RimZ (X j) n (y j) (v j)) : Home X P h m n .start v := by
  have lL := C.side hn (isCut_start (h := h)) .left
  have F : ∀ᶠ j in atTop, ∃ R T S : ℕ, Start (X j) n R T S ∧ 0 < T ∧ ∃ c g, Num c R T S (sideLen (X j) n 0 .left) (sideLen (X j) n 0 .right) g (y j) ∧ Lab6 c (X j) n (v j) g := by
    filter_upwards [C.start hn, hr, hv, (C.tgt n hn).1.eventually_gt_atTop 0] with j ⟨_, R, T, S, F⟩ ⟨h1, h2, h3⟩ h4 h5
    rw [F.rim_eq] at h2 h3; rw [F.src_eq] at h3; rw [F.tgt_eq] at h5
    have hT : 0 < T := by exact_mod_cast h5
    exact ⟨R, T, S, F, hT, F.num h1 h2 hT (by omega) h4⟩
  by_cases hS : ∀ᶠ j in atTop, y j = sourceAt (X j) n
  · refine .inr (.inl ?_)
    filter_upwards [hS, F, hr] with j a ⟨R, T, S, F, hT, c, g, h1, h2⟩ ⟨r1, r2, r3⟩
    have hl := F.len; have hc := F.cyc; have h3 := F.hS; have h4 := F.hT
    rw [F.src_eq] at a
    fin_cases c <;> simp only [Num] at h1
    · omega
    · exact h2
    all_goals omega
  have hS' : ∀ᶠ j in atTop, y j ≠ sourceAt (X j) n := by
    have := ((H.lt C (C.source hn)).not.and ((C.source hn).lt C H).not).congr (q := fun j => y j = sourceAt (X j) n) (.of_forall fun j => by
      constructor <;> intro <;> omega)
    exact this.resolve_left hS
  rcases H.lt C (C.target hn) with h1 | h1
  · obtain ⟨hL, hR⟩ := (H.fall C hn).1 h1
    rcases hL.lt C lL with h2 | h2
    · refine .inr (.inr (.inr ⟨.left, _, hL, ?_⟩))
      filter_upwards [hS', F, hr, h1, h2] with j a ⟨R, T, S, F, hT, c, g, k1, k2⟩ ⟨r1, r2, r3⟩ d e
      have hl := F.len; have hc := F.cyc; have h3 := F.hS; have h4 := F.hT
      rw [F.src_eq] at a; rw [F.tgt_eq] at d e ⊢
      change _ < ((sideLen (X j) n 0 .left : ℕ) : ℤ) at e
      fin_cases c <;> simp only [Num] at k1
      · omega
      · omega
      · obtain ⟨k, rfl, k3⟩ : ∃ k : ℕ, (k : ℤ) = g ∧ On (X j) n 0 .left k (v j) := k2
        exact ⟨k, by omega, k3⟩
      all_goals omega
    · refine .inr (.inr (.inr ⟨.right, _, hR, ?_⟩))
      filter_upwards [hS', F, hr, h1, h2] with j a ⟨R, T, S, F, hT, c, g, k1, k2⟩ ⟨r1, r2, r3⟩ d e
      have hl := F.len; have hc := F.cyc; have h3 := F.hS; have h4 := F.hT
      rw [F.src_eq] at a; rw [F.tgt_eq] at d e ⊢; rw [F.rim_eq]
      change ¬ _ < ((sideLen (X j) n 0 .left : ℕ) : ℤ) at e
      fin_cases c <;> simp only [Num] at k1
      · omega
      · omega
      · omega
      · omega
      · omega
      · obtain ⟨k, rfl, k3⟩ : ∃ k : ℕ, (k : ℤ) = g ∧ On (X j) n 0 .right k (v j) := k2
        exact ⟨k, by omega, k3⟩
  rcases (C.target hn).lt C H with h2 | h2
  · obtain ⟨hL, hR⟩ := (H.fall C hn).2 h2
    rcases hL.lt C lL with h3 | h3
    · refine .inr (.inr (.inr ⟨.left, _, hL, ?_⟩))
      filter_upwards [hS', F, hr, h2, h3] with j a ⟨R, T, S, F, hT, c, g, k1, k2⟩ ⟨r1, r2, r3⟩ d e
      have hl := F.len; have hc := F.cyc; have h3 := F.hS; have h4 := F.hT
      rw [F.src_eq] at a; rw [F.tgt_eq] at d e ⊢; rw [F.rim_eq] at e ⊢
      change _ < ((sideLen (X j) n 0 .left : ℕ) : ℤ) at e
      fin_cases c <;> simp only [Num] at k1
      · omega
      · omega
      · omega
      · obtain ⟨k, rfl, k3⟩ : ∃ k : ℕ, (k : ℤ) = g ∧ On (X j) n 0 .left k (v j) := k2
        exact ⟨k, by omega, k3⟩
      all_goals omega
    · refine .inr (.inr (.inr ⟨.right, _, hR, ?_⟩))
      filter_upwards [hS', F, hr, h2, h3] with j a ⟨R, T, S, F, hT, c, g, k1, k2⟩ ⟨r1, r2, r3⟩ d e
      have hl := F.len; have hc := F.cyc; have h3 := F.hS; have h4 := F.hT
      rw [F.src_eq] at a; rw [F.tgt_eq] at d e ⊢; rw [F.rim_eq] at e
      change ¬ _ < ((sideLen (X j) n 0 .left : ℕ) : ℤ) at e
      fin_cases c <;> simp only [Num] at k1
      · omega
      · omega
      · omega
      · omega
      · obtain ⟨k, rfl, k3⟩ : ∃ k : ℕ, (k : ℤ) = g ∧ On (X j) n 0 .right k (v j) := k2
        exact ⟨k, by omega, k3⟩
      · omega
  · refine .inr (.inr (.inl ?_))
    filter_upwards [h1, h2, F, hr] with j a b ⟨R, T, S, F, hT, c, g, k1, k2⟩ ⟨r1, r2, r3⟩
    have hl := F.len; have hc := F.cyc; have h3 := F.hS; have h4 := F.hT
    rw [F.tgt_eq] at a b
    fin_cases c <;> simp only [Num] at k1
    · exact k2
    all_goals omega

/-- **An arc of the rim.** -/
theorem Good.arc (C : Ctx X P h m N) (hn : n ∈ N) (Q : Arc X P h m n A B) {I : ℕ → List ℕ}
    (hI : ∀ᶠ j in atTop, Reads (I j) (A j) (B j) (RimZ (X j) n)) : Good X P h m N I := by
  have L := Q.late C hn
  have own : ∀ {y : ℕ → ℤ}, RimM X P h m n y → (∀ᶠ j in atTop, A j ≤ y j ∧ y j < B j) → ∃ v, Tame X P h m N v ∧ ∀ᶠ j in atTop, RimZ (X j) n (y j) (v j) := by
    intro y hy hb
    have ex : ∀ᶠ j in atTop, ∃ w, RimZ (X j) n (y j) w := by
      filter_upwards [hb, L] with j _ ⟨_, R, T, S, F, _⟩
      have hR : (0 : ℤ) < R := by have := F.hT; omega
      obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (y j) hR.ne')
      have h2 := Int.emod_lt_of_pos (y j) hR
      obtain ⟨w, hw⟩ := F.ex (p := p) (by omega)
      exact ⟨w, p, by rw [F.rim_eq, hp], hw⟩
    let v : ℕ → ℕ := fun j => if h : ∃ w, RimZ (X j) n (y j) w then h.choose else 0
    have hv : ∀ᶠ j in atTop, RimZ (X j) n (y j) (v j) := ex.mono fun j h => by simp only [v, dite_eq_left h]; exact h.choose_spec
    refine ⟨v, ⟨n, hn, Own.of_home C hn isCut_start (hy.homeZ C hn ?_ hv) (hv.mono fun j ⟨p, _, h⟩ => h.bd)⟩, hv⟩
    filter_upwards [hb, L] with j _ ⟨_, R, T, S, F, _⟩
    rw [F.rim_eq, F.src_eq]; omega
  refine Good.of_reads hI ?_ (fun v ⟨a, ha, hv⟩ => Q.mem C hn (tame_loc C ha hv hn isCut_start))
    (fun v v' ⟨a, ha, hv⟩ ⟨a', ha', hv'⟩ => Q.order C hn (tame_loc C ha hv hn isCut_start) (tame_loc C ha' hv' hn isCut_start)
      (tame_pair C ha hv ha' hv' hn isCut_start) (tame_pair C ha' hv' ha hv hn isCut_start)) (Q.first.lt C Q.last) ?_ ?_
  · filter_upwards [L] with j ⟨_, R, T, S, F, _⟩ y y' w _ _ _ _ h1 h2
    exact F.zuniq h1 h2 (by omega) (by omega)
  · exact fun hlt => own Q.first (hlt.mono fun j h => ⟨le_rfl, h⟩)
  · exact fun hlt => own (Q.last.add (-1)) (hlt.mono fun j h => by omega)

/-- An arc read forwards. -/
theorem arc_forward {x : PalmSample} {c} (hc : mosaicCaller x n = some c) {lo hi : ℕ} (hh : hi ≤ c.disk.boundary.length) (h0 : lo ≤ hi) :
    Reads (P965.arc c.disk.boundary id lo hi) lo hi (RimZ x n) := by
  have hR : rimLen x n = c.disk.boundary.length := by simp [rimLen, hc]
  refine ⟨by simp [P965.arc], fun k w hw w' => ?_⟩
  have hk := (List.getElem?_eq_some_iff.1 hw).1
  simp only [P965.arc, List.length_map, List.length_range'] at hk
  have hl : lo + k < c.disk.boundary.length := by omega
  have hw : c.disk.boundary[lo + k]? = some w := by
    simp only [P965.arc, List.getElem?_map, List.getElem?_range' hk, Option.map_some, Nat.one_mul, id, List.getElem?_eq_getElem hl, Option.getD_some] at hw
    rw [List.getElem?_eq_getElem hl]; exact hw
  have hm : ((lo + k : ℕ) : ℤ) % rimLen x n = (lo + k : ℕ) := Int.emod_eq_of_lt (by omega) (by omega)
  constructor
  · rintro ⟨p, h1, c', h2, h3⟩
    cases hc.symm.trans h2
    rw [← Nat.cast_add, hm] at h1
    obtain rfl : p = lo + k := by exact_mod_cast h1
    exact Option.some.inj (hw.symm.trans h3)
  · rintro rfl
    exact ⟨lo + k, by rw [← Nat.cast_add, hm], c, hc, hw⟩

/-- An arc read backwards. -/
theorem arc_backward {x : PalmSample} {c} (hc : mosaicCaller x n = some c) {R lo hi : ℕ} (hR : c.disk.boundary.length = R) (hh : hi ≤ R) (h0 : lo ≤ hi) :
    Reads (P965.arc c.disk.boundary (fun r => (R - r) % R) lo hi).reverse (R - hi + 1) (R - lo + 1) (RimZ x n) := by
  have hR' : rimLen x n = R := by simp [rimLen, hc, hR]
  refine ⟨by simp [P965.arc], fun k w hw w' => ?_⟩
  have hk := (List.getElem?_eq_some_iff.1 hw).1
  simp only [P965.arc, List.length_reverse, List.length_map, List.length_range'] at hk
  rw [List.getElem?_reverse (by simpa [P965.arc] using hk)] at hw
  simp only [P965.arc, List.length_map, List.length_range'] at hw
  have hl : (R - (lo + (hi - lo - 1 - k))) % R < c.disk.boundary.length := by rw [hR]; exact Nat.mod_lt _ (by omega)
  have hw : c.disk.boundary[(R - (lo + (hi - lo - 1 - k))) % R]? = some w := by
    simp only [List.getElem?_map, List.getElem?_range' (show hi - lo - 1 - k < hi - lo by omega), Option.map_some, Nat.one_mul,
      List.getElem?_eq_getElem hl, Option.getD_some] at hw
    rw [List.getElem?_eq_getElem hl]; exact hw
  have hm : ((R : ℤ) - hi + 1 + k) % rimLen x n = ((R - (lo + (hi - lo - 1 - k))) % R : ℕ) := by
    rw [hR']; push_cast; congr 1; omega
  constructor
  · rintro ⟨p, h1, c', h2, h3⟩
    cases hc.symm.trans h2
    rw [hm] at h1
    obtain rfl : p = _ := by exact_mod_cast h1
    exact Option.some.inj (hw.symm.trans h3)
  · rintro rfl
    exact ⟨_, hm.symm, c, hc, hw⟩

end CriticalFK.P1649
