import CriticalFK.P489Follow
import CriticalFK.P489Disc

/-! P489: **the links of the discovered rings are short.** The outer end is an occurrence of the next state, the inner
end a slot of the inside; at a jump both run through the same aperture (`RingDiscrepancy`). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S03 S08 S09 S48 P187 F14 R I01

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {𝒱 : Ultrafilter ℕ}

/-- The two ends of the link number `m` of the ring step `s`. -/
def LinkAt (V : Vals T ω L) (n s : ℕ) (t : F14.Side) (runs : List ℕ) (m : ℕ) (x y : ℂ) : Prop :=
  ∃ P a', (L.word n)[s]? = some (.face t runs) ∧ (L.pieces n)[s]? = some P ∧ 0 < runs.length ∧ 1 ≤ m ∧ m ≤ (runWord t runs).length ∧
    Occ L n (s+1) (outOcc (V.c n s) runs.length (ct (runWord t runs) true m - 1) t) a' ∧ x = V.f n a' ∧
    y = sv P.filling.2 (V.g n s P) (pt T ω L n s) (P.filling.1 + 1 - ct (runWord t runs) false m)

theorem out_ge (c : SideLengths) {n k : ℕ} (h : k + 1 ≤ n) (t : F14.Side) : c.get (outOcc c n k t).side ≤ (outOcc c n k t).height := by
  cases t <;> simp only [outOcc] <;> split_ifs <;> simp only [SideLengths.get] <;> omega

/-- The links of the ring of a jump. -/
theorem Vals.link_jump (V : Vals T ω L) (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) {j : ℕ} {d : S05.PinchDisk S05.D}
    (hj : T.piece ω j = some d) {s m : ℕ → ℕ} {t : ℕ → F14.Side} {runs : ℕ → List ℕ} (hs' : ∀ᶠ n in 𝒱, L.step j n = s n)
    {H l} (F : Fr T ω L 𝒱 H l) {q : Bool} (hat : AtS L 𝒱 H l (fun n => s n + 1) d.time q) {a₂ : F14.Side} {h₂ : ℝ}
    (B : PosAt T ω L 𝒱 (fun n => s n + 1) (fun n => outOcc (V.c n (s n)) (runs n).length (ct (runWord (t n) (runs n)) true (m n) - 1) (t n))
      d.time q a₂ h₂) {x y : ℕ → ℂ} (hx : ∀ᶠ n in 𝒱, LinkAt V n (s n) (t n) (runs n) (m n) (x n) (y n)) :
    Tendsto y 𝒱 (𝓝 (Bstate (T.branch ω) (cs a₂) d.time q h₂)) := by
  have hb : LabelInput (T.branch ω) := hL.2.2.2.1.2.2.1
  obtain ⟨a', -, hJ⟩ := exists_isJ hL.2.2.2.1 hj
  obtain ⟨a', rfl⟩ := exists_cs a'
  obtain ⟨j1, j2, j3, j4⟩ := jump_lims hL hj hJ
  have hP : ∀ n, (0 : ℝ) < L.size n := fun n => zero_lt_one.trans (size_one hL n)
  have hP0 : Tendsto (fun n => 1 / (L.size n : ℝ)) 𝒱 (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (size_lim hL)).mono_left h𝒱
  -- the side of the ring is the side of the jump
  have ht : ∀ᶠ n in 𝒱, t n = a' := by
    filter_upwards [hs', hx, h𝒱 j4] with n e1 ⟨P, _, e2, _⟩ ⟨s₀, e8, e9, _⟩
    rw [e1, e2] at e8
    obtain rfl := Option.some.inj e8
    exact e9
  -- the number of the links
  have hsub : S07.sidePath (T.path ω) (cs a') d.time - S07.sideLeft (T.path ω) (cs a') d.time = S07.sideJump (T.path ω) (cs a') d.time := rfl
  have hnum : Tendsto (fun n => ((runs n).length : ℝ) / L.size n) 𝒱 (𝓝 (S07.sideJump (T.path ω) (cs a') d.time)) := by
    have h1 := ((j3.sub j2).mono_left h𝒱).add (hP0.const_mul 2)
    rw [mul_zero, add_zero, hsub] at h1
    refine h1.congr' ?_
    filter_upwards [hs', hx, ht] with n e1 ⟨P, _, e2, _⟩ e3
    rw [e1, hs_succ e2, e3]
    simp only [Step.side, Step.increment, ite_true]
    have := (hP n).ne'
    push_cast; field_simp; ring
  have hJ0 : 0 < S07.sideJump (T.path ω) (cs a') d.time :=
    lt_of_le_of_ne (ge_of_tendsto' hnum fun n => div_nonneg (Nat.cast_nonneg _) (hP n).le) (Ne.symm hJ.jump.2.2)
  have hpos : d.positive = true := hJ.pos.2 hJ0
  have p1 : d.perimeter = S07.sidePath (T.path ω) (cs a') d.time - S07.sideLeft (T.path ω) (cs a') d.time := (hJ.posi hpos).1
  have hp0 := hJ.jordan.1
  have hper : S07.sideJump (T.path ω) (cs a') d.time = d.perimeter := p1.symm
  rw [hper] at hnum
  -- the state is the one after the jump
  obtain rfl : q = true := by
    have e1 := tendsto_nhds_unique (F.at_limit hat a') ((j3.mono_left h𝒱).congr' (hs'.mono fun n e => by rw [e]; rfl))
    cases q
    · exact absurd (sub_eq_zero.2 e1.symm) hJ.jump.2.2
    · rfl
  -- counts
  have hinv : Tendsto (fun n => 1 / ((runs n).length : ℝ)) 𝒱 (𝓝 0) := by
    have := hP0.div hnum hp0.ne'
    rw [zero_div] at this
    refine this.congr' ?_
    filter_upwards [hx] with n ⟨P, _, _, _, e0, _⟩
    have h1 := (hP n).ne'
    have h2 : ((runs n).length : ℝ) ≠ 0 := by exact_mod_cast e0.ne'
    dsimp only [Pi.div_apply]
    field_simp
  let tt : ℕ → ℕ := fun n => ct (runWord (t n) (runs n)) true (m n)
  let ff : ℕ → ℕ := fun n => ct (runWord (t n) (runs n)) false (m n)
  have htt : ∀ᶠ n in 𝒱, 1 ≤ tt n ∧ tt n ≤ (runs n).length ∧ ff n ≤ (runs n).sum := by
    filter_upwards [hx] with n ⟨P, _, _, _, e0, e1, e2, _⟩
    have := link_ct (t := t n) e0 e1 e2
    exact ⟨this.1, this.2, by rw [← run_false (t n) (runs n)]; exact ct_mono _ _ e2⟩
  obtain ⟨ρ, hρ, hlim⟩ : ∃ ρ ∈ Icc (0 : ℝ) 1, Tendsto (fun n => (tt n : ℝ) / (runs n).length) 𝒱 (𝓝 ρ) := by
    obtain ⟨ρ, h1, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds (𝒱.map fun n => (tt n : ℝ) / (runs n).length) (by
      simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      filter_upwards [htt] with n h
      exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast h.2.1) (Nat.cast_nonneg _)⟩)
    exact ⟨ρ, h1, h2⟩
  have hdisc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in 𝒱, 0 < (runs n).length ∧ ¬ RingDiscrepancy (runs n) ε := by
    intro ε hε
    filter_upwards [hs', hx, h𝒱 (jump_near hL hj hJ hε)] with n e1 ⟨P, _, e2, _, e0, _⟩ ⟨s₀, c, e8, _, _, _, _, _, _, _, e9⟩
    rw [e1, e2] at e8
    obtain rfl := Option.some.inj e8
    exact ⟨e0, e9⟩
  have near : ∀ (u : ℕ → ℕ), (∀ᶠ n in 𝒱, u n ≤ (runWord (t n) (runs n)).length) → Tendsto (fun n =>
      (ct (runWord (t n) (runs n)) false (u n) : ℝ) / (runs n).length - (ct (runWord (t n) (runs n)) true (u n) : ℝ) / (runs n).length) 𝒱 (𝓝 0) := by
    intro u hu
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hu, hdisc (ε / 4) (by positivity), hinv.eventually (gt_mem_nhds (half_pos hε))] with n e1 ⟨e2, e3⟩ e4
    rw [Real.dist_eq, sub_zero]
    exact (ring_counts e3 (t n) e2 e1).trans_lt (by linarith)
  have hff : Tendsto (fun n => (ff n : ℝ) / (runs n).length) 𝒱 (𝓝 ρ) := by
    have := (near m (hx.mono fun n ⟨P, _, _, _, _, _, e2, _⟩ => e2)).add hlim
    rw [zero_add] at this
    exact this.congr fun n => by simp only [tt, ff]; ring
  have hsum : Tendsto (fun n => ((runs n).sum : ℝ) / (runs n).length) 𝒱 (𝓝 1) := by
    have := (near (fun n => (runWord (t n) (runs n)).length) (.of_forall fun n => le_rfl)).add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [hx] with n ⟨P, _, _, _, e0, _⟩
    have h2 : ((runs n).length : ℝ) ≠ 0 := by exact_mod_cast e0.ne'
    rw [run_true, run_false, div_self h2]; ring
  -- the inner end
  have hy : Tendsto y 𝒱 (𝓝 (T.map ω j ((T.disk (T.shift j ω)).label (1 - ρ)))) := by
    refine V.slot_limit hL h𝒱 hj hs' (k := fun n => (runs n).sum) (idx := fun n => (runs n).sum + 1 - ff n) ?_ ?_
    · filter_upwards [hx] with n ⟨P, _, e2, e3, _, _, _, _, _, e7⟩
      have hc : P.filling.1 = (runs n).sum := (V.fill n).child _ _ _ e3 e2
      exact ⟨P, e3, hc, by rw [e7]; exact congrArg (fun k => sv P.filling.2 (V.g n (s n) P) (pt T ω L n (s n)) (k + 1 - ff n)) hc⟩
    · have h1 := ((hsum.add hinv).sub hff).div hsum one_ne_zero
      rw [add_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [hx, htt, hsum.eventually (lt_mem_nhds one_half_lt_one)] with n ⟨P, _, _, _, e0, _⟩ e1 e2
      have h2 : ((runs n).length : ℝ) ≠ 0 := by exact_mod_cast e0.ne'
      have h3 : ((runs n).sum : ℝ) ≠ 0 := fun h => by rw [h] at e2; norm_num at e2
      dsimp only [Pi.div_apply]
      rw [Nat.cast_sub (by omega)]
      push_cast; field_simp
  obtain ⟨-, -, -, hmap, -⟩ := hL.2.2.2.1.2.2.2.2.2.2.2.2.2.1 j d hj
  set u : ℝ := if a' = .left then 1 - ρ else ρ with hu
  have hu1 : u ∈ Icc (0 : ℝ) 1 := by rw [hu]; split_ifs <;> constructor <;> linarith [hρ.1, hρ.2]
  have hy' : Tendsto y 𝒱 (𝓝 (d.image (u * d.perimeter))) := by
    have hm := hmap u hu1
    rw [← hm]
    cases a' with
    | left =>
      have hf : forward d = true := by unfold forward; rw [← hJ.side, hpos]; rfl
      rw [hf]; simp only [ite_true]
      rw [hu, ite_eq_left rfl]; exact hy
    | right =>
      have hf : forward d = false := by unfold forward; rw [← hJ.side, hpos]; rfl
      rw [hf]; simp only [Bool.false_eq_true, ite_false]
      rw [hu, ite_eq_right (by simp)]
      have := P91.label_add_one (T.disk (T.shift j ω)).length (T.disk (T.shift j ω)).1.2 (-ρ)
      have e : (T.disk (T.shift j ω)).label (-ρ) = (T.disk (T.shift j ω)).label (1 - ρ) := by
        unfold LoopDisk.label; rw [← this]; congr 1; ring
      change Tendsto y 𝒱 (𝓝 (T.map ω j ((T.disk (T.shift j ω)).label (-ρ))))
      rw [e]; exact hy
  -- the outer end
  have lc : ∀ a, Tendsto (fun n => ((V.c n (s n)).get a : ℝ) / L.size n) 𝒱 (𝓝 (if a = a' then
      S07.sideLeft (T.path ω) (cs a') d.time else S07.sidePath (T.path ω) (cs a) d.time)) := by
    intro a
    split_ifs with ha
    · subst ha
      refine (j2.mono_left h𝒱).congr' ?_
      filter_upwards [hs', hx] with n e1 ⟨P, _, e2, _⟩
      rw [e1]; exact V.lens (List.getElem?_eq_some_iff.1 e2).1.le a
    · refine (F.at_limit hat a).congr' ?_
      filter_upwards [hx, ht] with n ⟨P, _, e2, _⟩ e3
      change hs L n a (s n + 1) = _
      rw [hs_succ e2, e3, V.lens (List.getElem?_eq_some_iff.1 e2).1.le a]
      simp [Step.side, Ne.symm ha]
  have ltt : Tendsto (fun n => (tt n : ℝ) / L.size n) 𝒱 (𝓝 (ρ * d.perimeter)) := by
    refine (hlim.mul hnum).congr' ?_
    filter_upwards [hx] with n ⟨P, _, _, _, e0, _⟩
    have h1 := (hP n).ne'
    have h2 : ((runs n).length : ℝ) ≠ 0 := by exact_mod_cast e0.ne'
    field_simp
  have hgoal : Bstate (T.branch ω) (cs a₂) d.time true h₂ = d.image (u * d.perimeter) := by
    by_cases ha : a₂ = a'
    · subst ha
      have e1 : h₂ = S07.sideLeft (T.path ω) (cs a₂) d.time + u * d.perimeter := by
        have h1 := lc a₂
        rw [ite_eq_left rfl] at h1
        cases a₂ with
        | left =>
          rw [hu, ite_eq_left rfl]
          have h2 := (h1.add hnum).sub ltt
          have e : S07.sideLeft (T.path ω) (cs .left) d.time + (1 - ρ) * d.perimeter =
            S07.sideLeft (T.path ω) (cs .left) d.time + d.perimeter - ρ * d.perimeter := by ring
          rw [e]
          refine tendsto_nhds_unique B.height (h2.congr' ?_)
          filter_upwards [ht, htt, B.valid] with n e1 e2 e3
          have e4 := e3.2
          rw [e1] at e4 ⊢
          simp only [outOcc] at e4 ⊢
          split_ifs at e4 ⊢ with h0
          change _ = (((V.c n (s n)).left + (runs n).length - 1 - (ct (runWord .left (runs n)) true (m n) - 1) : ℕ) : ℝ) / _
          have e5 : tt n = ct (runWord .left (runs n)) true (m n) := by simp only [tt, e1]
          rw [e5] at e2 ⊢
          have : (((V.c n (s n)).left + (runs n).length - 1 - (ct (runWord .left (runs n)) true (m n) - 1) : ℕ) : ℝ) =
              (V.c n (s n)).left + (runs n).length - ct (runWord .left (runs n)) true (m n) := by
            rw [show (V.c n (s n)).left + (runs n).length - 1 - (ct (runWord .left (runs n)) true (m n) - 1) =
              (V.c n (s n)).left + (runs n).length - ct (runWord .left (runs n)) true (m n) by omega, Nat.cast_sub (by omega)]
            push_cast; ring
          rw [this]
          change ((V.c n (s n)).left : ℝ) / _ + _ - _ = _
          ring
        | right =>
          rw [hu, ite_eq_right (by simp)]
          have h2 := (h1.add ltt).sub hP0
          rw [sub_zero] at h2
          refine tendsto_nhds_unique B.height (h2.congr' ?_)
          filter_upwards [ht, htt, B.valid] with n e1 e2 e3
          have e4 := e3.2
          have e5 : tt n = ct (runWord .right (runs n)) true (m n) := by simp only [tt, e1]
          rw [e1] at e4 ⊢
          simp only [outOcc] at e4 ⊢
          split_ifs at e4 ⊢ with h0
          rw [e5] at e2 ⊢
          have : (((V.c n (s n)).right + (ct (runWord .right (runs n)) true (m n) - 1) : ℕ) : ℝ) =
              (V.c n (s n)).right + ct (runWord .right (runs n)) true (m n) - 1 := by
            rw [Nat.cast_add, Nat.cast_sub e2.1]; push_cast; ring
          rw [this]
          change ((V.c n (s n)).right : ℝ) / _ + _ - _ = _
          ring
      have e2 : u * d.perimeter ≤ d.perimeter := by nlinarith [hu1.2]
      have e3 : 0 ≤ u * d.perimeter := mul_nonneg hu1.1 hp0.le
      have e4 : d.perimeter = S07.sidePath (T.path ω) (cs a₂) d.time - S07.sideLeft (T.path ω) (cs a₂) d.time := p1
      rw [state_pos' hb hJ hpos (x := h₂) (by change S07.sideLeft (T.path ω) (cs a₂) d.time ≤ _; linarith)
        (by change _ ≤ S07.sidePath (T.path ω) (cs a₂) d.time; linarith)]
      congr 1
      change h₂ - S07.sideLeft (T.path ω) (cs a₂) d.time = _; linarith
    · -- the last link ends at the tip of the other side
      have hu2 : u = 1 := by
        cases a' with
        | left =>
          rw [hu, ite_eq_left rfl]
          have : ρ = 0 := by
            refine tendsto_nhds_unique hlim (hinv.congr' ?_)
            filter_upwards [ht, htt, B.valid] with n e1 e2 e3
            have e4 := e3.2
            rw [e1] at e4
            simp only [outOcc] at e4
            have e5 : tt n = ct (runWord .left (runs n)) true (m n) := by simp only [tt, e1]
            split_ifs at e4 with h0
            · rw [show tt n = 1 by omega]; simp
            · exact absurd e4.symm ha
          linarith
        | right =>
          rw [hu, ite_eq_right (by simp)]
          refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
          filter_upwards [ht, htt, B.valid] with n e1 e2 e3
          have e4 := e3.2
          rw [e1] at e4
          simp only [outOcc] at e4
          have e5 : tt n = ct (runWord .right (runs n)) true (m n) := by simp only [tt, e1]
          split_ifs at e4 with h0
          · rw [show tt n = (runs n).length by omega, div_self]
            have : 0 < (runs n).length := by omega
            exact_mod_cast this.ne'
          · exact absurd e4.symm ha
      have htop : stateHeight (T.path ω) (cs a₂) d.time true ≤ h₂ := by
        have h1 := lc a₂
        rw [ite_eq_right ha] at h1
        refine le_of_tendsto_of_tendsto h1 B.height ?_
        filter_upwards [htt, B.valid] with n e2 e3
        have := out_ge (V.c n (s n)) (n := (runs n).length) (k := ct (runWord (t n) (runs n)) true (m n) - 1)
          (by change 1 ≤ tt n ∧ tt n ≤ _ ∧ _ at e2; simp only [tt] at e2; omega) (t n)
        rw [e3.2] at this
        exact div_le_div_of_nonneg_right (by exact_mod_cast this) (hP n).le
      obtain rfl := le_antisymm B.le htop
      rw [show Bstate (T.branch ω) (cs a₂) d.time true (stateHeight (T.path ω) (cs a₂) d.time true) = _ from tip F hb hat a₂, hu2, one_mul]
      exact (trunk_jump hb hJ).2
  rw [hgoal]; exact hy'

end CriticalFK.P489
