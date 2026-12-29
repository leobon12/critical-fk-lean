import CriticalFK.P491RingLimits
import CriticalFK.P491OuterVertex

/-! The limiting label of an outer ring vertex, in the post-jump frontier. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CriticalFK.P491
open S03 S08 S09 S48 P187 F14 R I01

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {𝒱 : Ultrafilter ℕ}

lemma outer_state (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop)
    {j : ℕ} {d : S05.PinchDisk S05.D} (hj : T.piece ω j = some d)
    {a' : F14.Side} (hJ : IsJ (T.branch ω) d (cs a'))
    {t : ℕ → F14.Side} {runs : ℕ → List ℕ} {m : ℕ → ℕ} {c : ℕ → SideLengths}
    (hr : ∀ᶠ n in 𝒱, (L.word n)[L.step j n]? = some (.face (t n) (runs n)))
    (hc : ∀ᶠ n in 𝒱, beforeLengths (L.split n) (asSequence (L.word n)) (L.step j n) = some (c n))
    (htt : ∀ᶠ n in 𝒱, 1 ≤ ct (runWord (t n) (runs n)) true (m n) ∧
      ct (runWord (t n) (runs n)) true (m n) ≤ (runs n).length ∧
      ct (runWord (t n) (runs n)) false (m n) ≤ (runs n).sum)
    {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto (fun n => (ct (runWord (t n) (runs n)) true (m n) : ℝ) / (runs n).length) 𝒱 (𝓝 ρ))
    {H l} (F : Fr T ω L 𝒱 H l)
    (hat : AtS L 𝒱 H l (fun n => L.step j n + 1) d.time true)
    {a₂ : F14.Side} {h₂ : ℝ}
    (B : PosAt T ω L 𝒱 (fun n => L.step j n + 1)
      (fun n => outOcc (c n) (runs n).length (ct (runWord (t n) (runs n)) true (m n)-1) (t n))
      d.time true a₂ h₂) :
    Bstate (T.branch ω) (cs a₂) d.time true h₂ =
      d.image ((if a' = .left then 1-ρ else ρ) * d.perimeter) := by
  have hb : LabelInput (T.branch ω) := hL.2.2.2.1.2.2.1
  obtain ⟨j1,j2,j3,j4⟩ := jump_lims hL hj hJ
  have hP : ∀ n, (0 : ℝ) < L.size n := fun n => zero_lt_one.trans (size_one hL n)
  have hP0 : Tendsto (fun n => 1 / (L.size n : ℝ)) 𝒱 (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (size_lim hL)).mono_left h𝒱
  have ht : ∀ᶠ n in 𝒱, t n = a' := by
    filter_upwards [hr,h𝒱 j4] with n hn ⟨v,hv,hs,_⟩
    obtain rfl := Option.some.inj (hn.symm.trans hv)
    exact hs
  obtain ⟨hpos,hnum,_,_⟩ := jump_face_limits hL h𝒱 hj hr
  have p1 : d.perimeter = S07.sidePath (T.path ω) (cs a') d.time - S07.sideLeft (T.path ω) (cs a') d.time :=
    (hJ.posi hpos).1
  have hp0 := hJ.jordan.1
  let tt : ℕ → ℕ := fun n => ct (runWord (t n) (runs n)) true (m n)
  change ∀ᶠ n in 𝒱, 1 ≤ tt n ∧ tt n ≤ (runs n).length ∧ ct (runWord (t n) (runs n)) false (m n) ≤ (runs n).sum at htt
  change Tendsto (fun n => (tt n : ℝ) / (runs n).length) 𝒱 (𝓝 ρ) at hlim
  have hinv : Tendsto (fun n => 1 / ((runs n).length : ℝ)) 𝒱 (𝓝 0) := by
    have hh := hP0.div hnum hp0.ne'
    rw [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [htt] with n hn
    have h1 := (hP n).ne'
    have h2 : ((runs n).length : ℝ) ≠ 0 := by exact_mod_cast (show 0 < (runs n).length by omega).ne'
    dsimp only [Pi.div_apply]
    field_simp
  set u : ℝ := if a' = .left then 1 - ρ else ρ with hu
  have hu1 : u ∈ Icc (0 : ℝ) 1 := by rw [hu]; split_ifs <;> constructor <;> linarith [hρ.1,hρ.2]
  have lc : ∀ a, Tendsto (fun n => ((c n).get a : ℝ) / L.size n) 𝒱 (𝓝 (if a = a' then
      S07.sideLeft (T.path ω) (cs a') d.time else S07.sidePath (T.path ω) (cs a) d.time)) := by
    intro a
    split_ifs with ha
    · subst ha
      refine (j2.mono_left h𝒱).congr' ?_
      filter_upwards [hc] with n hn using hs_eq hn a
    · refine (F.at_limit hat a).congr' ?_
      filter_upwards [hr,ht,hc] with n hn ht hc
      change hs L n a (L.step j n + 1) = _
      rw [hs_succ hn,ht,hs_eq hc]
      simp [Step.side,Ne.symm ha]
  have ltt : Tendsto (fun n => (tt n : ℝ) / L.size n) 𝒱 (𝓝 (ρ * d.perimeter)) := by
    refine (hlim.mul hnum).congr' ?_
    filter_upwards [htt] with n hn
    have h2 : ((runs n).length : ℝ) ≠ 0 := by exact_mod_cast (show 0 < (runs n).length by omega).ne'
    dsimp only [tt]
    field_simp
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
        change _ = (((c n).left + (runs n).length - 1 - (ct (runWord .left (runs n)) true (m n) - 1) : ℕ) : ℝ) / _
        have e5 : tt n = ct (runWord .left (runs n)) true (m n) := by simp only [tt, e1]
        rw [e5] at e2 ⊢
        have : (((c n).left + (runs n).length - 1 - (ct (runWord .left (runs n)) true (m n) - 1) : ℕ) : ℝ) =
            (c n).left + (runs n).length - ct (runWord .left (runs n)) true (m n) := by
          rw [show (c n).left + (runs n).length - 1 - (ct (runWord .left (runs n)) true (m n) - 1) =
            (c n).left + (runs n).length - ct (runWord .left (runs n)) true (m n) by omega, Nat.cast_sub (by omega)]
          push_cast; ring
        rw [this]
        change ((c n).left : ℝ) / _ + _ - _ = _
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
        have : (((c n).right + (ct (runWord .right (runs n)) true (m n) - 1) : ℕ) : ℝ) =
            (c n).right + ct (runWord .right (runs n)) true (m n) - 1 := by
          rw [Nat.cast_add, Nat.cast_sub e2.1]; push_cast; ring
        rw [this]
        change ((c n).right : ℝ) / _ + _ - _ = _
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
      have := R.outOcc_ge (c n) (n := (runs n).length) (k := ct (runWord (t n) (runs n)) true (m n) - 1)
        (by change 1 ≤ tt n ∧ tt n ≤ _ ∧ _ at e2; simp only [tt] at e2; omega) (t n)
      rw [e3.2] at this
      exact div_le_div_of_nonneg_right (by exact_mod_cast this) (hP n).le
    obtain rfl := le_antisymm B.le htop
    rw [show Bstate (T.branch ω) (cs a₂) d.time true (stateHeight (T.path ω) (cs a₂) d.time true) = _ from tip F hb hat a₂, hu2, one_mul]
    exact (trunk_jump hb hJ).2

end CriticalFK.P491
