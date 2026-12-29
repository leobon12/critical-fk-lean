import CriticalFK.P187Same
import CriticalFK.P491OuterLimits
import CriticalFK.P491RingVertex

/-! Comparison-map limits at the outer vertices of fixed and vanishing ring steps. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P491
open S03 S08 S09 S48 P187 F14 R I01

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {𝒱 : Ultrafilter ℕ}

lemma occAt_valid {n i : ℕ} {o : F14.Occurrence} {a : DiskDart (L.x n).1.2}
    (h : OccAt (L.x n) (L.split n) (L.word n) i o a) :
    ValidOccurrence (L.split n) (wordReadout (L.word n)) i o := by
  obtain ⟨c,_,_,hc,ho,_⟩ := h
  exact ⟨c,hc,ho⟩

lemma outer_label (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop)
    (F : ChildFrames L) (J : ∀ n, JoinedDisk (L.x n).1.1 (L.x n).1.2)
    (G : ∀ n, Cap (J n) → ℂ) (hG : IsLevelMap T ω L J F G)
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
    (a : ∀ n, DiskDart (L.x n).1.2)
    (ha : ∀ᶠ n in 𝒱, OccAt (L.x n) (L.split n) (L.word n) (L.step j n+1)
      (outOcc (c n) (runs n).length (ct (runWord (t n) (runs n)) true (m n)-1) (t n)) (a n)) :
    Tendsto (fun n => G n (origin (J n) (a n))) 𝒱
      (𝓝 (d.image ((if a' = .left then 1-ρ else ρ) * d.perimeter))) := by
  obtain ⟨H,hH,hH'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hJ.jump.2.1
  have hH : d.time < H := by exact_mod_cast hH
  obtain ⟨l,B⟩ := exists_frame hL h𝒱 hH'
  have hat := (jump_at hL h𝒱 B hj hH).2
  obtain ⟨b,h,hb⟩ := exists_loc B hat (ha.mono fun _ hn => occAt_valid hn)
  have hb := posAt_of_loc B hb
  rw [← outer_state hL h𝒱 hj hJ hr hc htt hρ hlim B hat hb]
  exact hb.levelMap_tendsto F J G hG h𝒱 a ha

theorem step_class {H : ℝ≥0} {l : ℕ → ℝ≥0 ≃o ℝ≥0} (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) (F : Fr T ω L 𝒱 H l) {s : ℕ → ℕ} {σ : ℝ≥0} {q : Bool}
    (A : AtS L 𝒱 H l s σ q) (hs' : ∀ j, (T.piece ω j).isSome → ∀ᶠ n in 𝒱, L.step j n ≠ s n) :
    ∃ q', AtS L 𝒱 H l (fun n => s n + 1) σ q' ∧
      ∀ a, stateHeight (T.path ω) (cs a) σ q' = stateHeight (T.path ω) (cs a) σ q := by
  have h1 := next_time F A.1 A.2.1
  obtain ⟨q', hq'⟩ := F.exists_at (i := fun n => s n + 1) A.1 ((F.time_limit (i := fun n => s n + 1) A.1).1 h1)
  refine ⟨q', hq', fun a => ?_⟩
  by_cases hqq : q' = q
  · rw [hqq]
  have hb := at_before A hq' (.of_forall fun n => Nat.le_succ _)
  have hb := (hb.resolve_left (lt_irrefl _)).2
  obtain ⟨rfl, rfl⟩ : q = false ∧ q' = true := by
    cases q <;> cases q'
    · exact absurd rfl hqq
    · exact ⟨rfl, rfl⟩
    · exact absurd (hb rfl) (by decide)
    · exact absurd rfl hqq
  by_contra hne
  have hσ : (σ : ℝ≥0∞) < (T.path ω).1 := lt_trans (by exact_mod_cast A.1) F.life
  have hjump : S07.IsJump (T.path ω) (σ, cs a) := ⟨A.pos rfl, hσ, sub_ne_zero.2 hne⟩
  obtain ⟨j, d, hj, rfl, -⟩ := exists_piece hL.2.2.2.1 hjump
  obtain ⟨B, B'⟩ := jump_at hL h𝒱 F hj A.1
  have c1 := (B.2.2.resolve_left (by simp)).2
  have c2 := (B'.2.2.resolve_right (by simp)).2
  have c3 := (A.2.2.resolve_left (by simp)).2
  have c4 := (hq'.2.2.resolve_right (by simp)).2
  obtain ⟨n, d1, d2, d3, d4, d5⟩ := (c1.and (c2.and (c3.and (c4.and (hs' j (by rw [hj]; rfl)))))).exists
  have m1 : s n < L.step j n + 1 := by
    by_contra hlt
    exact absurd (d2.trans (clock_mono (not_lt.1 hlt))) (not_le.2 d3)
  have m2 : L.step j n < s n + 1 := by
    by_contra hlt
    exact absurd (d4.trans (clock_mono (not_lt.1 hlt))) (not_le.2 d1)
  omega

end CriticalFK.P491
