import CriticalFK.P489Star

/-! P489: the main limit lemma of the level map: values at the occurrences of a frontier tend to the limit labels. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S03 S08 S09 S48 P187 F14 R

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {𝒱 : Ultrafilter ℕ}

theorem pick {α : Type*} [Nonempty α] {Q : ℕ → α → Prop} (h : ∀ᶠ n in 𝒱, ∃ m, Q n m) : ∃ m : ℕ → α, ∀ᶠ n in 𝒱, Q n (m n) := by
  refine ⟨fun n => if h : ∃ m, Q n m then h.choose else Classical.arbitrary α, ?_⟩
  filter_upwards [h] with n hn
  simp only [hn, dite_true]; exact hn.choose_spec

instance : Nonempty Occurrence := ⟨⟨.left, 0⟩⟩

/-- An occurrence with the same vertex at the state `s`, left there by a bridge. -/
def Left (V : Vals T ω L) (n : ℕ) (d : DiskDart (L.x n).1.2) (s : ℕ) (o' : Occurrence) (k : ℕ) : Prop :=
  ∃ P a', (L.pieces n)[s]? = some P ∧ Occ L n s o' a' ∧ dartVertex _ a' = dartVertex _ d ∧
    (L.word n)[s]? = some (.bridge o'.side k) ∧ (V.c n s).get o'.side ≤ o'.height + k ∧
    V.f n d = sv P.filling.2 (V.g n s P) (pt T ω L n s) (leaveIdx (V.c n s) k o'.height o'.side)

theorem Vals.home_full (V : Vals T ω L) {n i : ℕ} {o : Occurrence} {d} (h : Occ L n i o d) :
    ∃ s, i ≤ s ∧ V.Vl n s (V.f n d) ∧ (∀ m, i ≤ m → m ≤ s → ∃ o' a', Occ L n m o' a' ∧ dartVertex _ a' = dartVertex _ d) ∧
      (s = (L.word n).length ∨ ∃ o' k, Left V n d s o' k) := by
  obtain ⟨s, P, h1, h2, h3, h5, h4⟩ := (V.fill n).home i o d h
  refine ⟨s, h1, ⟨P, h3, ?_⟩, h5, ?_⟩
  · rcases h4 with ⟨-, e, h4⟩ | ⟨o', a', j, -, -, -, -, h4⟩
    · exact .inl ⟨e, h4⟩
    · exact .inr ⟨_, h4⟩
  · rcases h4 with ⟨h4, -⟩ | ⟨o', a', j, j1, j2, j3, j4, j5⟩
    · exact .inl h4
    · exact .inr ⟨o', j, P, a', h3, j1, j2, j3, j4, j5⟩

/-- **The star lemma.** -/
theorem Vals.star (V : Vals T ω L) (hL : Level T ω L) (hC : Consistent T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) {i o t p a h}
    (A : PosAt T ω L 𝒱 i o t p a h) {x : ℕ → ℂ} (hx : ∀ᶠ n in 𝒱, ∃ d, Occ L n (i n) (o n) d ∧ x n = V.f n d) :
    Tendsto x 𝒱 (𝓝 (Bstate (T.branch ω) (cs a) t p h)) := by
  have hb : LabelInput (T.branch ω) := hL.2.2.2.1.2.2.1
  have h0 : ∀ᶠ n in 𝒱, ∃ s, ∃ d, Occ L n (i n) (o n) d ∧ x n = V.f n d ∧ i n ≤ s ∧ V.Vl n s (V.f n d) ∧
      (∀ m, i n ≤ m → m ≤ s → ∃ o' a', Occ L n m o' a' ∧ dartVertex _ a' = dartVertex _ d) ∧
      (s = (L.word n).length ∨ ∃ o' k, Left V n d s o' k) := hx.mono fun n ⟨d, h1, h2⟩ => by
    obtain ⟨s, h3⟩ := V.home_full h1
    exact ⟨s, d, h1, h2, h3⟩
  obtain ⟨s, hS⟩ := pick h0
  obtain ⟨σ, hσ, hlim⟩ := exists_sigma (T := T) (ω := ω) (L := L) (𝒱 := 𝒱) s
  rcases lt_or_eq_of_le hσ with hσ | rfl
  swap
  · -- the vertex stays until the end
    have hls := late_of_fin hL hlim
    have h1 := V.late hL h𝒱 hls (x := x) (hS.mono fun n ⟨d, _, h2, _, h4, _⟩ => ⟨s n, le_rfl, by rw [h2]; exact h4⟩)
    have h2 : Bstate (T.branch ω) (cs a) t p h = (T.branch ω).parent.chart (T.branch ω).parent.target := by
      refine terminal hb A.life fun s' hts hs' => ?_
      obtain ⟨H, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs'
      have h3 : s' < H := by exact_mod_cast h3
      obtain ⟨l, F⟩ := exists_frame hL h𝒱 h4
      obtain ⟨q, hat⟩ := at_rat F h3
      have hk : ∀ᶠ n in 𝒱, ∃ o', ∃ d d', Occ L n (i n) (o n) d ∧ Occ L n (P165.count (L.size n) s') o' d' ∧ dartVertex _ d = dartVertex _ d' := by
        filter_upwards [hS, A.time.eventually (gt_mem_nhds (NNReal.coe_lt_coe.2 hts)), hls s' hs'] with n ⟨d, e1, _, e2, _, e3, _⟩ e4 e5
        have g1 : i n ≤ P165.count (L.size n) s' := by
          rw [le_count (size_one hL n), ← NNReal.coe_le_coe, coe_tm (size_one hL n)]; exact e4.le
        have g2 : P165.count (L.size n) s' ≤ s n := by
          by_contra hlt
          have g3 := (le_count (size_one hL n)).1 (not_le.1 hlt).le
          rw [← NNReal.coe_le_coe, coe_tm (size_one hL n)] at g3
          exact absurd e5 (not_lt.2 g3)
        obtain ⟨o', d', g3, g4⟩ := e3 _ g1 g2
        exact ⟨o', d, d', e1, g3, g4.symm⟩
      obtain ⟨o', ho'⟩ := pick hk
      obtain ⟨a', h', B⟩ := exists_loc F hat (o := o') (ho'.mono fun n ⟨d, d', _, e2, _⟩ => V.valid e2)
      have B := posAt_of_loc F B
      exact ⟨a', q, h', B.nonneg, B.post, B.le, consist hC h𝒱 A B ho'⟩
    rw [h2]; exact h1
  -- the vertex is left at a state before the end
  have hσT : (σ : ℝ≥0∞) < (T.path ω).1 := by rw [← fin_coe hL]; exact_mod_cast hσ
  have htime := time_of_lt hL hσ hlim
  obtain ⟨H, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hσT
  have h3 : σ < H := by exact_mod_cast h3
  obtain ⟨l, F⟩ := exists_frame hL h𝒱 h4
  obtain ⟨q, hat⟩ := F.exists_at h3 htime
  have hlen := step_exists hL F hat
  have hk : ∀ᶠ n in 𝒱, ∃ z : Occurrence × ℕ, ∃ d, Occ L n (i n) (o n) d ∧ x n = V.f n d ∧ V.Vl n (s n) (V.f n d) ∧ Left V n d (s n) z.1 z.2 := by
    filter_upwards [hS, hlen] with n ⟨d, e1, e2, _, e3, _, e4⟩ e5
    obtain ⟨o', k, e6⟩ := e4.resolve_left e5.ne
    exact ⟨(o', k), d, e1, e2, e3, e6⟩
  obtain ⟨z, hz⟩ := pick hk
  obtain ⟨a₁, h₁, B⟩ := exists_loc F hat (o := fun n => (z n).1) (hz.mono fun n ⟨d, _, _, _, P, a', _, e2, _⟩ => V.valid e2)
  have B := posAt_of_loc F B
  rw [consist hC h𝒱 A B (hz.mono fun n ⟨d, e1, _, _, P, a', _, e2, e3, _⟩ => ⟨d, a', e1, e2, e3.symm⟩)]
  by_cases hfix : ∃ j d, T.piece ω j = some d ∧ ∀ᶠ n in 𝒱, L.step j n = s n
  · obtain ⟨j, d, hj, hs'⟩ := hfix
    obtain ⟨a₂, -, hJ⟩ := exists_isJ hL.2.2.2.1 hj
    obtain ⟨a₂, rfl⟩ := exists_cs a₂
    obtain rfl : σ = d.time := by
      refine NNReal.coe_injective (tendsto_nhds_unique htime ((((jump_lims hL hj hJ).1).mono_left h𝒱).congr' ?_))
      filter_upwards [hs'] with n e; rw [e]
    refine V.bridge_jump hL h𝒱 hj hs' B F h3 (k := fun n => (z n).2) ?_
    filter_upwards [hz, hlen] with n ⟨d, _, e2, _, P, a', e4, e5, _, e6, e7, e8⟩ e9
    exact ⟨P, e4, e9, e6, e7, ((V.fill n).occ _ _ _ e5).2, by rw [e2, e8]⟩
  · have hnot : ∀ j, (T.piece ω j).isSome → ∀ᶠ n in 𝒱, L.step j n ≠ s n := fun j hj => by
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hj
      by_contra hcon
      exact hfix ⟨j, d, hd, (Ultrafilter.eventually_not.2 hcon).mono fun n hn => not_not.1 hn⟩
    have h5 := V.small hL h𝒱 hlim hnot (x := x) (hz.mono fun n ⟨d, _, e2, e3, _⟩ => by rw [e2]; exact e3)
    obtain ⟨q', hq', hsame⟩ := step_class hL h𝒱 F hat hnot
    have h6 : stateHeight (T.path ω) (cs a₁) σ q ≤ h₁ := by
      rw [← hsame a₁]
      refine le_of_tendsto_of_tendsto (F.at_limit hq' a₁) B.height ?_
      filter_upwards [hz, B.valid, hlen] with n ⟨d, _, _, _, P, a', _, _, _, e6, e7, _⟩ e8 e9
      change hs L n a₁ (s n + 1) ≤ _
      rw [hs_succ e6, V.lens e9.le]
      rw [e8.2] at e7 ⊢
      simp only [Step.side, Step.increment, ite_true]
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (zero_lt_one.trans (size_one hL n)).le
      have : ((V.c n (s n)).get a₁ : ℝ) ≤ (z n).1.height + (z n).2 := by exact_mod_cast e7
      push_cast; linarith
    obtain rfl := le_antisymm B.le h6
    rw [show Bstate (T.branch ω) (cs a₁) σ q (stateHeight (T.path ω) (cs a₁) σ q) = _ from tip F hb hat a₁, ← trunk_at hL σ hσT]
    exact h5

end CriticalFK.P489
