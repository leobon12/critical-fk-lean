import CriticalFK.P489Link

/-! P489: every link of a ring step is short, and the slots of the disk carry its boundary labels. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S03 S08 S09 S48 P187 F14 R I01

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {𝒱 : Ultrafilter ℕ}

theorem dist_zero {x y : ℕ → ℂ} {ζ : ℂ} (h1 : Tendsto x 𝒱 (𝓝 ζ)) (h2 : Tendsto y 𝒱 (𝓝 ζ)) : Tendsto (fun n => dist (x n) (y n)) 𝒱 (𝓝 0) := by
  have := h1.dist h2; rwa [dist_self] at this

/-- **Links are short.** -/
theorem Vals.link (V : Vals T ω L) (hL : Level T ω L) (hC : Consistent T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) {x y : ℕ → ℂ}
    (hx : ∀ᶠ n in 𝒱, ∃ s t runs m, LinkAt V n s t runs m (x n) (y n)) : Tendsto (fun n => dist (x n) (y n)) 𝒱 (𝓝 0) := by
  have hb : LabelInput (T.branch ω) := hL.2.2.2.1.2.2.1
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℕ × F14.Side × List ℕ × ℕ, ∀ᶠ n in 𝒱, LinkAt V n (z n).1 (z n).2.1 (z n).2.2.1 (z n).2.2.2 (x n) (y n) := by
    have : Nonempty F14.Side := ⟨.left⟩
    exact pick (Q := fun n z => LinkAt V n z.1 z.2.1 z.2.2.1 z.2.2.2 (x n) (y n)) (hx.mono fun n ⟨s, t, runs, m, h⟩ => ⟨(s, t, runs, m), h⟩)
  obtain ⟨s, hsz⟩ : ∃ s : ℕ → ℕ, s = fun n => (z n).1 := ⟨_, rfl⟩
  have hz : ∀ᶠ n in 𝒱, LinkAt V n (s n) (z n).2.1 (z n).2.2.1 (z n).2.2.2 (x n) (y n) := by rw [hsz]; exact hz
  have hyl : ∀ᶠ n in 𝒱, V.Vl n (s n) (y n) := hz.mono fun n ⟨P, a', _, h2, _, _, _, _, _, h3⟩ => ⟨P, h2, .inr ⟨_, h3⟩⟩
  obtain ⟨σ, hσ, hlim⟩ := exists_sigma (T := T) (ω := ω) (L := L) (𝒱 := 𝒱) s
  rcases lt_or_eq_of_le hσ with hσ | rfl
  swap
  · have hls := late_of_fin hL hlim
    refine dist_zero (V.late hL h𝒱 hls (hz.mono fun n ⟨P, a', _, h2, _, _, _, h4, h5, h3⟩ => ?_)) (V.late hL h𝒱 hls (hyl.mono fun n h => ⟨_, le_rfl, h⟩))
    obtain ⟨m, k1, -, k2⟩ := V.home_val h4
    exact ⟨m, by omega, by rw [h5]; exact k2⟩
  have hσT : (σ : ℝ≥0∞) < (T.path ω).1 := by rw [← fin_coe hL]; exact_mod_cast hσ
  have htime := time_of_lt hL hσ hlim
  obtain ⟨H, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hσT
  have h3 : σ < H := by exact_mod_cast h3
  obtain ⟨l, F⟩ := exists_frame hL h𝒱 h4
  obtain ⟨q, hat⟩ := F.exists_at h3 htime
  obtain ⟨q', hat'⟩ := F.exists_at (i := fun n => s n + 1) hat.1 ((F.time_limit (i := fun n => s n + 1) hat.1).1 (next_time F hat.1 hat.2.1))
  obtain ⟨a₂, h₂, B⟩ := exists_loc F hat' (o := fun n => outOcc (V.c n (s n)) (z n).2.2.1.length
    (ct (runWord (z n).2.1 (z n).2.2.1) true (z n).2.2.2 - 1) (z n).2.1) (hz.mono fun n ⟨P, a', _, h2, _, _, _, h4, _⟩ => V.valid h4)
  have B := posAt_of_loc F B
  refine dist_zero (V.star hL hC h𝒱 B (hz.mono fun n ⟨P, a', _, h2, _, _, _, h4, h5, _⟩ => ⟨a', h4, h5⟩)) ?_
  by_cases hfix : ∃ j d, T.piece ω j = some d ∧ ∀ᶠ n in 𝒱, L.step j n = s n
  · obtain ⟨j, d, hj, hs'⟩ := hfix
    obtain ⟨a₃, -, hJ⟩ := exists_isJ hL.2.2.2.1 hj
    obtain ⟨a₃, rfl⟩ := exists_cs a₃
    obtain rfl : σ = d.time := by
      refine NNReal.coe_injective (tendsto_nhds_unique htime ((((jump_lims hL hj hJ).1).mono_left h𝒱).congr' ?_))
      filter_upwards [hs'] with n e; rw [e]
    exact V.link_jump hL h𝒱 hj hs' F hat' B hz
  · have hnot : ∀ j, (T.piece ω j).isSome → ∀ᶠ n in 𝒱, L.step j n ≠ s n := fun j hj => by
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hj
      by_contra hcon
      exact hfix ⟨j, d, hd, (Ultrafilter.eventually_not.2 hcon).mono fun n hn => not_not.1 hn⟩
    have h5 := V.small hL h𝒱 hlim hnot hyl
    obtain ⟨q'', hq'', hsame⟩ := step_class hL h𝒱 F hat hnot
    obtain rfl : q'' = q' := (hq''.unique hat').2
    have h6 : stateHeight (T.path ω) (cs a₂) σ q'' ≤ h₂ := by
      rw [hsame a₂]
      refine le_of_tendsto_of_tendsto (F.at_limit hat a₂) B.height ?_
      filter_upwards [hz, B.valid] with n ⟨P, a', e1, _, e2, e3, e4, _⟩ e8
      change hs L n a₂ (s n) ≤ _
      rw [V.lens (List.getElem?_eq_some_iff.1 e1).1.le]
      have := link_ct (t := (z n).2.1) e2 e3 e4
      have := out_ge (V.c n (s n)) (n := (z n).2.2.1.length) (k := ct (runWord (z n).2.1 (z n).2.2.1) true (z n).2.2.2 - 1) (by omega) (z n).2.1
      rw [e8.2] at this
      exact div_le_div_of_nonneg_right (by exact_mod_cast this) (zero_lt_one.trans (size_one hL n)).le
    obtain rfl := le_antisymm B.le h6
    rw [show Bstate (T.branch ω) (cs a₂) σ q'' (stateHeight (T.path ω) (cs a₂) σ q'') = _ from tip F hb hat' a₂, ← trunk_at hL σ hσT]
    exact h5

theorem per_size (hL : Level T ω L) (n : ℕ) : (L.split n).left + (L.split n).right + 2 = L.size n := by
  have h := hL.2.1 n
  rw [h.2.1]; exact splitOf_perimeter h.1 _

theorem size_pos (hL : Level T ω L) (n : ℕ) : 0 < (L.x n).1.1 := by have := (hL.2.1 n).1; omega

/-- **The slots of the disk carry its boundary labels.** -/
theorem Vals.root (V : Vals T ω L) (hL : Level T ω L) (hC : Consistent T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) {i : ℕ → ℕ}
    (hi : ∀ᶠ n in 𝒱, i n < L.size n) :
    Tendsto (fun n => dist (V.f n (slot (L.x n).1.2 (size_pos hL n) (i n))) ((T.disk ω).label (i n / L.size n))) 𝒱 (𝓝 0) := by
  have h := hL.2.2.2.1
  have hb : LabelInput (T.branch ω) := h.2.2.1
  have hP : ∀ n, (0 : ℝ) < L.size n := fun n => zero_lt_one.trans (size_one hL n)
  obtain ⟨o, ho⟩ : ∃ o : ℕ → Occurrence, ∀ᶠ n in 𝒱, Occ L n 0 (o n) (slot (L.x n).1.2 (size_pos hL n) (i n)) ∧ occSlot (L.split n) (o n) = i n :=
    pick (Q := fun n o => Occ L n 0 o (slot (L.x n).1.2 (size_pos hL n) (i n)) ∧ occSlot (L.split n) o = i n) (hi.mono fun n hn => (V.fill n).root (size_pos hL n) (i n) hn)
  obtain ⟨H, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (show ((0 : ℝ≥0) : ℝ≥0∞) < (T.path ω).1 from hb.1.1)
  have h3 : 0 < H := by exact_mod_cast h3
  obtain ⟨l, F⟩ := exists_frame hL h𝒱 h4
  obtain ⟨q, hat⟩ := F.exists_at (i := fun _ => 0) h3 (by simp)
  obtain rfl : q = true := by
    cases q
    · exact absurd (hat.pos rfl) (lt_irrefl _)
    · rfl
  obtain ⟨a, y, B⟩ := exists_loc F hat (o := o) (ho.mono fun n hn => V.valid hn.1)
  have B := posAt_of_loc F B
  have e1 := V.star hL hC h𝒱 B (x := fun n => V.f n (slot (L.x n).1.2 (size_pos hL n) (i n))) (ho.mono fun n hn => ⟨_, hn.1, rfl⟩)
  rw [(P183.D5_B_of _ _ hb).2.2.2.2 (cs a) y B.nonneg B.le] at e1
  refine dist_zero e1 ?_
  -- the labels from the target and from the root
  obtain ⟨x, hx, hpar, h0⟩ := h.2.1
  have hR := h.1
  have hx' : x ∈ S04.boundaryCircle := mem_sphere_zero_iff_norm.1 hx
  set ν := (T.disk ω).length with hν
  have hC1 : S04.CircleLength ν 1 := hR.2.1
  have hu : (ν univ).toReal = 1 := by rw [hC1.2.1]; simp
  have hpt : ∀ i q, (T.branch ω).parent.point i q = S04.boundaryLabel ν x (if i then q else -q) := by
    intro i q
    change (T.branch ω).parent = _ at hpar
    rw [hpar]
    change S04.boundaryLabel ν x ((if i then q else -q) / (ν univ).toReal) = _
    rw [hu, div_one]
  set X := S07.sidePath (T.path ω) (cs .left) 0 with hX
  set Y := S07.sidePath (T.path ω) (cs .right) 0 with hY
  have hXY : X + Y = 1 := h.2.2.2.2.2.2.2.1
  have hroot : ∀ r, (T.disk ω).label r = S04.boundaryLabel ν x (Y + r) := by
    intro r
    rw [← P114.label_add one_pos hC1 hx']
    change S04.boundaryLabel ν (T.disk ω).1.2 r = _
    congr 1
    change (T.branch ω).exploration.geometry.trunk 0 = (T.disk ω).1.2 at h0
    rw [← h0, hb.2.2.1 (cs .right), hpt]; rfl
  have hcont : Continuous (T.disk ω).label := P91.label_cont one_pos hC1 (root_circle hR)
  have lL : Tendsto (fun n => ((L.split n).left : ℝ) / L.size n) 𝒱 (𝓝 X) := by
    refine (F.at_limit hat .left).congr fun n => ?_
    exact hs_eq (n := n) (i := 0) (c := L.split n) (by simp [beforeLengths]) .left
  have hP0 : Tendsto (fun n => 1 / (L.size n : ℝ)) 𝒱 (𝓝 0) := (tendsto_const_nhds.div_atTop (size_lim hL)).mono_left h𝒱
  rw [hpt]
  cases a with
  | left =>
    have e2 : S04.boundaryLabel ν x (if S07.toBool (cs .left) then y else -y) = (T.disk ω).label (X - y) := by
      rw [hroot, show Y + (X - y) = -y + 1 by linarith, P91.label_add_one]; rfl
    rw [e2]
    refine (hcont.tendsto _).comp ?_
    have h5 := (lL.add hP0).sub B.height
    rw [add_zero] at h5
    refine h5.congr' ?_
    filter_upwards [ho, B.valid] with n e3 e4
    have e5 := e3.2
    have e6 := ((V.fill n).occ _ _ _ e3.1).2
    have e7 : V.c n 0 = L.split n := by
      have := (V.fill n).lens 0 (Nat.zero_le _)
      exact (Option.some.inj ((show beforeLengths (L.split n) (asSequence (L.word n)) 0 = some (L.split n) by simp [beforeLengths]).symm.trans this)).symm
    rw [e7, e4.2] at e6
    change (o n).height ≤ (L.split n).left at e6
    simp only [occSlot, e4.2] at e5
    rw [← e5, Nat.cast_sub (by omega)]; push_cast; ring
  | right =>
    have e2 : S04.boundaryLabel ν x (if S07.toBool (cs .right) then y else -y) = (T.disk ω).label (X + y) := by
      rw [hroot, show Y + (X + y) = y + 1 by linarith, P91.label_add_one]; rfl
    rw [e2]
    have h5 := (lL.add B.height).add (hP0.const_mul 2)
    rw [mul_zero, add_zero] at h5
    refine ((hcont.tendsto _).comp h5).congr' ?_
    filter_upwards [ho, B.valid] with n e3 e4
    have e5 := e3.2
    simp only [occSlot, e4.2] at e5
    have e8 : (L.split n).perimeter = L.size n := per_size hL n
    rw [e8] at e5
    have e9 := Nat.div_add_mod ((L.split n).left + 2 + (o n).height) (L.size n)
    rw [e5] at e9
    have e10 : ((L.split n).left : ℝ) / L.size n + (o n).height / L.size n + 2 * (1 / L.size n) =
        i n / L.size n + ((((L.split n).left + 2 + (o n).height) / L.size n : ℕ) : ℤ) := by
      have h1 := (hP n).ne'
      have e11 : ((L.size n : ℕ) : ℝ) * (((L.split n).left + 2 + (o n).height) / L.size n : ℕ) + i n = (L.split n).left + 2 + (o n).height := by
        exact_mod_cast e9
      rw [Int.cast_natCast]
      field_simp
      linarith
    simp only [Function.comp_apply]
    rw [e10]
    exact P114.label_int _ _ _ _

end CriticalFK.P489
