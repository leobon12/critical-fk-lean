import CriticalFK.P1492Setup
import CriticalFK.P1488Carry

/-! P1492: the ordinary sample without helper: it is drawn, its near and far set contain the pieces (`NF`), its tips are
far, near, near, far (`TipEnds`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P579 P1487

variable {n : ℕ+} {M : ST1.Decorated n}

theorem target_splits {T C N : S08.Filling} {coin : Bool} {x : ℕ} {g : F14.Step} (h : TargetSplit T coin x g C N) : Splits T g C N := by
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    injection h3 with _ h3
    exact ⟨h3, h1, h2⟩
  · obtain ⟨D, h1, h2, h3, h4, -⟩ := h
    injection h4 with _ h4
    exact ⟨h4, D, h1, h2, h3⟩
  · obtain ⟨-, -, -, E, h1, h2⟩ := h
    exact ⟨E, h1, h2⟩

theorem targeted_runs (fuel : ℕ) : ∀ (T : S08.Filling) (x : ℕ) (coins : List Bool),
    Runs T (targetedSteps fuel T x coins).1 (targetedSteps fuel T x coins).2 := by
  have hnil : ∀ T : S08.Filling, Runs T [] T := fun T => .nil T T rfl (reroot_refl _)
  induction fuel with
  | zero => intro T x coins; exact hnil T
  | succ fuel ih =>
    intro T x coins
    unfold targetedSteps
    split_ifs with h
    · dsimp only
      split
      · exact .cons _ _ _ _ _ _ (target_splits h.choose_spec) (ih _ _ _)
      · exact hnil T
    · exact hnil T

/-! ### The rim is in the closure of the exterior -/

/-- Move from `p` towards the centre. -/
def toward (p : Triangle) (s : unitInterval) : Triangle :=
  ⟨((1 - s.1) * p.val.1 + s.1 / 3, (1 - s.1) * p.val.2 + s.1 / 3), by
    obtain ⟨h1, h2, h3⟩ := p.2
    obtain ⟨s0, s1⟩ := s.2
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only
    · have := mul_nonneg (sub_nonneg.2 s1) h1; linarith
    · have := mul_nonneg (sub_nonneg.2 s1) h2; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 h3)]⟩

theorem toward_bary (p : Triangle) (s : unitInterval) (i : Fin 3) : barycentric (toward p s) i = (1 - s.1) * barycentric p i + s.1 / 3 := by
  fin_cases i <;> simp [barycentric, toward] <;> ring

theorem toward_cont (p : Triangle) : Continuous (toward p) := by
  unfold toward; fun_prop

theorem bary_nonneg (p : Triangle) (i : Fin 3) : 0 ≤ barycentric p i := by
  obtain ⟨h1, h2, h3⟩ := p.2
  fin_cases i
  · change 0 ≤ 1 - p.val.1 - p.val.2; linarith
  · exact h1
  · exact h2

theorem flag_outside {D : EmbeddedDisk M} (hc : CapGeo D) {t : Flag n} (ht : .inl t ∉ range D.dart) :
    range (flagInclusion M.1.val t) ⊆ closure D.cellᶜ := by
  rintro _ ⟨p, rfl⟩
  let F : unitInterval → FlagSphere M.1.val := fun s => flagInclusion M.1.val t (toward p s)
  have hF : Continuous F := (P1287.flagInclusion_continuous _ t).comp (toward_cont p)
  have h0 : F 0 = flagInclusion M.1.val t p := by
    refine congrArg (flagInclusion M.1.val t) (Subtype.ext (Prod.ext ?_ ?_)) <;> simp [toward]
  rw [← h0]
  have h1 : (0 : unitInterval) ∈ closure (Ioi 0) := by
    rw [closure_Ioi' ⟨1, zero_lt_one⟩]; exact self_mem_Ici
  refine closure_mono ?_ (image_closure_subset_closure_image hF ⟨0, h1, rfl⟩)
  rintro _ ⟨s, hs, rfl⟩ hx
  have h2 := hc.cell t ht _ hx
  rw [toward_bary] at h2
  have h3 : (0:ℝ) < s.1 := hs
  have := mul_nonneg (sub_nonneg.2 s.2.2) (bary_nonneg p (bi M t))
  linarith

theorem rim_closure {D : EmbeddedDisk M} (hD : DiskGeometry D) (hc : CapGeo D) {k : ℕ} (hk : k < D.filling.1) : D.slotTrace k ⊆ closure D.cellᶜ := by
  intro x hx
  obtain ⟨t, ht, h⟩ := P1488.rim_outside hD hk hx
  exact flag_outside hc (fun h1 => ht ((inl_flags hD).2 h1)) h

/-! ### The pieces -/

/-- The window of an initial wall: labels whose edge is not far. -/
def WinY (e : PassageCase) (P : ℝ) (H : ℤ) (L : ℤ) : Prop :=
  e.kind = .initialWall ∧ H - (⌈(e.regime.D : ℝ)*P⌉ - 1) ≤ L ∧ L < H + (⌈(e.regime.D : ℝ)*P⌉ - 1)

section Sample
variable {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample} {J : JoinedDisk y.main.1 y.main.2}

theorem sample_walk (hJ : Coloured.ExactAt red J) :
    Walk (JMap J) y.trace.steps.length (drawnMain red y J).state (drawnMain red y J).child (stp y.trace) y.trace.height y.trace.floor ∧
      (drawnMain red y J).state 0 = Coloured.interiorAt red J ∧ (drawnMain red y J).last = (drawnMain red y J).state y.trace.steps.length ∧
      (∀ u x, y.trace.steps[u]? = some x → ((drawnMain red y J).child u).filling = x.2) ∧ Drawn (drawnMain red y J) :=
  drawn_walk (P1257.Initial.Gap1_of red _ _ J hJ) (targeted_runs _ _ _ _) rfl

variable (hh : e.hasHelper = false)
include hh

theorem near_piece {u : ℕ} (h1 : y.base - innerCut e r ≤ u) (h2 : u < y.base + innerCut e r) :
    (drawnMain red y J).exposed u ∪ ((drawnMain red y J).child u).cell ⊆ nearY red e r P y J := by
  refine Subset.trans ?_ subset_closure
  refine union_subset (fun x hx => ?_) fun x hx => ?_
  · exact .inl (.inl (.inl (.inl (.inl (mem_iUnion₂.2 ⟨u, ⟨h1, h2⟩, hx⟩)))))
  · exact .inl (.inl (.inl (.inl (.inr (mem_iUnion₂.2 ⟨u, ⟨h1, h2⟩, hx⟩)))))

theorem far_piece {u : ℕ} (h1 : u < y.base - outerCut e r false ∨ y.base + outerCut e r true ≤ u ∧ u < y.trace.steps.length) :
    (drawnMain red y J).exposed u ∪ ((drawnMain red y J).child u).cell ⊆ farY red e r P y J := by
  have hu : u ∈ farSteps e r y := ⟨h1, fun h => by rw [hh] at h; cases h⟩
  refine Subset.trans ?_ subset_closure
  refine union_subset (fun x hx => ?_) fun x hx => ?_
  · exact .inl (.inl (.inl (.inl (.inl (.inl (mem_iUnion₂.2 ⟨u, hu, hx⟩))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inl (mem_iUnion₂.2 ⟨u, hu, hx⟩)))))))

theorem last_piece : (drawnMain red y J).last.cell ⊆ farY red e r P y J := by
  refine Subset.trans (fun x hx => ?_) subset_closure
  refine .inl (.inl (.inl (.inl (.inl (.inr (.inr ?_))))))
  simp only [hh, Bool.false_eq_true, false_and, ite_false]; exact hx

theorem sample_nf (hJ : Coloured.ExactAt red J) (_ : 1 ≤ innerCut e r)
    (hd : Disjoint ((starHull (Coloured.interiorAt red J))^[3] (nearY red e r P y J)) (farY red e r P y J)) :
    NF (drawnMain red y J) y.trace.height y.trace.floor y.trace.steps.length y.base (outerCut e r false) (outerCut e r true) (innerCut e r)
      ⌊2*((e.regime.v : ℝ)*P)⌋ (WinY e P (y.trace.label y.base e.half.coordinate)) (nearY red e r P y J) (farY red e r P y J) := by
  obtain ⟨w, w0, -, -, -⟩ := sample_walk (y := y) hJ
  refine ⟨fun u h1 h2 => near_piece hh h1 h2, fun u h1 => far_piece hh h1, last_piece hh, fun u hu k h1 h2 h3 => ?_, fun k hk hW => ?_, ?_⟩
  · refine Subset.trans ?_ subset_closure
    have hb : y.trace.height u - k ∈ (drawnMain red y J).tipBand y.base (2*((e.regime.v : ℝ)*P)) := by
      refine h3.imp (fun h => ?_) fun h => ?_
      all_goals
        rw [Int.le_floor, Int.cast_abs] at h
        exact h
    have hf : ((drawnMain red y J).state u).slotTrace k ⊆ (drawnMain red y J).frontier u ((drawnMain red y J).tipBand y.base (2*((e.regime.v : ℝ)*P))) :=
      fun x hx => mem_iUnion₂.2 ⟨k, ⟨h1, h2, .inl hb⟩, hx⟩
    intro x hx
    refine .inl (.inl (.inl (.inr ?_)))
    rcases hu with rfl | rfl
    · exact .inl (hf hx)
    · exact .inr (hf hx)
  · have hs : ((drawnMain red y J).state 0).slotTrace k ⊆ (passagePieces red e r P y J).exteriorWithRetainedRim := by
      by_cases hkd : e.kind = .initialWall
      · simp only [passagePieces, hkd, ite_true]
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact subset_union_left
        · refine Subset.trans (fun x hx => ?_) subset_union_right
          refine mem_iUnion₂.2 ⟨k, ⟨hk0, hk, ?_⟩, hx⟩
          have aw : ∀ z : ℤ, ⌈(e.regime.D : ℝ)*P⌉ ≤ |z| → (e.regime.D : ℝ)*P ≤ |(z:ℝ)| := fun z hz => by
            have := Int.ceil_le.1 hz; rwa [Int.cast_abs] at this
          change _ ≤ |((_ : ℤ) : ℝ)| ∨ _ ≤ |((_ : ℤ) : ℝ)|
          by_cases h4 : y.trace.label y.base e.half.coordinate - (⌈(e.regime.D : ℝ)*P⌉ - 1) ≤ y.trace.height 0 - k
          · right
            have h5 : ¬ _ := fun h => hW ⟨hkd, h4, h⟩
            exact aw _ (le_abs.2 (.inl (by change _ ≤ y.trace.height 0 - k + 1 - y.trace.label y.base e.half.coordinate; omega)))
          · left
            exact aw _ (le_abs.2 (.inr (by change _ ≤ -(y.trace.height 0 - k - y.trace.label y.base e.half.coordinate); omega)))
      · simp only [passagePieces, hkd, ite_false]
        rw [w0] at hk ⊢
        exact rim_closure (w0 ▸ w.geo 0 (Nat.zero_le _)) (capGeo hJ) hk
    exact hs.trans (Subset.trans subset_union_right subset_closure)
  · exact hd.mono_left (starHull_iterate_mono _ _ (k := 0) (m := 3) (by norm_num))

theorem sample_ends (hi : 1 ≤ innerCut e r) (h1 : innerCut e r ≤ outerCut e r false) (h2 : innerCut e r ≤ outerCut e r true)
    (h3 : outerCut e r false < y.base) (h4 : y.base + outerCut e r true < y.trace.steps.length) : TipEnds red e r P y J := by
  have ex0 : ∀ u, tipAt red y J u ∈ (drawnMain red y J).exposed u := fun u => .inl (.inr (tip_slot _))
  have ex1 : ∀ u, 1 ≤ u → tipAt red y J u ∈ (drawnMain red y J).exposed (u-1) := fun u hu => by
    refine .inr ?_
    rw [Nat.sub_add_cancel hu]; exact tip_slot _
  refine ⟨h3.le, h1, h2, ?_, ?_, ?_, ?_⟩
  · exact far_piece hh (.inl (by omega)) (.inl (ex1 _ (by omega)))
  · exact near_piece hh le_rfl (by omega) (.inl (ex0 _))
  · exact near_piece hh (by omega) (by omega) (.inl (ex1 _ (by omega)))
  · exact far_piece hh (.inr ⟨le_rfl, h4⟩) (.inl (ex0 _))

end Sample

end CriticalFK.P1492
