import CriticalFK.P227ReadEq

/-! P227: two legs with the same tokens. A leg is an initial piece of a path. If the markers, their order, the first
directions and the places of the portions agree for two legs, then the portions near the window and the readouts agree. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {P Q C D : Curve} {A : List DirectedPortion} {R S O : Set Sph} {f g : SphereMap}

theorem cut_part (P : Curve) {ρ s t : ℝ} (hρ : ρ ∈ unitInterval) (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) :
    (P.part 0 ρ).part s t = P.part (ρ * s) (ρ * t) := by
  refine N5_2.ofFun_congr fun u hu => ?_
  have h1 : s + (t - s) * u ∈ unitInterval :=
    ⟨by nlinarith [mul_nonneg ht.1 hu.1, mul_nonneg hs.1 (sub_nonneg.2 hu.2)], by nlinarith [mul_le_mul_of_nonneg_right ht.2 hu.1, mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.2 hu.2)]⟩
  rw [N1_1.part_run P hρ h1]
  congr 1; ring

theorem cut_dir (P : Curve) {ρ s t : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) :
    firstDirectionIn R f (P.part 0 ρ) s t = firstDirectionIn R f P (ρ * s) (ρ * t) := by
  have h1 := direction_scale (P := P.part 0 ρ) zero_lt_one le_rfl R f hs ht
  rw [one_mul, one_mul, N1_1.part_zero_one] at h1
  rw [h1, direction_scale hρ hρ1 R f hs ht]

/-- Two curves for which a portion with equal ends and equal first direction is common, if it is in O. -/
structure Duo (R S : Set Sph) (f g : SphereMap) (O : Set Sph) (E : Prop) (C D : Curve) : Prop where
  left : C.Simple
  right : D.Simple
  eq_of : ∀ s t u v : ℝ, 0 ≤ s → s < t → t ≤ 1 → 0 ≤ u → u < v → v ≤ 1 → C.run '' Icc s t ⊆ O → D.run '' Icc u v ⊆ O →
    ((s = 0 ∧ u = 0 ∧ C.start = D.start) ∨ GermOut C D s u) → ((t = 1 ∧ v = 1 ∧ E) ∨ GermIn C D t v) →
    firstDirectionIn R f C s t = firstDirectionIn S g D u v → C.part s t = D.part u v

theorem GermOut.cut (hP : P.Simple) (hQ : Q.Simple) {ρ ρ' s u : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ' : 0 < ρ') (hρ1' : ρ' ≤ 1) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hs1 : s < 1) (hu1 : u < 1) (h : GermOut P Q (ρ * s) (ρ' * u)) : GermOut (P.part 0 ρ) (Q.part 0 ρ') s u := by
  obtain ⟨s', h1, u', h2, h3, h4, h5⟩ := h.small hP hQ (mul_nonneg hρ.le hs) (mul_nonneg hρ'.le hu)
    (show ρ * s < ρ by nlinarith) (show ρ' * u < ρ' by nlinarith)
  have e1 : ρ * (s' / ρ) = s' := mul_div_cancel₀ _ hρ.ne'
  have e2 : ρ' * (u' / ρ') = u' := mul_div_cancel₀ _ hρ'.ne'
  have k1 : s < s' / ρ := (lt_div_iff₀ hρ).2 (by rw [mul_comm]; exact h1.1)
  have k2 : u < u' / ρ' := (lt_div_iff₀ hρ').2 (by rw [mul_comm]; exact h2.1)
  have k3 : s' / ρ ≤ 1 := (div_le_one hρ).2 h1.2
  have k4 : u' / ρ' ≤ 1 := (div_le_one hρ').2 h2.2
  refine ⟨s' / ρ, u' / ρ', k1, k3, k2, k4, ?_⟩
  rw [cut_part P ⟨hρ.le, hρ1⟩ ⟨hs, hs1.le⟩ ⟨hs.trans k1.le, k3⟩, cut_part Q ⟨hρ'.le, hρ1'⟩ ⟨hu, hu1.le⟩ ⟨hu.trans k2.le, k4⟩, e1, e2, h5]

theorem GermIn.cut {ρ ρ' s u : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ' : 0 < ρ') (hρ1' : ρ' ≤ 1) (hs : s ∈ unitInterval) (hu : u ∈ unitInterval)
    (h : GermIn P Q (ρ * s) (ρ' * u)) : GermIn (P.part 0 ρ) (Q.part 0 ρ') s u := by
  obtain ⟨s', u', h1, h2, h3, h4, h5⟩ := h
  have e1 : ρ * (s' / ρ) = s' := mul_div_cancel₀ _ hρ.ne'
  have e2 : ρ' * (u' / ρ') = u' := mul_div_cancel₀ _ hρ'.ne'
  have k1 : s' / ρ < s := (div_lt_iff₀ hρ).2 (by rw [mul_comm]; exact h2)
  have k2 : u' / ρ' < u := (div_lt_iff₀ hρ').2 (by rw [mul_comm]; exact h4)
  have k3 : 0 ≤ s' / ρ := div_nonneg h1 hρ.le
  have k4 : 0 ≤ u' / ρ' := div_nonneg h3 hρ'.le
  refine ⟨s' / ρ, u' / ρ', k3, k1, k4, k2, ?_⟩
  rw [cut_part P ⟨hρ.le, hρ1⟩ ⟨k3, k1.le.trans hs.2⟩ hs, cut_part Q ⟨hρ'.le, hρ1'⟩ ⟨k4, k2.le.trans hu.2⟩ hu, e1, e2, h5]

/-- A germ of the legs is a germ of the paths. -/
theorem GermOut.uncut {ρ ρ' s u : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ' : 0 < ρ') (hρ1' : ρ' ≤ 1) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (h : GermOut (P.part 0 ρ) (Q.part 0 ρ') s u) : GermOut P Q (ρ * s) (ρ' * u) := by
  obtain ⟨s', u', h1, h2, h3, h4, h5⟩ := h
  rw [cut_part P ⟨hρ.le, hρ1⟩ ⟨hs, h1.le.trans h2⟩ ⟨hs.trans h1.le, h2⟩, cut_part Q ⟨hρ'.le, hρ1'⟩ ⟨hu, h3.le.trans h4⟩ ⟨hu.trans h3.le, h4⟩] at h5
  exact ⟨ρ * s', ρ' * u', by nlinarith, by nlinarith [hs.trans h1.le], by nlinarith, by nlinarith [hu.trans h3.le], h5⟩

theorem GermIn.uncut {ρ ρ' s u : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ' : 0 < ρ') (hρ1' : ρ' ≤ 1) (hs : s ≤ 1) (hu : u ≤ 1)
    (h : GermIn (P.part 0 ρ) (Q.part 0 ρ') s u) : GermIn P Q (ρ * s) (ρ' * u) := by
  obtain ⟨s', u', h1, h2, h3, h4, h5⟩ := h
  rw [cut_part P ⟨hρ.le, hρ1⟩ ⟨h1, h2.le.trans hs⟩ ⟨h1.trans h2.le, hs⟩, cut_part Q ⟨hρ'.le, hρ1'⟩ ⟨h3, h4.le.trans hu⟩ ⟨h3.trans h4.le, hu⟩] at h5
  exact ⟨ρ * s', ρ' * u', by positivity, by nlinarith, by positivity, by nlinarith, h5⟩

theorem cut_run (P : Curve) {ρ : ℝ} (hρ : ρ ∈ unitInterval) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) :
    (P.part 0 ρ).run '' Icc s t = P.run '' ((fun x => ρ * x) '' Icc s t) := by
  rw [image_image]
  exact image_congr fun x hx => N1_1.part_run P hρ ⟨hs.trans hx.1, hx.2.trans ht⟩

theorem duo_cut {V : Window} (H : Matches R S V f g P Q) (hP : P.Simple) (hQ : Q.Simple) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρ' : 0 < ρ') (hρ1' : ρ' ≤ 1) {E : Prop} (hE : E → (ρ = 1 ∧ ρ' = 1 ∧ P.finish = Q.finish) ∨ GermIn P Q ρ ρ') :
    Duo R S f g (onSphere V) E (P.part 0 ρ) (Q.part 0 ρ') where
  left := simple_part' hP le_rfl hρ hρ1
  right := simple_part' hQ le_rfl hρ' hρ1'
  eq_of := by
    intro s t u v hs hst ht hu huv hv r1 r2 h0 h1 hd
    have sI : s ∈ unitInterval := ⟨hs, hst.le.trans ht⟩
    have tI : t ∈ unitInterval := ⟨hs.trans hst.le, ht⟩
    have uI : u ∈ unitInterval := ⟨hu, huv.le.trans hv⟩
    have vI : v ∈ unitInterval := ⟨hu.trans huv.le, hv⟩
    have ρI : ρ ∈ unitInterval := ⟨hρ.le, hρ1⟩
    have ρI' : ρ' ∈ unitInterval := ⟨hρ'.le, hρ1'⟩
    have im : ∀ {r a b : ℝ}, 0 < r → (fun x => r * x) '' Icc a b = Icc (r * a) (r * b) := fun hr => image_mul_left_Icc' hr _ _
    rw [cut_part P ρI sI tI, cut_part Q ρI' uI vI]
    rw [cut_run P ρI hs ht, im hρ] at r1
    rw [cut_run Q ρI' hu hv, im hρ'] at r2
    rw [cut_dir P hρ hρ1 sI tI, cut_dir Q hρ' hρ1' uI vI] at hd
    refine portion_eq H hP hQ (mul_nonneg hρ.le hs) (by nlinarith) (by nlinarith [tI.1]) (mul_nonneg hρ'.le hu) (by nlinarith)
      (by nlinarith [vI.1]) r1 r2 ?_ ?_ (Or.inr hd)
    · rcases h0 with ⟨h, h', e⟩ | h
      · rw [N31_6.start_part, N31_6.start_part] at e
        exact Or.inl ⟨by rw [h, mul_zero], by rw [h', mul_zero], e⟩
      · exact Or.inr (h.uncut hρ hρ1 hρ' hρ1' hs hu)
    · rcases h1 with ⟨h, h', e⟩ | h
      · rw [h, h', mul_one, mul_one]
        exact hE e
      · exact Or.inr (h.uncut hρ hρ1 hρ' hρ1' ht hv)

/-- The germs at the common markers agree. -/
def Linked (A : List DirectedPortion) (C D : Curve) : Prop :=
  ∀ a ∈ A, markerPoint a ∈ C.trace → markerPoint a ∈ D.trace →
    ((Tok.mk a).time C < 1 → (Tok.mk a).time D < 1 → GermOut C D ((Tok.mk a).time C) ((Tok.mk a).time D)) ∧
    (0 < (Tok.mk a).time C → 0 < (Tok.mk a).time D → GermIn C D ((Tok.mk a).time C) ((Tok.mk a).time D))

/-- The portion between two tokens, as a set. -/
def piece (C : Curve) (u v : Tok) : Set Sph := C.run '' Icc (u.time C) (v.time C)

structure Alike (A : List DirectedPortion) (R S : Set Sph) (f g : SphereMap) (O : Set Sph) (C D : Curve) : Prop where
  marks : SameMarks A C D
  order : SameOrder A C D
  inside : ∀ u v, Next A C u v → u.time C < v.time C → (piece C u v ⊆ O ↔ piece D u v ⊆ O)
  dir : ∀ u v, Next A C u v → u.time C < v.time C → piece C u v ⊆ O →
    firstDirectionIn R f C (u.time C) (v.time C) = firstDirectionIn S g D (u.time D) (v.time D)

theorem lt_other (al : SameMarks A C D) (ho : SameOrder A C D) {u v : Tok} (n : Next A C u v) (h : u.time C < v.time C) : u.time D < v.time D :=
  not_le.1 fun h' => not_le.2 h ((ho v n.right u n.left).2 h')

theorem piece_part (hC : C.Simple) {u v : Tok} (n : Next A C u v) : (C.part (u.time C) (v.time C)).trace = piece C u v :=
  N15_1.trace_part _ (Tok.time_spec hC n.left).1.1 n.le (Tok.time_spec hC n.right).1.2

theorem Next.not_src (hC : C.Simple) {u v : Tok} (h : u.time C < v.time C) (hu : u ∈ toks A C) : v ≠ Tok.src := by
  rintro rfl
  rw [time_src hC] at h
  exact absurd (Tok.time_spec hC hu).1.1 (not_le.2 h)

theorem Next.not_tgt (hC : C.Simple) {u v : Tok} (h : u.time C < v.time C) (hv : v ∈ toks A C) : u ≠ Tok.tgt := by
  rintro rfl
  rw [time_tgt hC] at h
  exact absurd (Tok.time_spec hC hv).1.2 (not_le.2 h)

/-- **Portions between equal tokens agree.** -/
theorem duo_piece {E : Prop} (H : Duo R S f g O E C D) (hl : Linked A C D) (al : Alike A R S f g O C D)
    (hs : C.start = D.start ∨ C.start ∉ O) {u v : Tok} (n : Next A C u v) (h : u.time C < v.time C) (hi : piece C u v ⊆ O)
    (hv : v = Tok.tgt → E) : C.part (u.time C) (v.time C) = D.part (u.time D) (v.time D) := by
  have h' := lt_other al.marks al.order n h
  have n' := n.other al.marks al.order
  have k1 := Tok.time_spec H.left n.left
  have k2 := Tok.time_spec H.left n.right
  have k3 := Tok.time_spec H.right n'.left
  have k4 := Tok.time_spec H.right n'.right
  refine H.eq_of _ _ _ _ k1.1.1 h k2.1.2 k3.1.1 h' k4.1.2 hi ((al.inside u v n h).1 hi) ?_ ?_ (al.dir u v n h hi)
  · rcases mem_toks.1 n.left with e | e | ⟨a, ha, hap, e⟩
    · have h0 : C.start = D.start := hs.resolve_right fun hh => hh (hi (by
        rw [e] at h ⊢; exact ⟨_, ⟨le_rfl, h.le⟩, (Tok.time_spec H.left (src_mem (A := A))).2⟩))
      exact Or.inl ⟨by rw [e]; exact time_src H.left, by rw [e]; exact time_src H.right, h0⟩
    · exact absurd e (Next.not_tgt H.left h n.right)
    · subst e
      exact Or.inr ((hl a ha hap ((al.marks a ha).1 hap)).1 (h.trans_le k2.1.2) (h'.trans_le k4.1.2))
  · rcases mem_toks.1 n.right with e | e | ⟨a, ha, hap, e⟩
    · exact absurd e (Next.not_src H.left h n.left)
    · exact Or.inl ⟨by rw [e]; exact time_tgt H.left, by rw [e]; exact time_tgt H.right, hv e⟩
    · subst e
      exact Or.inr ((hl a ha hap ((al.marks a ha).1 hap)).2 (k1.1.1.trans_lt h) (k3.1.1.trans_lt h'))

/-- **The readouts of two such legs agree.** -/
theorem duo_read {E : Prop} (H : Duo R S f g O E C D) (hl : Linked A C D) (al : Alike A R S f g O C D)
    (hs : C.start = D.start ∨ C.start ∉ O) (K : Set Sph) {V : Window} (hV : onSphere V ⊆ O)
    (he : (E ∧ C.finish = D.finish) ∨ (C.finish ∉ onSphere V ∧ D.finish ∉ onSphere V)) :
    anchoredReadout K V R f A C = anchoredReadout K V S g A D := by
  refine read_eq H.left H.right K V al.marks al.order fun u v n h => ?_
  have h' := lt_other al.marks al.order n h
  have n' := n.other al.marks al.order
  by_cases hi : piece C u v ⊆ O
  · by_cases hv : v = Tok.tgt ∧ ¬ (E ∧ C.finish = D.finish)
    · right
      obtain ⟨rfl, hv⟩ := hv
      obtain ⟨h1, h2⟩ := he.resolve_left hv
      refine ⟨fun hh => h1 (hh.2 ?_), fun hh => h2 (hh.2 ?_)⟩
      · show C.finish ∈ (C.part _ _).trace
        rw [piece_part H.left n]
        exact ⟨_, ⟨h.le, le_rfl⟩, (Tok.time_spec H.left n.right).2⟩
      · show D.finish ∈ (D.part _ _).trace
        rw [piece_part H.right n']
        exact ⟨_, ⟨h'.le, le_rfl⟩, (Tok.time_spec H.right n'.right).2⟩
    · left
      have hv' : v = Tok.tgt → E ∧ C.finish = D.finish := fun e => by_contra fun hh => hv ⟨e, hh⟩
      have e1 := duo_piece H hl al hs n h hi fun e => (hv' e).1
      have e2 : u.val C = u.val D := by
        rcases mem_toks.1 n.left with rfl | e | ⟨a, -, -, rfl⟩
        · have h0 : C.start = D.start := by
            have := congrArg Curve.start e1
            rw [N31_6.start_part, N31_6.start_part, (Tok.time_spec H.left n.left).2, (Tok.time_spec H.right n'.left).2] at this
            exact this
          simp only [Tok.val, h0]
        · exact absurd e (Next.not_tgt H.left h n.right)
        · rfl
      have e3 : v.val C = v.val D := by
        rcases mem_toks.1 n.right with e | rfl | ⟨a, -, -, rfl⟩
        · exact absurd e (Next.not_src H.left h n.left)
        · simp only [Tok.val, (hv' rfl).2]
        · rfl
      unfold record
      rw [e1, e2, e3, al.dir u v n h hi]
  · right
    have hi' : ¬ piece D u v ⊆ O := fun hh => hi ((al.inside u v n h).2 hh)
    refine ⟨fun hh => hi ?_, fun hh => hi' ?_⟩
    · rw [← piece_part H.left n]; exact hh.2.trans hV
    · rw [← piece_part H.right n']; exact hh.2.trans hV

end CriticalFK.P227
#print axioms CriticalFK.P227.duo_cut
#print axioms CriticalFK.P227.duo_read
