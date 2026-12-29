import CriticalFK.P227Joint

/-! P227: the readout of the common beginning of two legs. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {C₁ C₂ D₁ D₂ : Curve} {A : List DirectedPortion} {R S O : Set Sph} {f g f' g' : SphereMap}

/-- The markers of the common beginning are the common markers. -/
theorem mem_common {ρ₁ ρ₂ : ℝ} (a1 : 0 < ρ₁) (a2 : ρ₁ ≤ 1) (a3 : 0 < ρ₂) (a4 : ρ₂ ≤ 1) (hE : C₁.part 0 ρ₁ = C₂.part 0 ρ₂)
    (hC : ∀ r ∈ unitInterval, ∀ q ∈ unitInterval, C₁.run r = C₂.run q → r ≤ ρ₁ ∧ q ≤ ρ₂) (z : Sph) :
    z ∈ (C₁.part 0 ρ₁).trace ↔ z ∈ C₁.trace ∧ z ∈ C₂.trace := by
  constructor
  · intro h
    exact ⟨prefix_trace_subset ⟨ρ₁, ⟨a1.le, a2⟩, rfl⟩ h, prefix_trace_subset (c := C₂) ⟨ρ₂, ⟨a3.le, a4⟩, rfl⟩ (hE ▸ h)⟩
  · rintro ⟨⟨r, hr, rfl⟩, ⟨q, hq, e⟩⟩
    rw [cut_trace _ a1.le a2]
    exact ⟨r, ⟨hr.1, (hC r hr q hq e.symm).1⟩, rfl⟩

theorem order_common (hC₁ : C₁.Simple) (hC₂ : C₂.Simple) (hD₁ : D₁.Simple) (hD₂ : D₂.Simple) (l₁ : Linked A C₁ D₁) (l₂ : Linked A C₂ D₂)
    (o₁ : SameMarks A C₁ D₁) (o₁' : SameOrder A C₁ D₁) (o₂ : SameMarks A C₂ D₂) (o₂' : SameOrder A C₂ D₂) {ρ₁ ρ₂ σ₁ σ₂ : ℝ} (a1 : 0 < ρ₁) (a2 : ρ₁ ≤ 1)
    (a3 : 0 < ρ₂) (a4 : ρ₂ ≤ 1) (hE : C₁.part 0 ρ₁ = C₂.part 0 ρ₂)
    (hC : ∀ r ∈ unitInterval, ∀ q ∈ unitInterval, C₁.run r = C₂.run q → r ≤ ρ₁ ∧ q ≤ ρ₂)
    (b1 : 0 < σ₁) (b2 : σ₁ ≤ 1) (b3 : 0 < σ₂) (b4 : σ₂ ≤ 1) (hF : D₁.part 0 σ₁ = D₂.part 0 σ₂)
    (hD : ∀ r ∈ unitInterval, ∀ q ∈ unitInterval, D₁.run r = D₂.run q → r ≤ σ₁ ∧ q ≤ σ₂) :
    SameMarks A (C₁.part 0 ρ₁) (D₁.part 0 σ₁) ∧ SameOrder A (C₁.part 0 ρ₁) (D₁.part 0 σ₁) := by
  have hm : SameMarks A (C₁.part 0 ρ₁) (D₁.part 0 σ₁) := fun a ha => by
    rw [mem_common a1 a2 a3 a4 hE hC, mem_common b1 b2 b3 b4 hF hD, o₁ a ha, o₂ a ha]
  refine ⟨hm, fun u hu v hv => ?_⟩
  have hu' : u ∈ toks A (D₁.part 0 σ₁) := hm.toks ▸ hu
  have hv' : v ∈ toks A (D₁.part 0 σ₁) := hm.toks ▸ hv
  have sE := simple_part' hC₁ le_rfl a1 a2
  have sF := simple_part' hD₁ le_rfl b1 b2
  by_cases hvt : v = Tok.tgt
  · subst hvt
    exact iff_of_true (by rw [time_tgt sE]; exact (Tok.time_spec sE hu).1.2) (by rw [time_tgt sF]; exact (Tok.time_spec sF hu').1.2)
  · obtain ⟨v1, v2⟩ := cut_tok hC₁ a1 a2 hv hvt
    obtain ⟨v1', v2'⟩ := cut_tok hD₁ b1 b2 hv' hvt
    by_cases hut : u = Tok.tgt
    · subst hut
      rw [time_tgt sE, time_tgt sF]
      have k1 : 1 ≤ v.time (C₁.part 0 ρ₁) ↔ ρ₁ ≤ v.time C₁ := by rw [v2]; exact ⟨fun h => by nlinarith, fun h => by by_contra hh; nlinarith⟩
      have k2 : 1 ≤ v.time (D₁.part 0 σ₁) ↔ σ₁ ≤ v.time D₁ := by rw [v2']; exact ⟨fun h => by nlinarith, fun h => by by_contra hh; nlinarith⟩
      rw [k1, k2]
      rcases mem_toks.1 hv with rfl | e | ⟨a, ha, hma, rfl⟩
      · rw [time_src hC₁, time_src hD₁]; exact iff_of_false (not_le.2 a1) (not_le.2 b1)
      · exact absurd e hvt
      · have hma' := (hm a ha).1 hma
        have m1 := (mem_common a1 a2 a3 a4 hE hC _).1 hma
        have m2 := (mem_common b1 b2 b3 b4 hF hD _).1 hma'
        exact ⟨fun h => branch_mark hC₁ hC₂ hD₁ hD₂ l₁ l₂ o₁ o₁' o₂ o₂' a1 a2 hC b1 b2 b3 b4 hF ha m1.1 m1.2 h hma',
          fun h => branch_mark hD₁ hD₂ hC₁ hC₂ (linked_symm l₁) (linked_symm l₂) o₁.symm (o₁'.symm o₁) o₂.symm (o₂'.symm o₂) b1 b2 hD
            a1 a2 a3 a4 hE ha m2.1 m2.2 h hma⟩
    · obtain ⟨u1, u2⟩ := cut_tok hC₁ a1 a2 hu hut
      obtain ⟨u1', u2'⟩ := cut_tok hD₁ b1 b2 hu' hut
      have h := o₁' u u1 v v1
      rw [u2, v2, u2', v2', mul_le_mul_iff_right₀ a1, mul_le_mul_iff_right₀ b1] at h
      exact h

theorem fork_trace (hC₁ : C₁.Simple) (hC₂ : C₂.Simple) {ρ₁ ρ₂ : ℝ} (a2 : ρ₁ ≤ 1) (a3 : 0 < ρ₂) (a4 : ρ₂ ≤ 1)
    (hC : ∀ r ∈ unitInterval, ∀ q ∈ unitInterval, C₁.run r = C₂.run q → r ≤ ρ₁ ∧ q ≤ ρ₂) (hE : C₁.part 0 ρ₁ = C₂.part 0 ρ₂)
    {t s₁ s₂ : ℝ} (ht : t ∈ unitInterval) (a1 : 0 < ρ₁) (h1 : ρ₁ ≤ s₁) (h1' : s₁ ≤ 1) (h2 : ρ₂ ≤ s₂) (h2' : s₂ ≤ 1) :
    C₁.run '' Icc (ρ₁ * t) ρ₁ = C₁.run '' Icc (ρ₁ * t) s₁ ∩ C₂.run '' Icc (ρ₂ * t) s₂ := by
  have im : ∀ {r a b : ℝ}, 0 < r → (fun x => r * x) '' Icc a b = Icc (r * a) (r * b) := fun hr => image_mul_left_Icc' hr _ _
  have e : C₁.run '' Icc (ρ₁ * t) ρ₁ = C₂.run '' Icc (ρ₂ * t) ρ₂ := by
    have e1 := cut_run C₁ ⟨a1.le, a2⟩ ht.1 le_rfl
    have e2 := cut_run C₂ ⟨a3.le, a4⟩ ht.1 le_rfl
    rw [im a1, mul_one] at e1
    rw [im a3, mul_one] at e2
    rw [← e1, ← e2, hE]
  refine Subset.antisymm (fun z hz => ⟨image_mono (Icc_subset_Icc_right h1) hz, ?_⟩) ?_
  · rw [e] at hz; exact image_mono (Icc_subset_Icc_right h2) hz
  · rintro _ ⟨⟨r, hr, rfl⟩, ⟨q, hq, e3⟩⟩
    exact ⟨r, ⟨hr.1, (hC r ⟨(mul_nonneg a1.le ht.1).trans hr.1, hr.2.trans h1'⟩ q ⟨(mul_nonneg a3.le ht.1).trans hq.1, hq.2.trans h2'⟩ e3.symm).1⟩, rfl⟩

/-- **The readout of the common beginning is determined by the two legs.** -/
theorem joint_read {E₁ E₂ : Prop} (H₁ : Duo R S f g O E₁ C₁ D₁) (H₂ : Duo R S f' g' O E₂ C₂ D₂) (l₁ : Linked A C₁ D₁) (l₂ : Linked A C₂ D₂)
    (al₁ : Alike A R S f g O C₁ D₁) (al₂ : Alike A R S f' g' O C₂ D₂) (e₁ : E₁) (e₂ : E₂) (hs : C₁.start = D₁.start ∨ C₁.start ∉ O)
    (sC : C₁.start = C₂.start) (sD : D₁.start = D₂.start) (mC : Meets C₁ C₂) (mD : Meets D₁ D₂)
    (pC : ∃ c : Curve, c.Nontrivial ∧ c.Prefix C₁ ∧ c.Prefix C₂) (pD : ∃ c : Curve, c.Nontrivial ∧ c.Prefix D₁ ∧ c.Prefix D₂)
    (hO : frontier R ∩ O = frontier S ∩ O) (K : Set Sph) {V : Window} (hV : onSphere V ⊆ O)
    (kC₁ : ∀ u v, Next A C₁ u v → (piece C₁ u v ∩ K).Nonempty → piece C₁ u v ⊆ O)
    (kC₂ : ∀ u v, Next A C₂ u v → (piece C₂ u v ∩ K).Nonempty → piece C₂ u v ⊆ O)
    (kD₁ : ∀ u v, Next A D₁ u v → (piece D₁ u v ∩ K).Nonempty → piece D₁ u v ⊆ O)
    (kD₂ : ∀ u v, Next A D₂ u v → (piece D₂ u v ∩ K).Nonempty → piece D₂ u v ⊆ O) :
    anchoredReadout K V R f A (commonPrefix C₁ C₂) = anchoredReadout K V S g A (commonPrefix D₁ D₂) := by
  have hC₁ := H₁.left
  have hC₂ := H₂.left
  have hD₁ := H₁.right
  have hD₂ := H₂.right
  obtain ⟨ρ₁, ρ₂, a1, a2, a3, a4, c1, c2, hC⟩ := branch_point hC₁ hC₂ sC mC pC
  obtain ⟨σ₁, σ₂, b1, b2, b3, b4, d1, d2, hD⟩ := branch_point hD₁ hD₂ sD mD pD
  have hE := c1.symm.trans c2
  have hF := d1.symm.trans d2
  rw [c1, d1]
  obtain ⟨hm, ho⟩ := order_common hC₁ hC₂ hD₁ hD₂ l₁ l₂ al₁.marks al₁.order al₂.marks al₂.order a1 a2 a3 a4 hE hC b1 b2 b3 b4 hF hD
  have sE := simple_part' hC₁ le_rfl a1 a2
  have sF := simple_part' hD₁ le_rfl b1 b2
  have im : ∀ {r a b : ℝ}, 0 < r → (fun x => r * x) '' Icc a b = Icc (r * a) (r * b) := fun hr => image_mul_left_Icc' hr _ _
  refine read_eq sE sF K V hm ho fun u v n h => ?_
  have hut := Next.not_tgt sE h n.right
  have n' := n.other hm ho
  have h' := lt_other hm ho n h
  obtain ⟨u1, u2⟩ := cut_tok hC₁ a1 a2 n.left hut
  obtain ⟨u1', u2'⟩ := cut_tok hD₁ b1 b2 n'.left hut
  have uI := (Tok.time_spec sE n.left).1
  have uI' := (Tok.time_spec sF n'.left).1
  have vI := (Tok.time_spec sE n.right).1
  have vI' := (Tok.time_spec sF n'.right).1
  have hst : ∀ {W : Set Sph}, W ⊆ O → C₁.start ∈ W → C₁.start = D₁.start := fun hW hh => hs.resolve_right fun k => k (hW hh)
  by_cases hvt : v = Tok.tgt
  · subst hvt
    have n2 : Next A (C₂.part 0 ρ₂) u Tok.tgt := hE ▸ n
    have n2' : Next A (D₂.part 0 σ₂) u Tok.tgt := hF ▸ n'
    have w1 : u.time (C₁.part 0 ρ₁) < 1 := by rwa [time_tgt sE] at h
    have w1' : u.time (D₁.part 0 σ₁) < 1 := by rwa [time_tgt sF] at h'
    obtain ⟨v₁, m1, q1⟩ := next_after hC₁ a1 a2 n w1
    obtain ⟨v₂, m2, q2⟩ := next_after hC₂ a3 a4 n2 (hE ▸ w1)
    obtain ⟨-, u3⟩ := cut_tok hC₂ a3 a4 n2.left hut
    obtain ⟨-, u3'⟩ := cut_tok hD₂ b3 b4 n2'.left hut
    rw [← hE] at u3
    rw [← hF] at u3'
    have r1 : u.time C₁ < v₁.time C₁ := lt_of_lt_of_le (by rw [u2]; nlinarith) q1
    have r2 : u.time C₂ < v₂.time C₂ := lt_of_lt_of_le (by rw [u3]; nlinarith) q2
    -- the next tokens on the other side come after the branch point
    have late : ∀ {G G' : Curve} {γ γ' : ℝ} {v : Tok}, G.Simple → G'.Simple → 0 < γ → γ ≤ 1 → 0 < γ' → γ' ≤ 1 →
        toks A (G.part 0 γ) = toks A (G'.part 0 γ') → SameOrder A (G.part 0 γ) (G'.part 0 γ') → v ∈ toks A G → v ∈ toks A G' → γ ≤ v.time G → γ' ≤ v.time G' := by
      intro G G' γ γ' v hG hG' g1 g2 g3 g4 ht hor hvG hvG' hv
      have s1 := simple_part' hG le_rfl g1 g2
      have s2 := simple_part' hG' le_rfl g3 g4
      by_cases e : v = Tok.tgt
      · rw [e, time_tgt hG']; exact g4
      by_contra hlt
      rw [not_le] at hlt
      have k1 := cut_tok' hG' g3 g4 hvG' e hlt.le
      have k2 : v ∈ toks A (G.part 0 γ) := ht ▸ k1
      have k3 := (cut_tok hG g1 g2 k2 e).2
      have k4 := (cut_tok hG' g3 g4 k1 e).2
      have k5 : 1 ≤ v.time (G'.part 0 γ') := by
        have := (hor _ tgt_mem v k2).1 (by rw [time_tgt s1]; by_contra hh; rw [k3] at hv; nlinarith)
        rwa [time_tgt s2] at this
      rw [k4] at hlt
      nlinarith
    have m1' := m1.other al₁.marks al₁.order
    have m2' := m2.other al₂.marks al₂.order
    have r1' := lt_other al₁.marks al₁.order m1 r1
    have r2' := lt_other al₂.marks al₂.order m2 r2
    have q1' := late hC₁ hD₁ a1 a2 b1 b2 hm.toks ho m1.right m1'.right q1
    have q2' := late hC₂ hD₂ a3 a4 b3 b4 (by rw [← hE, ← hF]; exact hm.toks) (by rw [← hE, ← hF]; exact ho) m2.right m2'.right q2
    have t1 := fork_trace hC₁ hC₂ a2 a3 a4 hC hE uI a1 q1 (Tok.time_spec hC₁ m1.right).1.2 q2 (Tok.time_spec hC₂ m2.right).1.2
    have t2 := fork_trace hD₁ hD₂ b2 b3 b4 hD hF uI' b1 q1' (Tok.time_spec hD₁ m1'.right).1.2 q2' (Tok.time_spec hD₂ m2'.right).1.2
    rw [← u2, ← u3] at t1
    rw [← u2', ← u3'] at t2
    change _ = piece C₁ u v₁ ∩ piece C₂ u v₂ at t1
    change _ = piece D₁ u v₁ ∩ piece D₂ u v₂ at t2
    have p1 : (C₁.part 0 ρ₁).part (u.time (C₁.part 0 ρ₁)) (Tok.tgt.time (C₁.part 0 ρ₁)) = C₁.part (u.time C₁) ρ₁ := by
      rw [cut_part C₁ ⟨a1.le, a2⟩ uI vI, time_tgt sE, mul_one, ← u2]
    have p2 : (D₁.part 0 σ₁).part (u.time (D₁.part 0 σ₁)) (Tok.tgt.time (D₁.part 0 σ₁)) = D₁.part (u.time D₁) σ₁ := by
      rw [cut_part D₁ ⟨b1.le, b2⟩ uI' vI', time_tgt sF, mul_one, ← u2']
    have u0 := (Tok.time_spec hC₁ u1).1.1
    have u0' := (Tok.time_spec hD₁ u1').1.1
    have ltu : u.time C₁ < ρ₁ := by rw [u2]; nlinarith
    have ltu' : u.time D₁ < σ₁ := by rw [u2']; nlinarith
    have T1 : (C₁.part (u.time C₁) ρ₁).trace = piece C₁ u v₁ ∩ piece C₂ u v₂ := by rw [N15_1.trace_part _ u0 ltu.le a2, t1]
    have T2 : (D₁.part (u.time D₁) σ₁).trace = piece D₁ u v₁ ∩ piece D₂ u v₂ := by rw [N15_1.trace_part _ u0' ltu'.le b2, t2]
    by_cases hi : piece C₁ u v₁ ⊆ O ∧ piece C₂ u v₂ ⊆ O
    · left
      have hs2 : C₂.start = D₂.start ∨ C₂.start ∉ O := by rw [← sC, ← sD]; exact hs
      have z1 := duo_piece H₁ l₁ al₁ hs m1 r1 hi.1 fun _ => e₁
      have z2 := duo_piece H₂ l₂ al₂ hs2 m2 r2 hi.2 fun _ => e₂
      have w2 : piece C₁ u v₁ = piece D₁ u v₁ := by rw [← piece_part hC₁ m1, z1, piece_part hD₁ m1']
      have w3 : piece C₂ u v₂ = piece D₂ u v₂ := by rw [← piece_part hC₂ m2, z2, piece_part hD₂ m2']
      have w4 : C₁.part (u.time C₁) ρ₁ = D₁.part (u.time D₁) σ₁ := by
        refine prefix_unique (α := C₁.part (u.time C₁) (v₁.time C₁)) (simple_part' hC₁ u0 r1 (Tok.time_spec hC₁ m1.right).1.2)
          (P226.part_prefix hC₁ u0 r1 (Tok.time_spec hC₁ m1.right).1.2 ⟨ltu, q1⟩) ?_ ?_
        · rw [z1]; exact P226.part_prefix hD₁ u0' r1' (Tok.time_spec hD₁ m1'.right).1.2 ⟨ltu', q1'⟩
        · rw [T1, T2, w2, w3]
      have fin : (C₁.part 0 ρ₁).finish = (D₁.part 0 σ₁).finish := by
        have := congrArg Curve.finish w4
        rwa [N31_6.finish_part, N31_6.finish_part] at this ⊢
      have e2 : u.val (C₁.part 0 ρ₁) = u.val (D₁.part 0 σ₁) := by
        rcases mem_toks.1 n.left with rfl | e | ⟨a, -, -, rfl⟩
        · have h0 : C₁.start = D₁.start := hst hi.1 ⟨_, ⟨le_rfl, m1.le⟩, (Tok.time_spec hC₁ m1.left).2⟩
          simp only [Tok.val, N31_6.start_part]
          exact Prod.ext (congrArg Endpoint.source h0) h0
        · exact absurd e hut
        · rfl
      unfold record
      rw [p1, p2, w4, e2]
      congr 1
      · simp only [Tok.val, fin]
      · rw [cut_dir C₁ a1 a2 uI vI, cut_dir D₁ b1 b2 uI' vI', time_tgt sE, time_tgt sF, mul_one, mul_one, ← u2, ← u2']
        have con : (∃ x ∈ Ioc (u.time C₁) ρ₁, C₁.run x ∈ frontier R) ↔ ∃ x ∈ Ioc (u.time D₁) σ₁, D₁.run x ∈ frontier S := by
          have hsub : C₁.run '' Icc (u.time C₁) ρ₁ ⊆ O := (t1.subset.trans inter_subset_left).trans hi.1
          have eim : C₁.run '' Icc (u.time C₁) ρ₁ = D₁.run '' Icc (u.time D₁) σ₁ := by rw [t1, t2, w2, w3]
          have est : C₁.run (u.time C₁) = D₁.run (u.time D₁) := by
            have := congrArg Curve.start w4
            rwa [N31_6.start_part, N31_6.start_part] at this
          constructor
          · rintro ⟨x, hx, hxR⟩
            obtain ⟨y, hy, e⟩ := eim.subset (mem_image_of_mem _ ⟨hx.1.le, hx.2⟩)
            refine ⟨y, ⟨lt_of_le_of_ne hy.1 fun e' => ?_, hy.2⟩, e ▸ (hO.subset ⟨hxR, hsub (mem_image_of_mem _ ⟨hx.1.le, hx.2⟩)⟩).1⟩
            rw [← e', ← est] at e
            exact hx.1.ne (hC₁ ⟨u0, ltu.le.trans a2⟩ ⟨u0.trans hx.1.le, hx.2.trans a2⟩ e)
          · rintro ⟨x, hx, hxR⟩
            obtain ⟨y, hy, e⟩ := eim.superset (mem_image_of_mem _ ⟨hx.1.le, hx.2⟩)
            refine ⟨y, ⟨lt_of_le_of_ne hy.1 fun e' => ?_, hy.2⟩, e ▸ (hO.superset ⟨hxR, hsub (eim.superset (mem_image_of_mem _ ⟨hx.1.le, hx.2⟩))⟩).1⟩
            rw [← e', est] at e
            exact hx.1.ne (hD₁ ⟨u0', ltu'.le.trans b2⟩ ⟨u0'.trans hx.1.le, hx.2.trans b2⟩ e)
        by_cases hh : ∃ x ∈ Ioc (u.time C₁) ρ₁, C₁.run x ∈ frontier R
        · rw [direction_mono R f C₁ q1 hh, direction_mono S g D₁ q1' (con.1 hh)]
          exact al₁.dir u v₁ m1 r1 hi.1
        · unfold firstDirectionIn
          rw [ite_eq_right hh, ite_eq_right fun hh' => hh (con.2 hh')]
    · right
      have hi' : ¬ (piece D₁ u v₁ ⊆ O ∧ piece D₂ u v₂ ⊆ O) := fun hh =>
        hi ⟨(al₁.inside u v₁ m1 r1).2 hh.1, (al₂.inside u v₂ m2 r2).2 hh.2⟩
      constructor
      · rintro ⟨⟨z, hz, hzK⟩, -⟩
        change z ∈ (Curve.part _ _ _).trace at hz
        rw [p1, T1] at hz
        exact hi ⟨kC₁ u v₁ m1 ⟨z, hz.1, hzK⟩, kC₂ u v₂ m2 ⟨z, hz.2, hzK⟩⟩
      · rintro ⟨⟨z, hz, hzK⟩, -⟩
        change z ∈ (Curve.part _ _ _).trace at hz
        rw [p2, T2] at hz
        exact hi' ⟨kD₁ u v₁ m1' ⟨z, hz.1, hzK⟩, kD₂ u v₂ m2' ⟨z, hz.2, hzK⟩⟩
  · obtain ⟨v1, v2⟩ := cut_tok hC₁ a1 a2 n.right hvt
    obtain ⟨v1', v2'⟩ := cut_tok hD₁ b1 b2 n'.right hvt
    have m : Next A C₁ u v := by
      refine ⟨u1, v1, by rw [u2, v2]; exact mul_le_mul_of_nonneg_left n.le a1.le, fun c hc => ?_⟩
      by_cases hcv : v.time C₁ ≤ c.time C₁
      · exact Or.inr hcv
      · rw [not_le] at hcv
        have hvρ : v.time C₁ ≤ ρ₁ := by rw [v2]; nlinarith [vI.2]
        have hct : c ≠ Tok.tgt := by rintro rfl; rw [time_tgt hC₁] at hcv; exact absurd (Tok.time_spec hC₁ v1).1.2 (not_le.2 hcv)
        have hc' := cut_tok' hC₁ a1 a2 hc hct (hcv.le.trans hvρ)
        have hc2 := (cut_tok hC₁ a1 a2 hc' hct).2
        rcases n.none c hc' with h6 | h6
        · left; rw [hc2, u2]; exact mul_le_mul_of_nonneg_left h6 a1.le
        · right; rw [hc2, v2]; exact mul_le_mul_of_nonneg_left h6 a1.le
    have r : u.time C₁ < v.time C₁ := by rw [u2, v2]; exact mul_lt_mul_of_pos_left h a1
    have m' := m.other al₁.marks al₁.order
    have p1 : (C₁.part 0 ρ₁).part (u.time (C₁.part 0 ρ₁)) (v.time (C₁.part 0 ρ₁)) = C₁.part (u.time C₁) (v.time C₁) := by
      rw [cut_part C₁ ⟨a1.le, a2⟩ uI vI, ← u2, ← v2]
    have p2 : (D₁.part 0 σ₁).part (u.time (D₁.part 0 σ₁)) (v.time (D₁.part 0 σ₁)) = D₁.part (u.time D₁) (v.time D₁) := by
      rw [cut_part D₁ ⟨b1.le, b2⟩ uI' vI', ← u2', ← v2']
    by_cases hi : piece C₁ u v ⊆ O
    · left
      have z1 := duo_piece H₁ l₁ al₁ hs m r hi fun e => absurd e hvt
      have e2 : u.val (C₁.part 0 ρ₁) = u.val (D₁.part 0 σ₁) := by
        rcases mem_toks.1 n.left with rfl | e | ⟨a, -, -, rfl⟩
        · have h0 : C₁.start = D₁.start := hst hi ⟨_, ⟨le_rfl, m.le⟩, (Tok.time_spec hC₁ m.left).2⟩
          simp only [Tok.val, N31_6.start_part]
          exact Prod.ext (congrArg Endpoint.source h0) h0
        · exact absurd e hut
        · rfl
      have e3 : v.val (C₁.part 0 ρ₁) = v.val (D₁.part 0 σ₁) := by
        rcases mem_toks.1 n.right with e | e | ⟨a, -, -, rfl⟩
        · exact absurd e (Next.not_src sE h n.left)
        · exact absurd e hvt
        · rfl
      unfold record
      rw [p1, p2, z1, e2, e3, cut_dir C₁ a1 a2 uI vI, cut_dir D₁ b1 b2 uI' vI', ← u2, ← v2, ← u2', ← v2', al₁.dir u v m r hi]
    · right
      have hi' : ¬ piece D₁ u v ⊆ O := fun hh => hi ((al₁.inside u v m r).2 hh)
      refine ⟨fun hh => hi ?_, fun hh => hi' ?_⟩
      · have := hh.2
        change (Curve.part _ _ _).trace ⊆ _ at this
        rw [p1, piece_part hC₁ m] at this; exact this.trans hV
      · have := hh.2
        change (Curve.part _ _ _).trace ⊆ _ at this
        rw [p2, piece_part hD₁ m'] at this; exact this.trans hV

end CriticalFK.P227
#print axioms CriticalFK.P227.joint_read
