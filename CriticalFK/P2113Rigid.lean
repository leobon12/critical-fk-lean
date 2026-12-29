import CriticalFK.P2113Places

/-! P2113: lengths of arcs are rigid (`Duo.rigid`): a combination of marked places is one pair of readings at the lower caller, and such a pair is one constant for both runs or of the order of the scale in both. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1995 P2069

section duo
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ} {p' : PrimaryData Ω'} {z' : Ω' × MosaicMarks} {h' : ℕ}
variable (D : Duo p z h p' z' h')
include D

/-- The callers (i,n) have one name. -/
theorem Duo.name_addr (i n : ℕ) : ∃ a b, Name h h' a b ∧ ∀ j, ((run p z h).stage j).addr i n = a ∧ ((run p' z' h').stage j).addr i n = b := by
  cases hr : (mosaicRequests h)[i]? with
  | none =>
    have hr' : (mosaicRequests h')[i]? = none := by rw [List.getElem?_eq_none_iff] at hr ⊢; rwa [D.form.length]
    refine ⟨[], [], .inl ⟨rfl, rfl⟩, fun j => ⟨?_, ?_⟩⟩ <;> unfold Stage.addr
    · rw [show ((run p z h).stage j).req i = none from hr]; rfl
    · rw [show ((run p' z' h').stage j).req i = none from hr']; rfl
  | some r =>
    obtain ⟨r', hr', -, hl⟩ := D.partner hr
    refine ⟨r.address.take n, r'.address.take n, .inr ⟨i, min n r.address.length, r, r', hr, hr', min_le_right _ _, hl ▸ min_le_right _ _, ?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
    · rw [← List.take_take, List.take_length]
    · rw [← hl, ← List.take_take, List.take_length]
    · unfold Stage.addr; rw [show ((run p z h).stage j).req i = some r from hr]; rfl
    · unfold Stage.addr; rw [show ((run p' z' h').stage j).req i = some r' from hr']; rfl

/-- **Readings pass down the designated bridges.** -/
theorem Duo.down {a b a' b' : S12.Address} (hn : Name h h' a b) (hn' : Name h h' a' b') {y y'} (H : Both (run p z h) (run p' z' h') (Rings p z h p' z' h') a b y y')
    (hB : ∃ᶠ j in atTop, ((run p z h).stage j).Bridged a a') : Both (run p z h) (run p' z' h') (Rings p z h p' z' h') a' b' y y' := by
  let P : ℕ → ℕ → S12.Address → S12.Address → Prop := fun j i m n => ∃ w e s k, P965.BornAt (p.finite j z.1) (p.scale j) h z.2 m n i w e ∧ e.step = .bridge s k
  have G : ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → ∀ (i₂ : ℕ) (s : MosaicRequest), (mosaicRequests h)[i₂]? = some s → ∀ k ≤ s.address.length, P j i r.address (s.address.take k) → ∃ᶠ j in atTop, P j i r.address (s.address.take k) :=
    P2111.ev_list (A := fun i r j => ∀ (i₂ : ℕ) (s : MosaicRequest), (mosaicRequests h)[i₂]? = some s → ∀ k ≤ s.address.length, P j i r.address (s.address.take k) → ∃ᶠ j in atTop, P j i r.address (s.address.take k)) fun i r _ =>
      P2111.ev_list (A := fun i₂ s j => ∀ k ≤ s.address.length, P j i r.address (s.address.take k) → ∃ᶠ j in atTop, P j i r.address (s.address.take k)) fun i₂ s _ =>
        P2111.ev_le (A := fun k j => P j i r.address (s.address.take k) → ∃ᶠ j in atTop, P j i r.address (s.address.take k)) fun k _ => by
          by_cases hf : ∃ᶠ j in atTop, P j i r.address (s.address.take k)
          · exact .of_forall fun _ _ => hf
          · exact (not_frequently.1 hf).mono fun j a b => (a b).elim
  obtain ⟨j, hb, g⟩ := (hB.and_eventually G).exists
  have key : ∀ c, ((run p z h).stage j).Bridged a c → ∀ d, Name h h' c d → Both (run p z h) (run p' z' h') (Rings p z h p' z' h') c d y y' := by
    intro c hc
    induction hc with
    | refl => intro d hd; cases D.fun_name hn hd; exact H
    | @tail c c' _ hc ih =>
      intro d hd
      obtain ⟨i, w, e, s, k, ⟨r, h1, rfl, hj⟩, h2, h3⟩ := hc
      have h1 : (mosaicRequests h)[i]? = some r := h1
      obtain ⟨r', h4, -, -⟩ := D.partner h1
      have hf : ∃ᶠ j in atTop, P j i r.address c' := by
        rcases id hd with ⟨rfl, -⟩ | ⟨i₂, l, t, t', c1, c2, c3, -, rfl, -⟩
        · exact g i r h1 i r h1 0 (Nat.zero_le _) ⟨w, e, s, k, h2, h3⟩
        · exact g i r h1 i₂ t c1 l c3 ⟨w, e, s, k, h2, h3⟩
      obtain ⟨b1, b2⟩ := D.bridge h1 h4 hj hd hf
      exact (ih _ (name_of D h1 h4)).up b1 b2
  exact key _ hb _ hn'

/-- **Lengths of arcs are rigid.** -/
theorem Duo.rigid : Rigid (run p z h).stage (run p' z' h').stage := by
  intro B i n i' n' q₁ q₂ q₃ q₄ l l' σ _ _
  obtain ⟨a, b, hn, ha⟩ := D.name_addr i n
  obtain ⟨a', b', hn', ha'⟩ := D.name_addr i' n'
  by_cases hB : ∃ᶠ j in atTop, ((run p z h).stage j).Bridged a a'
  swap
  · refine (not_frequently.1 hB).mono fun j hj hb => ?_
    rw [(ha j).1, (ha' j).1] at hb
    exact (hj hb).elim
  obtain ⟨y₁, x₁, H₁, T₁⟩ := D.spots q₁ l a b hn
  obtain ⟨y₂, x₂, H₂, T₂⟩ := D.spots q₂ l a b hn
  obtain ⟨y₃, x₃, H₃, T₃⟩ := D.spots q₃ l' a' b' hn'
  obtain ⟨y₄, x₄, H₄, T₄⟩ := D.spots q₄ l' a' b' hn'
  have key : ∀ᶠ j in atTop, (|y₁ j - y₂ j + σ * (y₃ j - y₄ j)| ≤ B ∨ |x₁ j - x₂ j + σ * (x₃ j - x₄ j)| ≤ B) → y₁ j - y₂ j + σ * (y₃ j - y₄ j) = x₁ j - x₂ j + σ * (x₃ j - x₄ j) := by
    have big : ∀ {P : ℕ → ℝ} {y : ℕ → ℤ}, Tendsto P atTop atTop → (Rises P y ∨ Rises P fun j => - y j) → ∀ᶠ j in atTop, ¬ |y j| ≤ B := by
      rintro P y hP (h | h) <;> filter_upwards [h.ge hP (B + 1)] with j hj h <;> have := abs_le.1 h <;> omega
    rcases D.dich hn' ((D.down hn hn' (H₁.sub H₂) hB).add ((H₃.sub H₄).zsmul σ)) with ⟨c, h1, h2⟩ | ⟨h1, h2⟩
    · filter_upwards [h1, h2] with j h1 h2 _ using h1.trans h2.symm
    · filter_upwards [big D.one.site.ready.base.scale h1, big D.two.site.ready.base.scale h2] with j h1 h2 h3
      exact (h3.elim h1 h2).elim
  filter_upwards [key, T₁, T₂, T₃, T₄] with j k t₁ t₂ t₃ t₄ _ v₁ v₂ v₃ v₄ w₁ w₂ w₃ w₄ r₁ r₂ r₃ r₄ s₁ s₂ s₃ s₄
  rw [(ha j).1] at r₁ r₂
  rw [(ha' j).1] at r₃ r₄
  rw [(ha j).2] at s₁ s₂
  rw [(ha' j).2] at s₃ s₄
  obtain ⟨rfl, rfl⟩ := t₁ _ _ r₁ s₁
  obtain ⟨rfl, rfl⟩ := t₂ _ _ r₂ s₂
  obtain ⟨rfl, rfl⟩ := t₃ _ _ r₃ s₃
  obtain ⟨rfl, rfl⟩ := t₄ _ _ r₄ s₄
  exact k
end duo

end CriticalFK.P2113
#print axioms CriticalFK.P2113.Duo.rigid
