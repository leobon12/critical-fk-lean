import CriticalFK.P2116Source

/-! P2116: orientation and number of branches of the transport from a sweep to a consumer settle: consumers which read a side (`use_side`), jumps (`use_two`), and disks which are kept whole (`use_rim`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2116
open I01 P965 P1649
open P2115 (Settles World Ctx Fixed)
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd)

/-- The label number d of S is the label number b of T. -/
def Common (S T : List (ℕ × ℕ)) (d b : ℤ) : Prop := ∃ (v d' b' : ℕ), (v, d') ∈ S ∧ (v, b') ∈ T ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b

/-- The direction of the transport is the one of σ, or all common labels have the number 0 in the consumer. -/
def Straight {ι : Type} (F : Filter ι) (σ : ℤ) (S T : ι → List (ℕ × ℕ)) : Prop := ∀ᶠ j in F, transportReversed (S j) (T j) = decide (σ = -1) ∨ ∀ d b, Common (S j) (T j) d b → b = 0

variable {W : World} {a n : W.ι → S12.Address} {t u l : W.ι → ℕ} {s₀ s : F14.Side} {S T : W.ι → List (ℕ × ℕ)}

/-- The numbers of the labels in S. -/
abbrev Nm (S : W.ι → List (ℕ × ℕ)) : W.ι → ℕ → ℤ → Prop := fun j v d => ∃ d' : ℕ, (d' : ℤ) = d ∧ (v, d') ∈ S j

theorem common_iff {j : W.ι} {d b : ℤ} : Common (S j) (T j) d b ↔ ∃ v, Nm S j v d ∧ ∃ b' : ℕ, (b' : ℤ) = b ∧ (v, b') ∈ T j :=
  ⟨fun ⟨v, d', b', h1, h2, h3, h4⟩ => ⟨v, ⟨d', h3, h1⟩, b', h4, h2⟩, fun ⟨v, ⟨d', h3, h1⟩, b', h4, h2⟩ => ⟨v, d', b', h1, h2, h3, h4⟩⟩

theorem of_vals {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (H : ∃ 𝒲, (∀ V ∈ 𝒲, ∀ V' ∈ 𝒲, Settles W.F fun j => V j = V' j) ∧ Vals W.F σ 𝒲 fun j => Common (S j) (T j))
    (hD : Straight W.F σ S T) : Fixed W.F fun j => carry2 (S j) (T j) :=
  let ⟨_, h1, h2⟩ := H
  h2.fixed hσ h1 (.of_forall fun _ _ _ => .rfl) hD

/-- **Consumers which read a side** from the active slot down to the height lo. -/
theorem use_side (C : Ctx W) (Z : Free W) (P : Sweep W (Nm S) a t u s₀) (hn : W.Rd n) (hl : W.Cut n l) (s : F14.Side) {lo : W.ι → ℤ} (hlo : W.HP n s l lo)
    (hr : ∀ᶠ j in W.F, -1 ≤ lo j ∧ lo j ≤ len W n l s j) (hT : ∀ᶠ j in W.F, ∀ v (b : ℕ), (v, b) ∈ T j ↔ Dep (W.x j) (n j) (l j) s b v ∧ (b : ℤ) ≤ len W n l s j - lo j)
    (hD : Straight W.F (sg s₀ * sg s) S T) : Fixed W.F fun j => carry2 (S j) (T j) := by
  refine of_vals (mul_or (sg_or _) (sg_or _)) ?_ hD
  rcases P.seen_rd C Z hn with h | ⟨tb, 𝒱, e, B⟩
  · refine ⟨∅, by simp, .none ?_⟩
    filter_upwards [h, hT, C.alive n hn] with j h1 h2 H d b h3
    obtain ⟨v, h4, b', rfl, h5⟩ := common_iff.1 h3
    rcases ((h2 v b').1 h5).1 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨g, -, h⟩
    · exact (h1 v d h4).1 _ (h.bd H)
    · exact (h1 v d h4).1 _ (h.bd H)
    · exact (h1 v d h4).1 _ (h.bd H)
  · have := B.side C hl s hlo hr (R := fun j => Common (S j) (T j)) (by
      filter_upwards [hT, hr] with j h2 h3 d b
      rw [common_iff]
      constructor
      · rintro ⟨v, h4, b', rfl, h5⟩
        obtain ⟨h6, h7⟩ := (h2 v b').1 h5
        exact ⟨len W n l s j - b', by omega, by omega, ⟨v, by rwa [sub_sub_cancel], h4⟩, by ring⟩
      · rintro ⟨y, h4, h5, ⟨v, h6, h7⟩, rfl⟩
        obtain ⟨b', hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ len W n l s j - y by omega)
        exact ⟨v, h7, b', hb.symm, (h2 v b').2 ⟨by rw [← hb]; exact h6, by omega⟩⟩)
    rwa [neg_mul, neg_neg] at this

/-- Whether a place of a side has a number settles. -/
theorem place_num (C : Ctx W) (Z : Free W) (P : Sweep W (Nm S) a t u s₀) (hn : W.Rd n) (hl : W.Cut n l) (s : F14.Side) {y : W.ι → ℤ} (hy : W.HP n s l y)
    (hr : ∀ᶠ j in W.F, -1 ≤ y j ∧ y j ≤ len W n l s j) {v : W.ι → ℕ} (hv : ∀ᶠ j in W.F, Dep (W.x j) (n j) (l j) s (len W n l s j - y j) (v j)) :
    Settles W.F fun j => ∃ d, Nm S j (v j) d := by
  have bd : ∀ᶠ j in W.F, Bd (W.x j) (n j) (l j) (v j) := by
    filter_upwards [hv, C.alive n hn] with j h H
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨g, -, h⟩
    · exact h.bd H
    · exact h.bd H
    · exact h.bd H
  rcases P.seen_rd C Z hn with h | ⟨tb, 𝒱, e, B⟩
  · exact .inr ((h.and bd).mono fun j h ⟨d, h1⟩ => (h.1 _ d h1).1 _ h.2)
  rcases B.early l hl with o | o
  swap
  · exact .inr ((o.and bd).mono fun j h ⟨d, h1⟩ => h.1 _ d h1 h.2)
  have e1 : ∀ᶠ j in W.F, ∀ d, Rs W (Nm S) n l s j (y j) d ↔ Nm S j (v j) d := hv.mono fun j h d => ⟨fun ⟨w, h1, h2⟩ => h1.val h ▸ h2, fun h1 => ⟨_, h, h1⟩⟩
  rcases C.hp_lt hn hl hy (C.hp_side hn hl s) with q | q
  · exact ((B.later C hl o s).at_settles (marks_hp C hn hl) hy (hr.and q |>.mono fun j h => ⟨h.1.1, h.2⟩)).congr (e1.mono fun j h => exists_congr fun d => (h d).symm)
  · have q' : ∀ᶠ j in W.F, y j = len W n l s j := (hr.and q).mono fun j h => le_antisymm h.1.2 (not_lt.1 h.2)
    rcases B.active C hl o with h | ⟨s', a1, a2, a3⟩
    · refine .inr ?_
      filter_upwards [h, hv, q'] with j h1 h2 h3
      rintro ⟨d, h4⟩
      rw [h3, sub_self] at h2
      rcases h2 with ⟨-, h⟩ | ⟨h0, -⟩ | ⟨g, h0, h⟩
      · exact h1 _ d h h4
      · omega
      · have := h.len; omega
    · refine ((B.arcs s').at_settles (marks_hp C hn B.cut) a1 a2).congr ?_
      filter_upwards [a3, hv, q'] with j h1 h2 h3
      refine exists_congr fun d => ?_
      rw [← h1]
      rw [h3, sub_self] at h2
      have h5 : Dep (W.x j) (n j) (l j) s' (len W n l s' j - len W n l s' j) (v j) := by
        rcases h2 with ⟨-, h⟩ | ⟨h0, -⟩ | ⟨g, h0, h⟩
        · exact .inl ⟨by ring, h⟩
        · omega
        · have := h.len; omega
      exact ⟨fun h => ⟨_, h5, h⟩, fun ⟨w, h6, h7⟩ => h6.val h5 ▸ h7⟩

/-- **Two places**, both with the number 0. -/
theorem use_two {v v' : W.ι → ℕ} {g g' : Prop} (hS : ∀ᶠ j in W.F, ∀ v v' d d', (v, d) ∈ S j → (v', d') ∈ S j → (v = v' ↔ d = d')) (h : Settles W.F fun j => ∃ d, Nm S j (v j) d)
    (h' : Settles W.F fun j => ∃ d, Nm S j (v' j) d) (hne : ∀ᶠ j in W.F, v j ≠ v' j) (hT : ∀ᶠ j in W.F, ∀ w b, (w, b) ∈ T j ↔ b = 0 ∧ (g ∧ w = v j ∨ g' ∧ w = v' j)) :
    Fixed W.F fun j => carry2 (S j) (T j) := by
  let c : (W.ι → ℕ) → W.ι → ℤ := fun v j => if h : ∃ d, Nm S j (v j) d then h.choose else 0
  have hc : ∀ v j, (∃ d, Nm S j (v j) d) → Nm S j (v j) (c v j) := fun v j h => by simp only [c, dite_eq_left h]; exact h.choose_spec
  have uniq : ∀ᶠ j in W.F, ∀ v v' d d', Nm S j v d → Nm S j v' d' → (v = v' ↔ d = d') := hS.mono fun j h v v' d d' ⟨e, h1, h2⟩ ⟨e', h3, h4⟩ => by
    rw [h v v' e e' h2 h4, ← h1, ← h3]; exact_mod_cast Iff.rfl
  let q : Item W.ι := (fun j => g ∧ ∃ d, Nm S j (v j) d, fun j => 0 - 1 * c v j, fun _ => False)
  let q' : Item W.ι := (fun j => g' ∧ ∃ d, Nm S j (v' j) d, fun j => 0 - 1 * c v' j, fun _ => False)
  have cm : ∀ᶠ j in W.F, ∀ d b, Common (S j) (T j) d b ↔ b = 0 ∧ ((g ∧ Nm S j (v j) d) ∨ (g' ∧ Nm S j (v' j) d)) := hT.mono fun j h1 d b => by
    rw [common_iff]
    constructor
    · rintro ⟨w, h2, b', rfl, h3⟩
      obtain ⟨rfl, ⟨h4, rfl⟩ | ⟨h4, rfl⟩⟩ := (h1 w b').1 h3
      · exact ⟨rfl, .inl ⟨h4, h2⟩⟩
      · exact ⟨rfl, .inr ⟨h4, h2⟩⟩
    · rintro ⟨rfl, ⟨h4, h2⟩ | ⟨h4, h2⟩⟩
      · exact ⟨_, h2, 0, rfl, (h1 _ _).2 ⟨rfl, .inl ⟨h4, rfl⟩⟩⟩
      · exact ⟨_, h2, 0, rfl, (h1 _ _).2 ⟨rfl, .inr ⟨h4, rfl⟩⟩⟩
  refine ValsOf.fixed (σ := 1) (Q := [q, q']) (C := fun j => Common (S j) (T j)) (.inl rfl) ⟨?_, ?_⟩ ?_ (.of_forall fun _ _ _ => .rfl) (cm.mono fun j h => .inr fun d b h1 => ((h d b).1 h1).1)
  · intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨(P2115.Settles.const g).and h, .const _⟩
    · obtain rfl := List.mem_singleton.1 hr
      exact ⟨(P2115.Settles.const g').and h', .const _⟩
  · filter_upwards [cm, uniq] with j h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left, h1]
    constructor
    · intro z
      constructor
      · rintro ⟨d, b, ⟨rfl, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩, rfl⟩
        · exact .inl ⟨⟨h3, d, h4⟩, by rw [(h2 _ _ _ _ h4 (hc v j ⟨d, h4⟩)).1 rfl]⟩
        · exact .inr ⟨⟨h3, d, h4⟩, by rw [(h2 _ _ _ _ h4 (hc v' j ⟨d, h4⟩)).1 rfl]⟩
      · rintro (⟨⟨h3, h4⟩, h5⟩ | ⟨⟨h3, h4⟩, h5⟩)
        · exact ⟨_, 0, ⟨rfl, .inl ⟨h3, hc v j h4⟩⟩, h5⟩
        · exact ⟨_, 0, ⟨rfl, .inr ⟨h3, hc v' j h4⟩⟩, h5⟩
    · refine iff_of_false (fun ⟨d, b, h3, h4⟩ => h4 h3.1) (fun h => ?_)
      rcases h with h | h <;> exact h
  · have ne : (∀ᶠ j in W.F, q.1 j) → (∀ᶠ j in W.F, q'.1 j) → ∀ᶠ j in W.F, ¬ q.2.1 j = q'.2.1 j := fun a b => by
      filter_upwards [a, b, uniq, hne] with j a b h2 h3 e
      exact h3 ((h2 _ _ _ _ (hc v j a.2) (hc v' j b.2)).2 (by simp only [q, q'] at e; omega))
    intro r hr r' hr' h1 h2
    rcases List.mem_cons.1 hr with rfl | hr <;> rcases List.mem_cons.1 hr' with rfl | hr'
    · exact .inl (.of_forall fun _ => rfl)
    · obtain rfl := List.mem_singleton.1 hr'; exact .inr (ne h1 h2)
    · obtain rfl := List.mem_singleton.1 hr; exact .inr ((ne h2 h1).mono fun j h e => h e.symm)
    · obtain rfl := List.mem_singleton.1 hr; obtain rfl := List.mem_singleton.1 hr'; exact .inl (.of_forall fun _ => rfl)

/-- **Consumers which read the rim** of a disk which is kept whole: an arc of it, in the direction ε, and perhaps the first slot once more. -/
theorem use_rim (C : Ctx W) (Z : Free W) (P : Sweep W (Nm S) a t u s₀) (hn : W.Cal n) (hr : ¬ W.Rd n) {ε : ℤ} {lo hi : W.ι → ℤ} (hlo : W.RP n lo) (hhi : W.RP n hi) {g : Prop}
    (hb : ∀ᶠ j in W.F, 0 ≤ lo j ∧ hi j ≤ rimLen (W.x j) (n j) ∧ 0 < rimLen (W.x j) (n j)) {w b₀ : W.ι → ℤ} (hw : ε = 1 ∧ (∀ j, w j = 0) ∧ (∀ j, b₀ j = rimLen (W.x j) (n j)) ∨ ε = -1 ∧ (∀ j, w j = rimLen (W.x j) (n j)) ∧ ∀ j, b₀ j = 0)
    (hT : ∀ᶠ j in W.F, ∀ v (b : ℕ), (v, b) ∈ T j ↔ (∃ p : ℕ, Rim (W.x j) (n j) p v ∧ lo j ≤ p ∧ (p : ℤ) < hi j ∧ (b : ℤ) = w j + ε * p) ∨ (g ∧ Rim (W.x j) (n j) 0 v ∧ (b : ℤ) = b₀ j))
    (hD : Straight W.F (-(sg s₀ * ε)) S T) : Fixed W.F fun j => carry2 (S j) (T j) := by
  have he : ε = 1 ∨ ε = -1 := hw.imp And.left And.left
  have sq : ε * ε = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have sq' : sg s₀ * sg s₀ = 1 := by rcases sg_or s₀ with h | h <;> rw [h] <;> norm_num
  have hσ : -(sg s₀ * ε) = 1 ∨ -(sg s₀ * ε) = -1 := by rcases mul_or (sg_or s₀) he with h | h <;> rw [h] <;> simp
  refine of_vals hσ ?_ hD
  rcases P.seen_whole C Z hn hr with h | ⟨L, H⟩
  · refine ⟨∅, by simp, .none ?_⟩
    filter_upwards [h, hT] with j h1 h2 d b h3
    obtain ⟨v, h4, b', rfl, h5⟩ := common_iff.1 h3
    rcases (h2 v b').1 h5 with ⟨p, h6, -⟩ | ⟨-, h6, -⟩
    · exact (h1 v d h4).2 p h6
    · exact (h1 v d h4).2 0 h6
  obtain ⟨B, A⟩ := H.arcs
  have M := marks_rp C hn
  let σ := -(sg s₀ * ε)
  have hκ : ε = σ * -sg s₀ := by simp only [σ]; linear_combination (-ε) * sq'
  let 𝒲 : Set (W.ι → ℤ) := {z | ∃ V ∈ Off W L B, ∀ j, z j = w j - σ * V j} ∪ {z | ∃ V ∈ Off W L B, ∀ j, z j = b₀ j - σ * V j}
  have hd : ∀ j, w j - b₀ j = -ε * rimLen (W.x j) (n j) := fun j => by
    rcases hw with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> rw [h, h1, h2] <;> ring
  have far : ∀ V ∈ Off W L B, ∀ V' ∈ Off W L B, Settles W.F fun j => w j - σ * V j = b₀ j - σ * V' j := fun V hV V' hV' => by
    obtain ⟨g, h1, h2⟩ := Off.diff hV hV'
    refine (Z.line _ H.line (Function.update (fun a => (-σ) * g a + 0 * g a) n (-ε)) fun a => ?_).congr (h2.mono fun j h => ?_)
    · by_cases ha : a = n
      · subst ha; rw [Function.update_self]; rcases he with h | h <;> rw [h] <;> norm_num
      · rw [Function.update_of_ne ha, zero_mul, add_zero, abs_mul]
        have : |(-σ)| = 1 := by rcases hσ with h | h <;> simp only [σ, h] <;> norm_num
        rw [this, one_mul]; exact (h1 a).trans (by norm_num)
    · rw [rs_cons H.line.notMem, rs_comb, ← h, ← hd]
      constructor <;> intro k <;> linear_combination k
  have mul : ∀ (c : W.ι → ℤ), ∀ V ∈ Off W L B, ∀ V' ∈ Off W L B, Settles W.F fun j => c j - σ * V j = c j - σ * V' j := fun c V hV V' hV' => by
    obtain ⟨g, h1, h2⟩ := Off.diff hV hV'
    refine (Z.line _ H.line (Function.update g n 0) fun a => ?_).congr (h2.mono fun j h => ?_)
    · by_cases ha : a = n
      · subst ha; rw [Function.update_self]; norm_num
      · rw [Function.update_of_ne ha]; exact (h1 a).trans (by norm_num)
    · rw [rs_cons H.line.notMem, ← h]
      have hσ : σ = 1 ∨ σ = -1 := hσ
      rcases hσ with h | h <;> rw [h] <;> constructor <;> intro k <;> linarith
  refine ⟨𝒲, ?_, ?_⟩
  · rintro z (⟨V, hV, hz⟩ | ⟨V, hV, hz⟩) z' (⟨V', hV', hz'⟩ | ⟨V', hV', hz'⟩)
    · exact (mul w V hV V' hV').congr (.of_forall fun j => by rw [hz, hz'])
    · exact (far V hV V' hV').congr (.of_forall fun j => by rw [hz, hz'])
    · exact (far V' hV' V hV).congr (.of_forall fun j => by rw [hz, hz']; exact eq_comm)
    · exact (mul b₀ V hV V' hV').congr (.of_forall fun j => by rw [hz, hz'])
  have hR := C.rp_full hn
  have p1 : Vals W.F σ 𝒲 fun j d b => ∃ y, lo j ≤ y ∧ y < hi j ∧ Rr W (Nm S) n j y d ∧ b = w j + ε * y := by
    have h0 : ∃ y₀, W.RP n y₀ ∧ ∀ᶠ j in W.F, w j + ε * y₀ j = 0 := by
      rcases hw with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
      · exact ⟨_, C.rp_const hn 0, .of_forall fun j => by rw [h1]; ring⟩
      · exact ⟨_, hR, .of_forall fun j => by rw [h1, h]; ring⟩
    obtain ⟨y₀, h1, h2⟩ := h0
    exact (A.clamp M hlo hhi (hb.mono fun j h => ⟨h.1, h.2.1⟩)).vals M hκ he h1 h2 (fun V hV => .inl ⟨V, hV, fun j => rfl⟩) (.of_forall fun j d b => .rfl)
  have p2 : Vals W.F σ 𝒲 fun j d b => g ∧ Rr W (Nm S) n j 0 d ∧ b = b₀ j := by
    by_cases hg : g
    swap
    · exact .none (.of_forall fun j d b h => hg h.1)
    refine (A.point_vals M (y := fun _ => 0) (b₀ := b₀) (C.rp_const hn 0) (hb.mono fun j h => ⟨le_rfl, h.2.2⟩) ?_ (fun V hV => .inr ⟨V, hV, fun j => by ring⟩) (.of_forall fun j d b => .rfl)).congr (.of_forall fun j d b => by simp [hg])
    rcases hw with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
    · exact .inl (hb.mono fun j h => by rw [h2]; omega)
    · exact .inr (.of_forall fun j => by simp [h2])
  refine (p1.or p2).congr ?_
  filter_upwards [hT, hb] with j h2 h0 d b
  rw [common_iff]
  constructor
  · rintro ⟨v, h4, b', rfl, h5⟩
    rcases (h2 v b').1 h5 with ⟨p, h6, h7, h8, h9⟩ | ⟨h6, h7, h8⟩
    · exact .inl ⟨p, h7, h8, ⟨p, v, rfl, h6, h4⟩, h9⟩
    · exact .inr ⟨h6, ⟨0, v, rfl, h7, h4⟩, h8⟩
  · rintro (⟨y, h7, h8, ⟨p, v, rfl, h6, h4⟩, h9⟩ | ⟨h6, ⟨p, v, h3, h7, h4⟩, h8⟩)
    · have : 0 ≤ b := by
        rcases hw with ⟨h, h1, _⟩ | ⟨h, h1, _⟩ <;> rw [h9, h, h1] <;> omega
      obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le this
      exact ⟨v, h4, b', rfl, (h2 v b').2 (.inl ⟨p, h6, h7, h8, h9⟩)⟩
    · have : 0 ≤ b := by
        rcases hw with ⟨h, _, h1⟩ | ⟨h, _, h1⟩ <;> rw [h8, h1] <;> omega
      obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le this
      obtain rfl : p = 0 := by exact_mod_cast h3
      exact ⟨v, h4, b', rfl, (h2 v b').2 (.inr ⟨h6, h7, h8⟩)⟩

end CriticalFK.P2116
