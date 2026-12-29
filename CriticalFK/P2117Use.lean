import CriticalFK.P2117Rims
import CriticalFK.P2116Use

/-! P2117: orientation and number of branches settle for consumers of labels which every caller sees as arcs (`Seen`): the lemmas of `P2116Use` with `Seen` in place of a sweep, and with rims `RimT`. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2117
open I01 P965 P1649 P2116
open P2115 (Settles World Ctx Fixed)
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd)
open P2116 (Common common_iff)

variable {W : World} {n : W.ι → S12.Address} {l : W.ι → ℕ} {s : F14.Side} {S T : W.ι → List (ℕ × ℕ)} {ρ : ℤ}

/-- **Consumers which read a side** from the active slot down to the height lo. -/
theorem use_side (C : Ctx W) (Z : Free W) (P : Seen W (Nm S) ρ) (hρ : ρ = 1 ∨ ρ = -1) (hn : W.Rd n) (hl : W.Cut n l) (s : F14.Side) {lo : W.ι → ℤ} (hlo : W.HP n s l lo)
    (hr : ∀ᶠ j in W.F, -1 ≤ lo j ∧ lo j ≤ len W n l s j) (hT : ∀ᶠ j in W.F, ∀ v (b : ℕ), (v, b) ∈ T j ↔ Dep (W.x j) (n j) (l j) s b v ∧ (b : ℤ) ≤ len W n l s j - lo j)
    (hD : Straight W.F (-(ρ * sg s)) S T) : Fixed W.F fun j => carry2 (S j) (T j) := by
  refine of_vals (by rcases mul_or hρ (sg_or s) with h | h <;> rw [h] <;> simp) ?_ hD
  rcases P.rd n hn with h | ⟨tb, 𝒱, e, B⟩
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
    exact this

/-- Whether a place of a side has a number settles. -/
theorem place_num (C : Ctx W) (Z : Free W) (P : Seen W (Nm S) ρ) (hρ : ρ = 1 ∨ ρ = -1) (hn : W.Rd n) (hl : W.Cut n l) (s : F14.Side) {y : W.ι → ℤ} (hy : W.HP n s l y)
    (hr : ∀ᶠ j in W.F, -1 ≤ y j ∧ y j ≤ len W n l s j) {v : W.ι → ℕ} (hv : ∀ᶠ j in W.F, Dep (W.x j) (n j) (l j) s (len W n l s j - y j) (v j)) :
    Settles W.F fun j => ∃ d, Nm S j (v j) d := by
  have bd : ∀ᶠ j in W.F, Bd (W.x j) (n j) (l j) (v j) := by
    filter_upwards [hv, C.alive n hn] with j h H
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨g, -, h⟩
    · exact h.bd H
    · exact h.bd H
    · exact h.bd H
  rcases P.rd n hn with h | ⟨tb, 𝒱, e, B⟩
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

/-- **Consumers which read the rim** of a disk which is kept whole: an arc of it, in the direction ε, and perhaps the first slot once more. -/
theorem use_rim (C : Ctx W) (Z : Free W) (P : Seen W (Nm S) ρ) (hρ : ρ = 1 ∨ ρ = -1) (hn : W.Cal n) (hr : ¬ W.Rd n) {ε : ℤ} {lo hi : W.ι → ℤ} (hlo : W.RP n lo) (hhi : W.RP n hi) {g : Prop}
    (hb : ∀ᶠ j in W.F, 0 ≤ lo j ∧ hi j ≤ rimLen (W.x j) (n j) ∧ 0 < rimLen (W.x j) (n j)) {w b₀ : W.ι → ℤ} (hw : ε = 1 ∧ (∀ j, w j = 0) ∧ (∀ j, b₀ j = rimLen (W.x j) (n j)) ∨ ε = -1 ∧ (∀ j, w j = rimLen (W.x j) (n j)) ∧ ∀ j, b₀ j = 0)
    (hT : ∀ᶠ j in W.F, ∀ v (b : ℕ), (v, b) ∈ T j ↔ (∃ p : ℕ, Rim (W.x j) (n j) p v ∧ lo j ≤ p ∧ (p : ℤ) < hi j ∧ (b : ℤ) = w j + ε * p) ∨ (g ∧ Rim (W.x j) (n j) 0 v ∧ (b : ℤ) = b₀ j))
    (hD : Straight W.F (ρ * ε) S T) : Fixed W.F fun j => carry2 (S j) (T j) := by
  have he : ε = 1 ∨ ε = -1 := hw.imp And.left And.left
  have sq' : ρ * ρ = 1 := by rcases hρ with h | h <;> rw [h] <;> norm_num
  have hσ : ρ * ε = 1 ∨ ρ * ε = -1 := mul_or hρ he
  refine of_vals hσ ?_ hD
  rcases P.whole n hn hr with h | ⟨L, H⟩
  · refine ⟨∅, by simp, .none ?_⟩
    filter_upwards [h, hT] with j h1 h2 d b h3
    obtain ⟨v, h4, b', rfl, h5⟩ := common_iff.1 h3
    rcases (h2 v b').1 h5 with ⟨p, h6, -⟩ | ⟨-, h6, -⟩
    · exact (h1 v d h4).2 p h6
    · exact (h1 v d h4).2 0 h6
  have hl : BLine W (n :: L) := H.elim (fun h => h.line) fun h => h.line
  obtain ⟨B, A⟩ : ∃ B, Arcs W.F {y | W.RP n y} (Off W (n :: L) B) ρ (fun _ => 0) (fun j => rimLen (W.x j) (n j)) (Rr W (Nm S) n) := by
    rcases H with H | H
    · obtain ⟨B, A⟩ := H.arcs
      exact ⟨B, A.mono fun V hV => Off.cons hl.notMem hV (c := 0) (by norm_num) (.of_forall fun j => by ring)⟩
    · obtain ⟨B, A, -⟩ := H.three C; exact ⟨B, A⟩
  have M := marks_rp C hn
  let σ := ρ * ε
  have hκ : ε = σ * ρ := by simp only [σ]; linear_combination (-ε) * sq'
  let 𝒲 : Set (W.ι → ℤ) := {z | ∃ V ∈ Off W (n :: L) B, ∀ j, z j = w j - σ * V j} ∪ {z | ∃ V ∈ Off W (n :: L) B, ∀ j, z j = b₀ j - σ * V j}
  have hd : ∀ j, w j - b₀ j = -ε * rimLen (W.x j) (n j) := fun j => by
    rcases hw with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> rw [h, h1, h2] <;> ring
  have one : ∀ j, rs W (n :: L) (Function.update (fun _ => (0 : ℤ)) n (1 : ℤ)) j = rimLen (W.x j) (n j) := fun j => by rw [rs_cons hl.notMem]; simp [rs]
  have aσ : |(-σ)| = 1 := by rcases hσ with h | h <;> simp only [σ, h] <;> norm_num
  have aε : |(-ε)| = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have far : ∀ V ∈ Off W (n :: L) B, ∀ V' ∈ Off W (n :: L) B, Settles W.F fun j => w j - σ * V j = b₀ j - σ * V' j := fun V hV V' hV' => by
    obtain ⟨g, h1, h2⟩ := Off.diff hV hV'
    refine (Z.line _ hl (fun a => (-σ) * g a + (-ε) * Function.update (fun _ => (0 : ℤ)) n (1 : ℤ) a) fun a => ?_).congr (h2.mono fun j h => ?_)
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, aσ, aε, one_mul, one_mul]
      have : |Function.update (fun _ => (0 : ℤ)) n (1 : ℤ) a| ≤ 1 := by
        by_cases ha : a = n
        · subst ha; rw [Function.update_self]; norm_num
        · rw [Function.update_of_ne ha]; norm_num
      exact (add_le_add (h1 a) this).trans (by norm_num)
    · rw [rs_comb, one, ← h, ← hd]
      constructor <;> intro k <;> linear_combination k
  have mul : ∀ (c : W.ι → ℤ), ∀ V ∈ Off W (n :: L) B, ∀ V' ∈ Off W (n :: L) B, Settles W.F fun j => c j - σ * V j = c j - σ * V' j := fun c V hV V' hV' => by
    refine (Off.same Z hl hV hV').congr (.of_forall fun j => ?_)
    rcases hσ with h | h <;> simp only [σ, h] <;> constructor <;> intro k <;> linarith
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


end CriticalFK.P2117
#print axioms CriticalFK.P2117.use_rim
#print axioms CriticalFK.P2117.use_side
#print axioms CriticalFK.P2117.place_num
