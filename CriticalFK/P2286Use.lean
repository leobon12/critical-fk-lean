import CriticalFK.P2286Source
import CriticalFK.P2117Use

/-! P2286: the three kinds of consumers, with the whole transport as result (`use_side`, `use_two`, `use_rim`). As in `P2117Use`; the offsets of the arcs are found afterwards: the label at the begin of an arc stands at a marked place,
so its number in the source is a number of the class (`Told`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2286
open I01 P965 P1649 P2116
open P2115 (Settles World Ctx Fixed kid Cross)
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd)

section pieces
variable {ι : Type} {F : Filter ι} {K K' 𝒱 : Set (ι → ℤ)} {σ κ : ℤ} {C C' : ι → ℤ → ℤ → Prop} {R : ι → ℤ → ℤ → Prop} {α β : ι → ℤ}

/-- Finitely many arcs in the numbers of the consumer. -/
def Pcs (F : Filter ι) (K : Set (ι → ℤ)) (σ : ℤ) (C : ι → ℤ → ℤ → Prop) : Prop :=
  ∃ A : List (Arc ι), (∀ q ∈ A, q.1 ∈ K ∧ q.2.1 ∈ K ∧ q.2.2 ∈ K ∧ ∀ᶠ j in F, q.1 j < q.2.1 j) ∧ ∀ᶠ j in F, ∀ d b, C j d b ↔ OnArc σ A j b d

theorem Pcs.congr (h : Pcs F K σ C) (e : ∀ᶠ j in F, ∀ d b, C' j d b ↔ C j d b) : Pcs F K σ C' :=
  let ⟨A, h1, h2⟩ := h; ⟨A, h1, (h2.and e).mono fun _ h d b => (h.2 d b).trans (h.1 d b)⟩

theorem Pcs.none (e : ∀ᶠ j in F, ∀ d b, ¬ C j d b) : Pcs F K σ C := ⟨[], by simp, e.mono fun j h d b => iff_of_false (h d b) (by simp [OnArc])⟩

theorem Pcs.or (h : Pcs F K σ C) (h' : Pcs F K σ C') : Pcs F K σ fun j d b => C j d b ∨ C' j d b := by
  obtain ⟨A, h1, h2⟩ := h
  obtain ⟨A', h1', h2'⟩ := h'
  refine ⟨A ++ A', fun q hq => (List.mem_append.1 hq).elim (h1 q) (h1' q), ?_⟩
  filter_upwards [h2, h2'] with j a b d c
  rw [a, b]; simp [OnArc, or_and_right, exists_or]

/-- One label. -/
theorem Pcs.point (L : Cl F K) (hσ : σ = 1 ∨ σ = -1) {d₀ b₀ : ι → ℤ} (hd : d₀ ∈ K) (hb : b₀ ∈ K) (h : ∀ᶠ j in F, ∀ d b, C j d b ↔ d = d₀ j ∧ b = b₀ j) : Pcs F K σ C := by
  refine ⟨[(b₀, fun j => b₀ j + 1, fun j => d₀ j - σ * b₀ j)], fun q hq => ?_, h.mono fun j h d b => ?_⟩
  · obtain rfl := List.mem_singleton.1 hq
    exact ⟨hb, L.add hb (L.const 1), L.sub hd (L.unit hσ hb), .of_forall fun j => lt_add_one _⟩
  · rw [h]; simp only [OnArc, List.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨le_rfl, lt_add_one _, by ring⟩
    · rintro ⟨h1, h2, rfl⟩
      obtain rfl : b = b₀ j := by omega
      exact ⟨by ring, rfl⟩

/-- **Arcs in the numbers of the consumer.** The place y has the number w + ε y there. -/
theorem Pcs.of_arcs (L : Cl F K) (hκ : κ = 1 ∨ κ = -1) (H : Arcs F K' K κ α β R) (hK : K' ⊆ K)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {w : ι → ℤ} (hw : w ∈ K) (hσ : σ = κ * ε) (hC : ∀ᶠ j in F, ∀ d b, C j d b ↔ ∃ y, α j ≤ y ∧ y < β j ∧ R j y d ∧ b = w j + ε * y) : Pcs F K σ C := by
  obtain ⟨A, a1, a2⟩ := H
  let f : Arc ι → Arc ι := fun q => if ε = 1 then (fun j => q.1 j + w j, fun j => q.2.1 j + w j, fun j => q.2.2 j - κ * w j)
    else (fun j => w j - q.2.1 j + 1, fun j => w j - q.1 j + 1, fun j => q.2.2 j + κ * w j)
  refine ⟨A.map f, fun q' hq' => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
    obtain ⟨k1, k2, k3, k4⟩ := a1 q hq
    have V : q.2.2 ∈ K := k3
    simp only [f]
    split_ifs with h
    · exact ⟨L.add (hK k1) hw, L.add (hK k2) hw, L.sub V (L.unit hκ hw), k4.mono fun j h => by dsimp only; omega⟩
    · exact ⟨L.add (L.sub hw (hK k2)) (L.const 1), L.add (L.sub hw (hK k1)) (L.const 1), L.add V (L.unit hκ hw), k4.mono fun j h => by dsimp only; omega⟩
  · filter_upwards [hC, a2, all_list fun q hq => (a1 q hq).2.2.2] with j h h2 h3 d b
    rw [h]
    have key : ∀ (q : Arc ι) y, b = w j + ε * y → ((f q).1 j ≤ b ∧ b < (f q).2.1 j ∧ d = (f q).2.2 j + σ * b ↔ q.1 j ≤ y ∧ y < q.2.1 j ∧ d = q.2.2 j + κ * y) := fun q y hb => by
      subst hb hσ
      rcases hε with rfl | rfl
      · simp only [f, ite_true]
        have e : q.2.2 j - κ * w j + κ * 1 * (w j + 1 * y) = q.2.2 j + κ * y := by ring
        rw [e]; omega
      · simp only [f, show ¬ ((-1 : ℤ) = 1) by norm_num, ite_false]
        have e : q.2.2 j + κ * w j + κ * -1 * (w j + -1 * y) = q.2.2 j + κ * y := by ring
        rw [e]; omega
    constructor
    · rintro ⟨y, k1, k2, k3, k4⟩
      obtain ⟨q, hq, k5⟩ := (h2 y d k1 k2).1 k3
      exact ⟨f q, List.mem_map_of_mem hq, (key q y k4).2 k5⟩
    · rintro ⟨q', hq', k5⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
      have hb : b = w j + ε * (ε * (b - w j)) := by rcases hε with rfl | rfl <;> ring
      have k6 := (key q _ hb).1 k5
      have k7 := h3 q hq
      exact ⟨_, by omega, by omega, (h2 _ d (by omega) (by omega)).2 ⟨q, hq, k6⟩, hb⟩
/-- **One place**, with the number b₀. -/
theorem Pcs.at (L : Cl F K) (hκ : κ = 1 ∨ κ = -1) (M : Marks F K') (H : Arcs F K' K κ α β R) (hK : K' ⊆ K) {y b₀ : ι → ℤ} (hy : y ∈ K') (hr : ∀ᶠ j in F, α j ≤ y j ∧ y j < β j) (hσ : σ = 1 ∨ σ = -1) (hb : b₀ ∈ K) :
    Pcs F K σ fun j d b => R j (y j) d ∧ b = b₀ j := by
  have hε := mul_or hκ hσ
  refine .of_arcs (ε := κ * σ) (w := fun j => b₀ j - κ * σ * y j) L hκ (H.clamp M hy (M.add hy 1) (hr.mono fun j h => ⟨h.1, h.2⟩)) hK hε (L.sub hb (L.unit hε (hK hy))) ?_ (.of_forall fun j d b => ?_)
  · rcases hκ with h | h <;> rw [h] <;> ring
  · constructor
    · rintro ⟨h, rfl⟩; exact ⟨y j, le_rfl, lt_add_one _, h, by ring⟩
    · rintro ⟨y', h1, h2, h3, rfl⟩
      obtain rfl : y' = y j := by omega
      exact ⟨h3, by ring⟩
end pieces

variable {W : World} {K : (W.ι → S12.Address) → Set (W.ι → ℤ)} {n : W.ι → S12.Address} {l : W.ι → ℕ} {s : F14.Side} {S T : W.ι → List (ℕ × ℕ)} {ρ : ℤ}

/-- **One place of a side**, the active slot among them. -/
theorem side_at (C : Ctx W) (M : Nums W K) {N : W.ι → ℕ → ℤ → Prop} (P : SeenK W K N ρ) (hρ : ρ = 1 ∨ ρ = -1) (hn : W.Rd n) (hl : W.Cut n l) (s : F14.Side) {y b₀ : W.ι → ℤ} (hy : W.HP n s l y)
    (hr : ∀ᶠ j in W.F, -1 ≤ y j ∧ y j ≤ len W n l s j) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hb : b₀ ∈ K n) : Pcs W.F (K n) σ fun j d b => Rs W N n l s j (y j) d ∧ b = b₀ j := by
  have L := M.cl n (C.caller n hn)
  have bd : ∀ᶠ j in W.F, ∀ y d, Rs W N n l s j y d → ∃ v, Bd (W.x j) (n j) (l j) v ∧ N j v d := (C.alive n hn).mono fun j H y d ⟨v, h1, h2⟩ => ⟨v, by
    rcases h1 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨g, -, h⟩
    · exact h.bd H
    · exact h.bd H
    · exact h.bd H, h2⟩
  rcases P.rd n hn with h | ⟨tb, e, B⟩
  · refine .none ?_
    filter_upwards [h, bd] with j h2 h3 d b h4
    obtain ⟨v, h6, h7⟩ := h3 _ d h4.1
    exact (h2 v d h7).1 _ h6
  rcases B.early l hl with o | o
  swap
  · refine .none ?_
    filter_upwards [o, bd] with j h2 h3 d b h4
    obtain ⟨v, h6, h7⟩ := h3 _ d h4.1
    exact h2 v d h7 h6
  have M' := marks_hp (s := s) C hn hl
  rcases M'.lt hy (C.hp_side hn hl s) with q | q
  · exact .at L (mul_or hρ (sg_or s)) M' (B.later C hl o s) (fun y hy => M.hp n s l y hn hl hy) hy ((hr.and q).mono fun j h => ⟨h.1.1, h.2⟩) hσ hb
  have q : ∀ᶠ j in W.F, y j = len W n l s j := (hr.and q).mono fun j h => le_antisymm h.1.2 (not_lt.1 h.2)
  have act : ∀ s', ∀ᶠ j in W.F, ∀ d, Rs W N n l s j (len W n l s j) d ↔ Rs W N n l s' j (len W n l s' j) d := fun s' => (C.state hn hl).mono fun j ⟨H, z, hz⟩ d => by
    have k : ∀ s, Dep (W.x j) (n j) (l j) s (len W n l s j - len W n l s j) z.frame.active := fun s => .inl ⟨by ring, z, hz, rfl⟩
    exact ⟨fun ⟨w, k1, k2⟩ => ⟨_, k s', k1.val (k s) ▸ k2⟩, fun ⟨w, k1, k2⟩ => ⟨_, k s, k1.val (k s') ▸ k2⟩⟩
  rcases B.active C hl o with a | ⟨s', a1, a2, a3⟩
  · refine .none ?_
    filter_upwards [a, q] with j a q d b
    rw [q]
    rintro ⟨⟨v, ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, h0, h⟩, hN⟩, -⟩
    · exact a v d h hN
    · omega
    · have := h.len; simp only [len] at h0; omega
  · refine (Pcs.at (σ := σ) L (mul_or hρ (sg_or s')) (marks_hp C B.rd B.cut) (B.arcs s') (fun y hy => M.hp n s' tb y B.rd B.cut hy) a1 a2 hσ hb).congr ?_
    filter_upwards [a3, act s', q] with j a b q d c
    rw [q, b, a]

/-- **Consumers which read a side** from the active slot down to the height lo. -/
theorem use_side (C : Ctx W) (M : Nums W K) (hR : ∀ᶠ j in W.F, Rising (S j) (T j)) (P : SeenK W K (Nm S) ρ) (hρ : ρ = 1 ∨ ρ = -1) (hn : W.Rd n) (hl : W.Cut n l) (s : F14.Side) {lo : W.ι → ℤ}
    (hlo : W.HP n s l lo) (hr : ∀ᶠ j in W.F, -1 ≤ lo j ∧ lo j ≤ len W n l s j) (hT : ∀ᶠ j in W.F, ∀ v (b : ℕ), (v, b) ∈ T j ↔ Dep (W.x j) (n j) (l j) s b v ∧ (b : ℤ) ≤ len W n l s j - lo j)
    (hD : Straight W.F (-(ρ * sg s)) S T) : Fixed W.F fun j => carry3 (S j) (T j) := by
  have L := M.cl n (C.caller n hn)
  have hκ : ρ * sg s = 1 ∨ ρ * sg s = -1 := mul_or hρ (sg_or s)
  have hσ : -(ρ * sg s) = 1 ∨ -(ρ * sg s) = -1 := by rcases hκ with h | h <;> rw [h] <;> simp
  refine pieces_fixed L hσ ?_ hR hD
  change Pcs W.F (K n) _ fun j => Common (S j) (T j)
  have cm : ∀ᶠ j in W.F, ∀ d b, Common (S j) (T j) d b ↔ ∃ y, lo j ≤ y ∧ y < len W n l s j + 1 ∧ Rs W (Nm S) n l s j y d ∧ b = len W n l s j + -1 * y := by
    filter_upwards [hT, hr] with j h2 h3 d b
    rw [common_iff]
    constructor
    · rintro ⟨v, h4, b', rfl, h5⟩
      obtain ⟨h6, h7⟩ := (h2 v b').1 h5
      exact ⟨len W n l s j - b', by omega, by omega, ⟨v, by rwa [sub_sub_cancel], h4⟩, by ring⟩
    · rintro ⟨y, h4, h5, ⟨v, h6, h7⟩, rfl⟩
      obtain ⟨b', hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ len W n l s j - y by omega)
      exact ⟨v, h7, b', by rw [← hb]; ring, (h2 v b').2 ⟨by rw [← hb]; exact h6, by omega⟩⟩
  have hs := C.hp_side hn hl s
  have hsK : (fun j => len W n l s j) ∈ K n := M.hp n s l _ hn hl hs
  have p2 : Pcs W.F (K n) (-(ρ * sg s)) fun j d b => Rs W (Nm S) n l s j (len W n l s j) d ∧ b = 0 :=
    side_at (b₀ := fun _ => 0) C M P hρ hn hl s hs (.of_forall fun j => ⟨by have := Int.natCast_nonneg (sideLen (W.x j) (n j) (l j) s); change (-1:ℤ) ≤ (sideLen (W.x j) (n j) (l j) s : ℤ); omega, le_rfl⟩) hσ (L.const 0)
  have bd : ∀ᶠ j in W.F, ∀ y d, Rs W (Nm S) n l s j y d → ∃ v, Bd (W.x j) (n j) (l j) v ∧ Nm S j v d := (C.alive n hn).mono fun j H y d ⟨v, h1, h2⟩ => ⟨v, by
    rcases h1 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨g, -, h⟩
    · exact h.bd H
    · exact h.bd H
    · exact h.bd H, h2⟩
  have p1 : Pcs W.F (K n) (-(ρ * sg s)) fun j d b => ∃ y, lo j ≤ y ∧ y < len W n l s j ∧ Rs W (Nm S) n l s j y d ∧ b = len W n l s j + -1 * y := by
    rcases P.rd n hn with h | ⟨tb, e, B⟩
    · refine .none ?_
      filter_upwards [h, bd] with j h2 h3 d b h4
      obtain ⟨y, -, -, h5, -⟩ := h4
      obtain ⟨v, h6, h7⟩ := h3 y d h5
      exact (h2 v d h7).1 _ h6
    rcases B.early l hl with o | o
    swap
    · refine .none ?_
      filter_upwards [o, bd] with j h2 h3 d b h4
      obtain ⟨y, -, -, h5, -⟩ := h4
      obtain ⟨v, h6, h7⟩ := h3 y d h5
      exact h2 v d h7 h6
    exact .of_arcs L hκ ((B.later C hl o s).clamp (marks_hp C hn hl) hlo hs (hr.mono fun j h => ⟨h.1, le_rfl⟩)) (fun y hy => M.hp n s l y hn hl hy) (.inr rfl) hsK (by ring) (.of_forall fun j d b => .rfl)
  refine (p1.or p2).congr ?_
  filter_upwards [cm, hr] with j a r d b
  rw [a]
  constructor
  · rintro ⟨y, h1, h2, h3, h4⟩
    rcases (Int.lt_add_one_iff.1 h2).lt_or_eq with h5 | h5
    · exact .inl ⟨y, h1, h5, h3, h4⟩
    · subst h5; exact .inr ⟨h3, by rw [h4]; ring⟩
  · rintro (⟨y, h1, h2, h3, h4⟩ | ⟨h3, h4⟩)
    · exact ⟨y, h1, by omega, h3, h4⟩
    · exact ⟨_, r.2, by omega, h3, by rw [h4]; ring⟩

/-- The number of a label on a side. -/
theorem place_num (C : Ctx W) (M : Nums W K) (P : SeenK W K (Nm S) ρ) (hρ : ρ = 1 ∨ ρ = -1) (hn : W.Rd n) (hl : W.Cut n l) (s : F14.Side) {y : W.ι → ℤ} (hy : W.HP n s l y)
    (hr : ∀ᶠ j in W.F, -1 ≤ y j ∧ y j ≤ len W n l s j) {v : W.ι → ℕ} (hv : ∀ᶠ j in W.F, Dep (W.x j) (n j) (l j) s (len W n l s j - y j) (v j)) : Pcs W.F (K n) 1 fun j d b => Nm S j (v j) d ∧ b = 0 :=
  (side_at (b₀ := fun _ => 0) C M P hρ hn hl s hy hr (.inl rfl) ((M.cl n (C.caller n hn)).const 0)).congr (hv.mono fun j h d b => and_congr_left fun _ => ⟨fun h1 => ⟨_, h, h1⟩, fun ⟨w, h1, h2⟩ => h1.val h ▸ h2⟩)

/-- **Two places**, both with the number 0. -/
theorem use_two (L : Cl W.F (K n)) (hR : ∀ᶠ j in W.F, Rising (S j) (T j)) {v v' : W.ι → ℕ} (h : Pcs W.F (K n) 1 fun j d b => Nm S j (v j) d ∧ b = 0) (h' : Pcs W.F (K n) 1 fun j d b => Nm S j (v' j) d ∧ b = 0)
    (hT : ∀ᶠ j in W.F, ∀ w b, (w, b) ∈ T j ↔ b = 0 ∧ (w = v j ∨ w = v' j)) : Fixed W.F fun j => carry3 (S j) (T j) := by
  have cm : ∀ᶠ j in W.F, ∀ d b, Common (S j) (T j) d b ↔ (Nm S j (v j) d ∧ b = 0) ∨ (Nm S j (v' j) d ∧ b = 0) := hT.mono fun j h1 d b => by
    rw [common_iff]
    constructor
    · rintro ⟨w, h2, b', rfl, h3⟩
      obtain ⟨rfl, rfl | rfl⟩ := (h1 w b').1 h3
      · exact .inl ⟨h2, rfl⟩
      · exact .inr ⟨h2, rfl⟩
    · rintro (⟨h2, rfl⟩ | ⟨h2, rfl⟩)
      · exact ⟨_, h2, 0, rfl, (h1 _ _).2 ⟨rfl, .inl rfl⟩⟩
      · exact ⟨_, h2, 0, rfl, (h1 _ _).2 ⟨rfl, .inr rfl⟩⟩
  exact pieces_fixed L (.inl rfl) ((h.or h').congr cm) hR (cm.mono fun j h => .inr fun d b h1 => by rcases (h d b).1 h1 with h | h <;> exact h.2)

/-- **Consumers which read the rim** of a disk which is kept whole: an arc of it, in the direction ε, and perhaps the first slot once more. -/
theorem use_rim (C : Ctx W) (M : Nums W K) (hR : ∀ᶠ j in W.F, Rising (S j) (T j)) (P : SeenK W K (Nm S) ρ) (hρ : ρ = 1 ∨ ρ = -1) (hn : W.Cal n) (hr : ¬ W.Rd n) {ε : ℤ} {lo hi : W.ι → ℤ}
    (hlo : W.RP n lo) (hhi : W.RP n hi) {g : Prop} (hb : ∀ᶠ j in W.F, 0 ≤ lo j ∧ hi j ≤ rimLen (W.x j) (n j) ∧ 0 < rimLen (W.x j) (n j)) {w b₀ : W.ι → ℤ}
    (hw : ε = 1 ∧ (∀ j, w j = 0) ∧ (∀ j, b₀ j = rimLen (W.x j) (n j)) ∨ ε = -1 ∧ (∀ j, w j = rimLen (W.x j) (n j)) ∧ ∀ j, b₀ j = 0)
    (hT : ∀ᶠ j in W.F, ∀ v (b : ℕ), (v, b) ∈ T j ↔ (∃ p : ℕ, Rim (W.x j) (n j) p v ∧ lo j ≤ p ∧ (p : ℤ) < hi j ∧ (b : ℤ) = w j + ε * p) ∨ (g ∧ Rim (W.x j) (n j) 0 v ∧ (b : ℤ) = b₀ j))
    (hD : Straight W.F (ρ * ε) S T) : Fixed W.F fun j => carry3 (S j) (T j) := by
  have L := M.cl n hn
  have he : ε = 1 ∨ ε = -1 := hw.imp And.left And.left
  have hσ : ρ * ε = 1 ∨ ρ * ε = -1 := mul_or hρ he
  refine pieces_fixed L hσ ?_ hR hD
  change Pcs W.F (K n) _ fun j => Common (S j) (T j)
  rcases P.whole n hn hr with h | H
  · refine .none ?_
    filter_upwards [h, hT] with j h1 h2 d b h3
    obtain ⟨v, h4, b', rfl, h5⟩ := common_iff.1 h3
    rcases (h2 v b').1 h5 with ⟨p, h6, -⟩ | ⟨-, h6, -⟩
    · exact (h1 v d h4).2 p h6
    · exact (h1 v d h4).2 0 h6
  have A := H.arcs
  have M' := marks_rp C hn
  have hRl := C.rp_full hn
  have hRK := M.rp n _ hn hRl
  have h0K : ∀ y, W.RP n y → y ∈ K n := fun y => M.rp n y hn
  have kw : w ∈ K n ∧ b₀ ∈ K n := by
    rcases hw with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact ⟨L.congr (L.const 0) (.of_forall h1), L.congr hRK (.of_forall h2)⟩
    · exact ⟨L.congr hRK (.of_forall h1), L.congr (L.const 0) (.of_forall h2)⟩
  have p1 : Pcs W.F (K n) (ρ * ε) fun j d b => ∃ y, lo j ≤ y ∧ y < hi j ∧ Rr W (Nm S) n j y d ∧ b = w j + ε * y :=
    .of_arcs L hρ (A.clamp M' hlo hhi (hb.mono fun j h => ⟨h.1, h.2.1⟩)) h0K he kw.1 rfl (.of_forall fun j d b => .rfl)
  have p2 : Pcs W.F (K n) (ρ * ε) fun j d b => g ∧ Rr W (Nm S) n j 0 d ∧ b = b₀ j := by
    by_cases hg : g
    swap
    · exact .none (.of_forall fun j d b h => hg h.1)
    exact (Pcs.at (σ := ρ * ε) (b₀ := b₀) L hρ M' A h0K (y := fun _ => 0) (C.rp_const hn 0) (hb.mono fun j h => ⟨le_rfl, h.2.2⟩) hσ kw.2).congr (.of_forall fun j d b => by simp [hg])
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

/-- Without labels nothing is transported. -/
theorem use_none (h : ∀ᶠ j in W.F, S j = [] ∨ T j = []) : Fixed W.F fun j => carry3 (S j) (T j) := by
  refine ⟨carry3 [] [], h.mono fun j h => ?_⟩
  have : ∀ S T : List (ℕ × ℕ), S = [] ∨ T = [] → ∀ rev, transportValues S T rev = [] := fun S T h rev => by
    refine List.eq_nil_iff_forall_not_mem.2 fun z hz => ?_
    obtain ⟨v, d, b, h1, h2, -⟩ := mem_values.1 hz
    rcases h with rfl | rfl
    · exact List.not_mem_nil h1
    · exact List.not_mem_nil h2
  have e := this _ _ h; have e' := this [] [] (.inl rfl)
  simp [carry3, transportReversed, transportSignature, e, e']

end CriticalFK.P2286
#print axioms CriticalFK.P2286.use_rim
