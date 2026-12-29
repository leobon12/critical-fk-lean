import CriticalFK.P2067Names

/-! P2067, selectors: new addresses for the partners of the named callers (`codes`), and new cutoffs and ranks for the partners of the designated jumps (`jump_code`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2067
open I01 P701 P1621 P1622 P598 P1998 P1995 P1996

variable {v v' : SurfaceInput}

/-- The letter j is a new letter for i: same sign, with the cutoff κ. -/
def Code (κ : ℚ) (i j : ℕ) : Prop := ∃ (face : Bool) (rank : ℕ), (Encodable.decode (α := Bool × ℚ × ℕ) i).map Prod.fst = some face ∧ j = P865.kid face κ rank

theorem Code.blue {κ : ℚ} {i j : ℕ} (h : Code κ i j) (u : Bool) : descendBlue u [j] = descendBlue u [i] := by
  obtain ⟨f,r,h1,rfl⟩ := h
  obtain ⟨⟨f',κ,s⟩,h2,h3⟩ := Option.map_eq_some_iff.1 h1
  obtain rfl : f' = f := h3
  simp only [descendBlue, P865.kid, Encodable.encodek, h2]

theorem descend_snoc : ∀ (l : S12.Address) (u : Bool) (i : ℕ), descendBlue u (l ++ [i]) = descendBlue (descendBlue u l) [i]
  | [], u, i => rfl
  | j :: l, u, i => by
    simp only [List.cons_append, descendBlue]
    cases h : Encodable.decode (α := Bool × ℚ × ℕ) j with
    | none => exact descend_snoc l u i
    | some r => obtain ⟨f,κ,s⟩ := r; exact descend_snoc l _ i

theorem blue_snoc {A : S12.Address} (hA : A ≠ []) (i : ℕ) : addressBlue (A ++ [i]) = descendBlue (addressBlue A) [i] := by
  cases A with
  | nil => exact absurd rfl hA
  | cons j A =>
    cases j with
    | zero => exact descend_snoc A _ i
    | succ j => exact descend_snoc (j :: A) _ i

/-- The new letter after the address A. -/
def NewLetter (κ : ℚ) (A : S12.Address) (i j : ℕ) : Prop :=
  if A = [] then match i with | 0 => j = 0 | i + 1 => ∃ j', j = j' + 1 ∧ Code κ i j' else Code κ i j

/-- The letter i after the address A has the cutoff κ (or names the red root). -/
def OldLetter (κ : ℚ) (A : S12.Address) (i : ℕ) : Prop :=
  if A = [] then match i with | 0 => True | i + 1 => ∃ f ρ, i = P865.kid f κ ρ else ∃ f ρ, i = P865.kid f κ ρ

theorem NewLetter.blue {A B : S12.Address} (hB : B = [] ↔ A = []) {κ : ℚ} {i j : ℕ} (h : NewLetter κ A i j) (e : addressBlue B = addressBlue A) : addressBlue (B ++ [j]) = addressBlue (A ++ [i]) := by
  unfold NewLetter at h
  split_ifs at h with hA
  · subst hA
    rw [hB.2 rfl]
    cases i with
    | zero => rw [show j = 0 from h]
    | succ i =>
      obtain ⟨j',rfl,c⟩ := h
      exact c.blue true
  · rw [blue_snoc hA, blue_snoc (fun h => hA (hB.1 h)), e, h.blue]

/-! Partners. -/

/-- What the names need of `P1622.Skeleton`. -/
structure Partners (m : ℕ) (v v' : SurfaceInput) (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) : Prop where
  blue : φ [] = []
  red : φ [0] = [0]
  route : ∀ a, Encodable.encode a < m → SameRoute m v a v' (φ a) (θ a)
  kids : ∀ a i, Encodable.encode a < m → Encodable.encode (kid a i) < m → ∃ i', φ (kid a i) = kid (φ a) i' ∧ ∀ k τ, BornAt v a i k τ → BornAt v' (φ a) i' k (θ a τ)

variable {m : ℕ} {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0}

/-- **The partner of a picked child is picked** by every small cutoff, with the same sign. -/
theorem Partners.pick (P : Partners m v v' φ θ) (F' : TreeFine v') {b : S12.Address} {n : ℕ} (hb : Encodable.encode b < m) (hn : Encodable.encode (kid b n) < m)
    {face : Bool} {cut : ℝ} {rank : ℕ} (h : Picks v b face cut rank n) : ∃ n', φ (kid b n) = kid (φ b) n' ∧ (∀ k τ, BornAt v b n k τ → BornAt v' (φ b) n' k (θ b τ)) ∧
      ∃ c > 0, ∀ cut', 0 < cut' → cut' < c → ∃ rank', Picks v' (φ b) face cut' rank' n' := by
  obtain ⟨τ,⟨k,c,b1,b2,b3,b4⟩,-⟩ := h
  obtain ⟨n',e,hk⟩ := P.kids b n hb hn
  obtain ⟨p,p',g1,g2,g3,-⟩ := (P.route _ hn).nodes
  cases Option.some.inj (b2.symm.trans g1)
  rw [e] at g2
  have hf : p'.2.1 = face := (congrArg Prod.fst g3).trans b3
  have hpos : 0 < perimOf p' := by
    obtain ⟨-,c',-,h2,h3,-⟩ := hk k τ b1
    cases Option.some.inj (g2.symm.trans h2)
    exact h3
  refine ⟨n',e,hk,_,hpos,fun cut' h1 h2 => ?_⟩
  obtain ⟨rank',h⟩ := pick_exists F' h1 (hk k τ b1) g2 h2
  exact ⟨rank',hf ▸ h⟩

theorem kid_inj {a : S12.Address} {i j : ℕ} (h : kid a i = kid a j) : i = j := by
  cases a with
  | nil => simpa [kid, below'] using h
  | cons k a => simpa [kid, below'] using h

/-- **One cutoff serves all named children of a caller.** -/
theorem Partners.small (P : Partners m v v' φ θ) (F' : TreeFine v') {b : S12.Address} (hb : Encodable.encode b < m) : ∃ c > 0, ∀ cut', 0 < cut' → cut' < c → ∀ n face cut rank,
    Encodable.encode (kid b n) < m → Picks v b face cut rank n → ∃ n' rank', φ (kid b n) = kid (φ b) n' ∧ (∀ k τ, BornAt v b n k τ → BornAt v' (φ b) n' k (θ b τ)) ∧ Picks v' (φ b) face cut' rank' n' := by
  have fin : {n | Encodable.encode (kid b n) < m}.Finite :=
    Set.Finite.of_finite_image ((Set.finite_Iio m).subset (by rintro _ ⟨n,hn,rfl⟩; exact hn)) (f := fun n => Encodable.encode (kid b n)) fun _ _ _ _ h => kid_inj (Encodable.encode_injective h)
  have one : ∀ n, ∃ c > 0, ∀ cut', 0 < cut' → cut' < c → ∀ face cut rank, Encodable.encode (kid b n) < m → Picks v b face cut rank n →
      ∃ n' rank', φ (kid b n) = kid (φ b) n' ∧ (∀ k τ, BornAt v b n k τ → BornAt v' (φ b) n' k (θ b τ)) ∧ Picks v' (φ b) face cut' rank' n' := by
    intro n
    by_cases h : ∃ face cut rank, Encodable.encode (kid b n) < m ∧ Picks v b face cut rank n
    · obtain ⟨face,cut,rank,h1,h2⟩ := h
      obtain ⟨n',e,hk,c,hc,h4⟩ := P.pick F' hb h1 h2
      refine ⟨c,hc,fun cut' q1 q2 face₁ cut₁ rank₁ _ h5 => ?_⟩
      obtain ⟨-,⟨-,p,-,g2,g3,-⟩,-⟩ := h2
      obtain ⟨-,⟨-,p',-,g2',g3',-⟩,-⟩ := h5
      cases Option.some.inj (g2.symm.trans g2')
      obtain rfl : face = face₁ := g3.symm.trans g3'
      obtain ⟨rank',h6⟩ := h4 cut' q1 q2
      exact ⟨n',rank',e,hk,h6⟩
    · exact ⟨1,one_pos,fun _ _ _ face cut rank h1 h2 => absurd ⟨face,cut,rank,h1,h2⟩ h⟩
  choose c hc h using one
  obtain ⟨c₀,h1,h2⟩ : ∃ c₀ > 0, ∀ n ∈ {n | Encodable.encode (kid b n) < m}, c₀ ≤ c n := by
    rcases {n | Encodable.encode (kid b n) < m}.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1,one_pos,fun n hn => by rw [h0] at hn; exact hn.elim⟩
    · obtain ⟨n,-,hn⟩ := fin.exists_minimalFor c _ h0
      exact ⟨c n,hc n,fun k hk => (le_total (c n) (c k)).elim id fun h => hn hk h⟩
  exact ⟨c₀,h1,fun cut' q1 q2 n face cut rank q3 q4 => h n cut' q1 (q2.trans_le (h2 n q3)) face cut rank q3 q4⟩

/-- Sign and rank of a picked child are determined by the cutoff. -/
theorem picks_same (F : TreeFine v) {a : S12.Address} {f f' : Bool} {cut : ℝ} {r r' n : ℕ} (h : Picks v a f cut r n) (h' : Picks v a f' cut r' n) : f = f' ∧ r = r' := by
  obtain ⟨τ,⟨k,c,b1,b2,b3,-⟩,h2⟩ := h
  obtain ⟨τ',⟨k',c',b1',b2',b3',-⟩,h2'⟩ := h'
  cases Option.some.inj (b2.symm.trans b2')
  obtain rfl : f = f' := b3.symm.trans b3'
  obtain rfl := F.once a n _ _ _ _ b1 b1'
  exact ⟨rfl,by exact_mod_cast h2.symm.trans h2'⟩

/-- Below every bound there is a cutoff for which the codes of all letters are larger than M. -/
theorem big_cut (M : ℕ) {r : ℝ} (hr : 0 < r) : ∃ κ : ℚ, 0 < κ ∧ (κ : ℝ) < r ∧ ∀ f ρ, M < P865.kid f κ ρ := by
  obtain ⟨r',h1,h2⟩ := exists_rat_btwn hr
  have h1 : (0 : ℚ) < r' := by exact_mod_cast h1
  have fin : {p : Bool × ℚ × ℕ | Encodable.encode p ≤ M}.Finite :=
    Set.Finite.of_finite_image ((Set.finite_Iic M).subset (by rintro _ ⟨p,hp,rfl⟩; exact hp)) (f := Encodable.encode) fun _ _ _ _ h => Encodable.encode_injective h
  obtain ⟨κ,k1,k2⟩ := (Set.Ioo_infinite h1).exists_notMem_finite (fin.image fun p => p.2.1)
  exact ⟨κ,k1.1,lt_trans (by exact_mod_cast k1.2) h2,fun f ρ => not_le.1 fun h => k2 ⟨(f,κ,ρ),h,rfl⟩⟩

theorem Partners.step (P : Partners m v v' φ θ) (F' : TreeFine v') (M : ℕ) {b : S12.Address} (hb : Encodable.encode b < m) :
    ∃ κ' : ℚ, 0 < κ' ∧ (∀ f ρ, M < P865.kid f κ' ρ) ∧ ∀ d i, Encodable.encode d < m → Step v b i d → ∃ j, Code κ' i j ∧ Step v' (φ b) j (φ d) := by
  obtain ⟨c,hc,h4⟩ := P.small F' hb
  have hu := F'.unit
  obtain ⟨κ',hκ0,k2,k3⟩ := big_cut M (div_pos hc hu)
  have k1 : (0 : ℝ) < κ' := by exact_mod_cast hκ0
  refine ⟨κ',hκ0,k3,fun d i hd h => ?_⟩
  obtain ⟨face,κ,rank,n,h1,h2,h3,rfl⟩ := h
  obtain ⟨n',rank',e,-,h5⟩ := h4 _ (mul_pos k1 hu) ((lt_div_iff₀ hu).1 k2) n face _ rank hd h3
  exact ⟨_,⟨face,rank',by rw [h1]; rfl,rfl⟩,face,κ',rank',n',Encodable.encodek _,hκ0,h5,e⟩

/-- Two letters with one cutoff, whose partners have the same new letter, are equal. -/
theorem Partners.letter (P : Partners m v v' φ θ) (F : TreeFine v) (F' : TreeFine v') {b d d' : S12.Address} (hb : Encodable.encode b < m) (hd : Encodable.encode d < m) (hd' : Encodable.encode d' < m)
    {κ : ℚ} {f f' : Bool} {ρ ρ' j : ℕ} (h : Step v b (P865.kid f κ ρ) d) (h' : Step v b (P865.kid f' κ ρ') d') (k : Step v' (φ b) j (φ d)) (k' : Step v' (φ b) j (φ d')) : f = f' ∧ ρ = ρ' := by
  have e := k.unique F' k'
  obtain ⟨f₁,κ₁,ρ₁,n,h1,h2,h3,rfl⟩ := h
  obtain ⟨f₂,κ₂,ρ₂,n',h1',h2',h3',rfl⟩ := h'
  cases (Encodable.encodek _).symm.trans h1
  cases (Encodable.encodek _).symm.trans h1'
  obtain ⟨i,e1,q1⟩ := P.kids b n hb hd
  obtain ⟨i',e2,q2⟩ := P.kids b n' hb hd'
  obtain rfl : i = i' := kid_inj (e1.symm.trans (e.trans e2))
  obtain ⟨τ,⟨l,c,b1,-⟩,-⟩ := id h3
  obtain ⟨τ',⟨l',c',b1',-⟩,-⟩ := id h3'
  obtain rfl : τ = τ' := (θ b).injective (F'.once _ _ _ _ _ _ (q1 _ _ b1) (q2 _ _ b1'))
  obtain rfl := F.apart _ _ _ _ _ _ b1 b1'
  exact picks_same F h3 h3'

/-- The addresses all of whose beginnings name callers with numbers below m. -/
def Named (m : ℕ) (v : SurfaceInput) : Set S12.Address := {A | ∀ n ≤ A.length, ∃ b, TreeName v (A.take n) b ∧ Encodable.encode b < m}

theorem Named.init {A : S12.Address} {i : ℕ} (h : A ++ [i] ∈ Named m v) : A ∈ Named m v := fun n hn => by
  have := h n (hn.trans (by simp))
  rwa [List.take_append_of_le_length hn] at this

theorem Named.name (F : TreeFine v) {A : S12.Address} (h : A ∈ Named m v) {b : S12.Address} (hb : TreeName v A b) : Encodable.encode b < m := by
  obtain ⟨b',h1,h2⟩ := h A.length le_rfl
  rw [List.take_length] at h1
  rwa [name_unique F A hb h1]

/-- **New addresses**, for a set G of named addresses in which the children of one caller are named with one cutoff. The new addresses have this property too, and the codes of their letters are
larger than any given M. -/
theorem codes (F : TreeFine v) (F' : TreeFine v') (P : Partners m v v' φ θ) (M : ℕ) {G : Set S12.Address} (hG : ∀ A i, A ++ [i] ∈ G → A ∈ G) (hN : G ⊆ Named m v)
    {κ : S12.Address → ℚ} (hκ : ∀ A i, A ++ [i] ∈ G → OldLetter (κ A) A i) : ∃ (ℓ : S12.Address → ℕ → ℕ) (κ' : S12.Address → ℚ), (∀ A, 0 < κ' A) ∧ (∀ A f ρ, M < P865.kid f (κ' A) ρ) ∧ (∀ A i, A ++ [i] ∈ G → NewLetter (κ' A) A i (ℓ A i)) ∧
    (∀ A ∈ G, ∀ b, TreeName v A b → TreeName v' (recode ℓ [] A) (φ b)) ∧ (∀ A ∈ G, addressBlue (recode ℓ [] A) = addressBlue A) ∧
    ∀ A ∈ G, ∀ B ∈ G, recode ℓ [] A = recode ℓ [] B → A = B := by
  have cut : ∀ A, ∃ κ' : ℚ, 0 < κ' ∧ (∀ f ρ, M < P865.kid f κ' ρ) ∧ ∀ i, A ++ [i] ∈ G → ∃ j, NewLetter κ' A i j ∧ ∀ c b, TreeName v A c → TreeName v (A ++ [i]) b → Letter v' A (φ c) j (φ b) := by
    intro A
    by_cases hA : ∃ c, TreeName v A c ∧ Encodable.encode c < m
    · obtain ⟨c,h3,hc⟩ := hA
      obtain ⟨κ',k0,kM,k1⟩ := P.step F' M hc
      refine ⟨κ',k0,kM,fun i h => ?_⟩
      obtain ⟨b,h1,h2⟩ := hN h _ le_rfl
      rw [List.take_length] at h1
      obtain ⟨c',h3',h4⟩ := name_snoc.1 h1
      obtain rfl := name_unique F _ h3 h3'
      suffices ∃ j, NewLetter κ' A i j ∧ Letter v' A (φ c) j (φ b) by
        obtain ⟨j,q1,q2⟩ := this
        refine ⟨j,q1,fun c' b' k1 k2 => ?_⟩
        rwa [name_unique F _ k1 h3, name_unique F _ k2 h1]
      unfold Letter at h4
      unfold NewLetter Letter
      split_ifs at h4 ⊢ with hA
      · subst hA
        obtain rfl : c = [] := h3
        cases i with
        | zero => exact ⟨0,rfl,(congrArg φ h4).trans P.red⟩
        | succ i =>
          obtain ⟨j,q1,q2⟩ := k1 _ _ h2 h4
          rw [P.blue] at q2
          exact ⟨j + 1,⟨j,rfl,q1⟩,q2⟩
      · exact k1 _ _ h2 h4
    · obtain ⟨κ',k0,-,kM⟩ := big_cut M one_pos
      exact ⟨κ',k0,kM,fun i h => absurd (by
        obtain ⟨b,h1,h2⟩ := Named.init (hN h) _ le_rfl
        rw [List.take_length] at h1; exact ⟨b,h1,h2⟩) hA⟩
  choose κ' k0 kM key using cut
  choose! ℓ h1 h2 using key
  have nil_iff : ∀ A, recode ℓ [] A = [] ↔ A = [] := fun A => by rw [← List.length_eq_zero_iff, recode_length, List.length_eq_zero_iff]
  refine ⟨ℓ,κ',k0,kM,h1,fun A => ?_,fun A => ?_,recode_injective hG fun A i j hi hj e => ?_⟩
  · induction A using List.reverseRecOn with
    | nil => intro _ b hb; rw [show b = [] from hb, P.blue]; rfl
    | append_singleton A i ih =>
      intro hA b hb
      obtain ⟨c,h3,h4⟩ := name_snoc.1 hb
      rw [recode_append]
      refine name_snoc.2 ⟨φ c,ih (hG _ _ hA) c h3,?_⟩
      have := h2 A i hA c b h3 hb
      unfold Letter at this ⊢
      rw [List.nil_append]
      simp only [nil_iff]
      exact this
  · induction A using List.reverseRecOn with
    | nil => intro _; rfl
    | append_singleton A i ih =>
      intro hA
      rw [recode_append]
      exact (h1 A i hA).blue (nil_iff A) (ih (hG _ _ hA))
  · obtain ⟨b,b1,b2⟩ := hN hi _ le_rfl
    obtain ⟨b',b1',b2'⟩ := hN hj _ le_rfl
    rw [List.take_length] at b1 b1'
    obtain ⟨c,c1,c2⟩ := name_snoc.1 b1
    obtain ⟨c',c1',c2'⟩ := name_snoc.1 b1'
    obtain rfl := name_unique F _ c1 c1'
    have hc := Named.name F (Named.init (hN hi)) c1
    have q := h2 A i hi c b c1 b1
    have q' := h2 A j hj c b' c1 b1'
    have o := hκ A i hi
    have o' := hκ A j hj
    have w := h1 A i hi
    have w' := h1 A j hj
    rw [← e] at q' w'
    unfold Letter at c2 c2' q q'
    unfold OldLetter at o o'
    unfold NewLetter at w w'
    split_ifs at c2 c2' q q' o o' w w' with hA
    · subst hA
      obtain rfl : c = [] := c1
      cases i with
      | zero => cases j with
        | zero => rfl
        | succ j => obtain ⟨j',e',-⟩ := w'; rw [show ℓ [] 0 = 0 from w] at e'; omega
      | succ i =>
        obtain ⟨j₁,e₁,-⟩ := w
        cases j with
        | zero => rw [show ℓ [] (i + 1) = 0 from w'] at e₁; omega
        | succ j =>
          rw [e₁] at q q'
          obtain ⟨f,ρ,rfl⟩ := o
          obtain ⟨f',ρ',rfl⟩ := o'
          obtain ⟨rfl,rfl⟩ := P.letter F F' hc b2 b2' c2 c2' (by rw [P.blue]; exact q) (by rw [P.blue]; exact q')
          rfl
    · obtain ⟨f,ρ,rfl⟩ := o
      obtain ⟨f',ρ',rfl⟩ := o'
      obtain ⟨rfl,rfl⟩ := P.letter F F' hc b2 b2' c2 c2' q q'
      rfl

/-- **New cutoffs and ranks** for the jumps which the requests designate: functions of the old ones and of the address. -/
theorem jump_code (F' : TreeFine v') (P : Partners m v v' φ θ) (b : S12.Address) (face : Bool) (ε : ℚ) (rank : ℕ) (n : ℕ) (hb : Encodable.encode b < m) (hn : Encodable.encode (kid b n) < m)
    (h : Picks v b face ε rank n) : ∃ (ε' : ℚ) (rank' n' : ℕ), 0 < ε' ∧ φ (kid b n) = kid (φ b) n' ∧ (∀ k τ, BornAt v b n k τ → BornAt v' (φ b) n' k (θ b τ)) ∧ Picks v' (φ b) face ε' rank' n' := by
  obtain ⟨n',e,hk,c,hc,h4⟩ := P.pick F' hb hn h
  obtain ⟨ε',e1,e2⟩ := exists_rat_btwn hc
  obtain ⟨rank',h5⟩ := h4 _ e1 e2
  exact ⟨ε',rank',n',by exact_mod_cast e1,e,hk,h5⟩

end CriticalFK.P2067
