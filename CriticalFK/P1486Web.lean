import CriticalFK.F06SphereTopology
import MoT.Pf.S01_M4

/-! P1486, abstract part: a finite graph drawn on a sphere which separates two points contains a simple
cycle which separates them. Only Janiszewski's property is used. -/
noncomputable section
open Set Function Topology MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1486

variable {X : Type*} [TopologicalSpace X]

theorem off_iff {A : Set X} {a b : X} :
    Off A a b ↔ ∃ E, IsPreconnected E ∧ a ∈ E ∧ b ∈ E ∧ Disjoint E A := by
  constructor
  · intro h
    have ha : a ∈ Aᶜ := connectedComponentIn_nonempty_iff.1 ⟨b, h⟩
    exact ⟨_, isPreconnected_connectedComponentIn, mem_connectedComponentIn ha, h,
      disjoint_left.2 fun z hz hz' => connectedComponentIn_subset _ _ hz hz'⟩
  · rintro ⟨E, h1, h2, h3, h4⟩
    exact h1.subset_connectedComponentIn h2 (fun z hz => disjoint_left.1 h4 hz) h3

theorem off_mono {A B : Set X} {a b : X} (h : Off B a b) (hAB : A ⊆ B) : Off A a b := by
  obtain ⟨E, h1, h2, h3, h4⟩ := off_iff.1 h
  exact off_iff.2 ⟨E, h1, h2, h3, h4.mono_right hAB⟩

theorem off_empty (h : SphereLike X) (a b : X) : Off (∅ : Set X) a b := by
  have := h.connected
  exact off_iff.2 ⟨univ, isPreconnected_univ, mem_univ _, mem_univ _, by simp⟩

theorem off_point (h : SphereLike X) {p a b : X} (ha : a ≠ p) (hb : b ≠ p) : Off {p} a b :=
  off_iff.2 ⟨_, h.noCut p, ha, hb, disjoint_compl_left⟩

/-- Finitely many points do not matter. -/
theorem off_finite (h : SphereLike X) {A P : Set X} {a b : X} (hA : IsClosed A) (hP : P.Finite)
    (ha : a ∉ P) (hb : b ∉ P) (hab : Off A a b) : Off (A ∪ P) a b := by
  have := h.metrizable
  induction P, hP using Set.Finite.induction_on with
  | empty => simpa using hab
  | @insert p S hp hS ih =>
    have h1 := ih (fun e => ha (.inr e)) (fun e => hb (.inr e))
    have h2 := h.jan _ {p} (hA.union hS.isClosed) isClosed_singleton
      ((subsingleton_singleton.anti inter_subset_right).isPreconnected) _ _ h1
      (off_point h (fun e => ha (.inl e)) (fun e => hb (.inl e)))
    refine off_mono h2 ?_
    rintro z (hz | rfl | hz)
    · exact .inl (.inl hz)
    · exact .inr rfl
    · exact .inl (.inr hz)

/-- Closed sets which meet the rest in one common point can be added. -/
theorem off_petals (h : SphereLike X) {ι : Type*} (F : Finset ι) (T : ι → Set X) {A : Set X} {c a b : X}
    (hA : IsClosed A) (hT : ∀ i ∈ F, IsClosed (T i))
    (hTA : ∀ i ∈ F, T i ⊆ A ∨ (T i ∩ A ⊆ {c} ∧ ∀ j ∈ F, T i = T j ∨ T i ∩ T j ⊆ {c}))
    (hab : Off A a b) (hoff : ∀ i ∈ F, Off (T i) a b) : Off (A ∪ ⋃ i ∈ F, T i) a b := by
  suffices ∀ G ⊆ F, Off (A ∪ ⋃ i ∈ G, T i) a b from this F subset_rfl
  intro G
  induction G using Finset.induction_on with
  | empty => intro _; simpa using hab
  | insert i G hi ih =>
    intro hG
    have hiF := hG (Finset.mem_insert_self _ _)
    have hGF : G ⊆ F := fun j hj => hG (Finset.mem_insert_of_mem hj)
    have h1 := ih hGF
    by_cases hsub : T i ⊆ A ∪ ⋃ j ∈ G, T j
    · refine off_mono h1 ?_
      rw [Finset.set_biUnion_insert]
      exact union_subset subset_union_left (union_subset hsub subset_union_right)
    · have h2 := (hTA i hiF).resolve_left fun e => hsub (e.trans subset_union_left)
      have hcl : IsClosed (A ∪ ⋃ j ∈ G, T j) :=
        hA.union (G.finite_toSet.isClosed_biUnion fun j hj => hT j (hGF hj))
      refine off_mono (h.jan _ _ hcl (hT i hiF) ?_ _ _ h1 (hoff i hiF)) ?_
      · refine (subsingleton_singleton (a := c)).anti ?_ |>.isPreconnected
        rintro z ⟨hz | hz, hz'⟩
        · exact h2.1 ⟨hz', hz⟩
        · obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
          rcases h2.2 j (hGF hj) with e | e
          · exact (hsub (e ▸ subset_union_of_subset_right (subset_biUnion_of_mem (u := T) hj) _)).elim
          · exact e ⟨hz', hz⟩
      · rw [Finset.set_biUnion_insert, union_comm (T i), ← union_assoc]

/-- Darts drawn as closed connected sets which meet in their ends only. -/
structure Web (X α : Type*) [TopologicalSpace X] where
  flip : α → α
  org : α → X
  arc : α → Set X
  flip_flip : ∀ a, flip (flip a) = a
  flip_ne : ∀ a, flip a ≠ a
  arc_flip : ∀ a, arc (flip a) = arc a
  closed : ∀ a, IsClosed (arc a)
  conn : ∀ a, IsPreconnected (arc a)
  org_mem : ∀ a, org a ∈ arc a
  off : ∀ a, org a ≠ org (flip a) → ∀ x y, x ∉ arc a → y ∉ arc a → Off (arc a) x y
  meet : ∀ a b, b ≠ a → b ≠ flip a → arc a ∩ arc b ⊆ {org a, org (flip a)}

variable {α : Type*} (W : Web X α)
namespace Web

theorem end_mem (a : α) : W.org (W.flip a) ∈ W.arc a := W.arc_flip a ▸ W.org_mem _

theorem meet' (a b : α) (h1 : b ≠ a) (h2 : b ≠ W.flip a) :
    W.arc a ∩ W.arc b ⊆ {W.org b, W.org (W.flip b)} := by
  rw [inter_comm]
  exact W.meet b a h1.symm fun h => h2 (by rw [h, W.flip_flip])

/-- The union of the arcs of a list. -/
def un (l : List α) : Set X := ⋃ a ∈ l, W.arc a

theorem mem_un {l : List α} {z : X} : z ∈ W.un l ↔ ∃ a ∈ l, z ∈ W.arc a := by simp [un]

/-- Simple paths. -/
inductive Path (S : α → Prop) : X → List α → X → Prop
  | nil (u : X) : Path S u [] u
  | cons (d : α) (l : List α) (v : X) (hd : S d) (h : Path S (W.org (W.flip d)) l v)
      (hv : W.org d ≠ v) (hl : W.org d ∉ l.map W.org) : Path S (W.org d) (d :: l) v

variable {W} {S : α → Prop}

theorem Path.suffix {u v w : X} {l : List α} (h : W.Path S u l v) (hw : w ∈ l.map W.org ∨ w = v) :
    ∃ l', W.Path S w l' v := by
  induction h with
  | nil u => simp at hw; exact ⟨[], hw ▸ .nil _⟩
  | cons d l v hd h hv hl ih =>
    rcases hw with hw | rfl
    · rw [List.map_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨_, .cons d l v hd h hv hl⟩
      · exact ih (.inl hw)
    · exact ⟨[], .nil _⟩

theorem Path.exists_of_reach {u v : X}
    (h : Relation.ReflTransGen (fun x y => ∃ d, S d ∧ W.org d = x ∧ W.org (W.flip d) = y) u v) :
    ∃ l, W.Path S u l v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .nil _⟩
  | head h _ ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := h
    obtain ⟨l, hl⟩ := ih
    by_cases h1 : W.org d ∈ l.map W.org ∨ W.org d = v
    · exact hl.suffix h1
    · push Not at h1
      exact ⟨_, .cons d l v hd hl h1.2 h1.1⟩

theorem Path.all {u v : X} {l : List α} (h : W.Path S u l v) : ∀ d ∈ l, S d := by
  induction h with
  | nil => simp
  | cons d l v hd h hv hl ih => simpa using ⟨hd, ih⟩

theorem Path.nodup {u v : X} {l : List α} (h : W.Path S u l v) : (l.map W.org).Nodup ∧ v ∉ l.map W.org := by
  induction h with
  | nil => simp
  | cons d l v hd h hv hl ih =>
    rw [List.map_cons, List.nodup_cons, List.mem_cons]
    exact ⟨⟨hl, ih.1⟩, fun e => e.elim (fun e => hv e.symm) ih.2⟩

theorem Path.head {u v : X} {l : List α} (h : W.Path S u l v) : u ∈ l.map W.org ∨ u = v := by
  cases h with
  | nil => exact .inr rfl
  | cons d l v => exact .inl (by simp)

theorem Path.inv {u v : X} {l : List α} (h : W.Path S u l v) :
    (l = [] ∧ u = v) ∨ ∃ d l', l = d :: l' ∧ W.org d = u ∧ S d ∧ W.Path S (W.org (W.flip d)) l' v ∧ u ≠ v ∧
      u ∉ l'.map W.org := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons d l v hd h hv hl => exact .inr ⟨d, l, rfl, rfl, hd, h, hv, hl⟩

theorem Path.no_flip {u v : X} {l : List α} (h : W.Path S u l v) : ∀ d ∈ l, W.flip d ∉ l := by
  induction h with
  | nil => simp
  | cons d l v hd h hv hl ih =>
    have key : W.flip d ∉ l := by
      intro hm
      rcases h.inv with ⟨rfl, -⟩ | ⟨d', l', rfl, e, -, h', -, hl'⟩
      · simp at hm
      · rcases List.mem_cons.1 hm with hm | hm
        · have h1 : W.org (W.flip d') = W.org d := by rw [← hm, W.flip_flip]
          rw [h1] at h'
          rcases h'.head with h2 | h2
          · exact hl (by simp only [List.map_cons, List.mem_cons]; exact .inr h2)
          · exact hv h2
        · exact hl' (List.mem_map_of_mem hm)
    intro x hx hx'
    rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hx' with hx' | hx'
    · exact W.flip_ne _ hx'
    · exact key hx'
    · exact key (by rwa [← hx', W.flip_flip])
    · exact ih x hx hx'

theorem Path.connected {u v : X} {l : List α} (h : W.Path S u l v) :
    IsPreconnected (insert u (W.un l)) ∧ v ∈ insert u (W.un l) := by
  induction h with
  | nil u => simpa [un] using isPreconnected_singleton
  | cons d l v hd h hv hl ih =>
    have e : insert (W.org d) (W.un (d :: l)) = W.arc d ∪ insert (W.org (W.flip d)) (W.un l) := by
      ext z
      have h1 := W.org_mem d
      have h2 := W.end_mem d
      simp only [un, List.mem_cons, iUnion_iUnion_eq_or_left, mem_insert_iff, mem_union]
      constructor
      · rintro (rfl | hz | hz)
        · exact .inl h1
        · exact .inl hz
        · exact .inr (.inr hz)
      · rintro (hz | rfl | hz)
        · exact .inr (.inl hz)
        · exact .inr (.inl h2)
        · exact .inr (.inr hz)
    rw [e]
    exact ⟨(W.conn d).union _ (W.end_mem d) (mem_insert _ _) ih.1, .inr ih.2⟩

variable (W)
/-- The union of the arcs of a finite set. -/
def uf (E : Finset α) : Set X := ⋃ a ∈ E, W.arc a
variable {W}

theorem mem_uf {E : Finset α} {z : X} : z ∈ W.uf E ↔ ∃ a ∈ E, z ∈ W.arc a := by simp [uf]

theorem uf_closed (E : Finset α) : IsClosed (W.uf E) := E.finite_toSet.isClosed_biUnion fun a _ => W.closed a

theorem un_closed (l : List α) : IsClosed (W.un l) := by
  have : W.un l = W.uf l.toFinset := by ext; simp [mem_un, mem_uf]
  rw [this]; exact uf_closed _

/-- In a minimal separating set every dart lies on a separating cycle. -/
theorem cycle_of_minimal (h : SphereLike X) {E : Finset α} {x y : X} (hx : x ∉ W.uf E) (hy : y ∉ W.uf E)
    (hE : ¬ Off (W.uf E) x y) (hmin : ∀ E' ⊂ E, Off (W.uf E') x y) {e : α} (he : e ∈ E ∨ W.flip e ∈ E) :
    ∃ l, W.Path (fun d => (d ∈ E ∨ W.flip d ∈ E) ∧ d ≠ e ∧ d ≠ W.flip e) (W.org (W.flip e)) l (W.org e) ∧
      ¬ Off (W.arc e ∪ W.un l) x y := by
  obtain ⟨e₀, he₀, ha, hee⟩ : ∃ e₀ ∈ E, W.arc e₀ = W.arc e ∧ (e = e₀ ∨ e = W.flip e₀) := by
    rcases he with he | he
    · exact ⟨e, he, rfl, .inl rfl⟩
    · exact ⟨_, he, W.arc_flip e, .inr (W.flip_flip e).symm⟩
  set E' := E.erase e₀ with hE'
  have hE'E : E' ⊂ E := Finset.erase_ssubset he₀
  have hfl : W.flip e₀ ∉ E := by
    intro hf
    refine hE (off_mono (hmin E' hE'E) ?_)
    intro z hz
    obtain ⟨d, hd, hz⟩ := mem_uf.1 hz
    by_cases hde : d = e₀
    · subst hde
      exact mem_uf.2 ⟨W.flip d, Finset.mem_erase.2 ⟨W.flip_ne d, hf⟩, (W.arc_flip d).symm ▸ hz⟩
    · exact mem_uf.2 ⟨d, Finset.mem_erase.2 ⟨hde, hd⟩, hz⟩
  have hne : ∀ d ∈ E', d ≠ e ∧ d ≠ W.flip e := by
    intro d hd
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hd
    have h3 : d ≠ W.flip e₀ := fun h => hfl (h ▸ h2)
    rcases hee with rfl | rfl
    · exact ⟨h1, h3⟩
    · exact ⟨h3, by rwa [W.flip_flip]⟩
  have hun : W.uf E ⊆ W.uf E' ∪ W.arc e := by
    intro z hz
    obtain ⟨d, hd, hz⟩ := mem_uf.1 hz
    by_cases hde : d = e₀
    · subst hde; exact .inr (ha ▸ hz)
    · exact .inl (mem_uf.2 ⟨d, Finset.mem_erase.2 ⟨hde, hd⟩, hz⟩)
  have heE : W.arc e ⊆ W.uf E := fun z hz => mem_uf.2 ⟨e₀, he₀, ha ▸ hz⟩
  have hBE : W.uf E' ⊆ W.uf E := fun z hz => by
    obtain ⟨d, hd, hz⟩ := mem_uf.1 hz
    exact mem_uf.2 ⟨d, Finset.mem_of_mem_erase hd, hz⟩
  set S : α → Prop := fun d => (d ∈ E ∨ W.flip d ∈ E) ∧ d ≠ e ∧ d ≠ W.flip e with hS
  have hSE : ∀ d, S d → d ∈ E' ∨ W.flip d ∈ E' := by
    rintro d ⟨h1 | h1, h2, h3⟩
    · refine .inl (Finset.mem_erase.2 ⟨?_, h1⟩)
      rintro rfl
      rcases hee with rfl | rfl
      · exact h2 rfl
      · exact h3 (W.flip_flip _).symm
    · refine .inr (Finset.mem_erase.2 ⟨?_, h1⟩)
      rintro rfl
      rcases hee with rfl | rfl
      · exact h3 (W.flip_flip _).symm
      · exact h2 (W.flip_flip _).symm
  have hES : ∀ d ∈ E', S d ∧ S (W.flip d) := by
    intro d hd
    have h1 := hne d hd
    refine ⟨⟨.inl (Finset.mem_of_mem_erase hd), h1⟩, .inr ?_, ?_, ?_⟩
    · rw [W.flip_flip]; exact Finset.mem_of_mem_erase hd
    · intro h; exact h1.2 (by rw [← h, W.flip_flip])
    · intro h; exact h1.1 (by rw [← W.flip_flip d, h, W.flip_flip])
  by_cases hreach : Relation.ReflTransGen (fun x y => ∃ d, S d ∧ W.org d = x ∧ W.org (W.flip d) = y)
      (W.org (W.flip e)) (W.org e)
  · obtain ⟨l, hl⟩ := Path.exists_of_reach hreach
    refine ⟨l, hl, fun hoff => hE ?_⟩
    have hlE : W.un l ⊆ W.uf E' := by
      intro z hz
      obtain ⟨d, hd, hz⟩ := W.mem_un.1 hz
      rcases hSE d (hl.all d hd) with h1 | h1
      · exact mem_uf.2 ⟨d, h1, hz⟩
      · exact mem_uf.2 ⟨_, h1, (W.arc_flip d).symm ▸ hz⟩
    obtain ⟨hcon, hend⟩ := hl.connected
    have hint : W.uf E' ∩ (W.arc e ∪ W.un l) ⊆ insert (W.org (W.flip e)) (W.un l) := by
      rintro z ⟨hz, hz' | hz'⟩
      · obtain ⟨d, hd, hz⟩ := mem_uf.1 hz
        rcases W.meet e d (hne d hd).1 (hne d hd).2 ⟨hz', hz⟩ with rfl | rfl
        · exact hend
        · exact mem_insert _ _
      · exact .inr hz'
    refine off_mono (h.jan _ _ (uf_closed E') ((W.closed e).union (un_closed l)) ?_ _ _ (hmin E' hE'E) hoff)
      (hun.trans (union_subset_union_right _ subset_union_left))
    cases hl' : l with
    | nil =>
      subst hl'
      exact ((subsingleton_singleton (a := W.org (W.flip e))).anti (hint.trans (by simp [un]))).isPreconnected
    | cons d l' =>
      rw [← hl']
      have e1 : W.uf E' ∩ (W.arc e ∪ W.un l) = insert (W.org (W.flip e)) (W.un l) := by
        refine hint.antisymm (insert_subset ⟨hlE ?_, .inl (W.end_mem e)⟩ fun z hz => ⟨hlE hz, .inr hz⟩)
        rcases hl.inv with ⟨h1, -⟩ | ⟨f, l'', h1, h2, -⟩
        · rw [h1] at hl'; cases hl'
        · exact W.mem_un.2 ⟨f, by rw [h1]; exact List.mem_cons_self, h2 ▸ W.org_mem f⟩
      rw [e1]; exact hcon
  · exfalso
    apply hE
    set T : X → Prop := Relation.ReflTransGen (fun x y => ∃ d, S d ∧ W.org d = x ∧ W.org (W.flip d) = y)
      (W.org (W.flip e)) with hT
    have hstep : ∀ d ∈ E', (T (W.org d) ↔ T (W.org (W.flip d))) := fun d hd =>
      ⟨fun h1 => h1.tail ⟨d, (hES d hd).1, rfl, rfl⟩,
        fun h1 => h1.tail ⟨W.flip d, (hES d hd).2, rfl, by rw [W.flip_flip]⟩⟩
    have hends : ∀ d ∈ E', ∀ z ∈ ({W.org d, W.org (W.flip d)} : Set X), (T z ↔ T (W.org d)) := by
      rintro d hd z (rfl | rfl)
      · rfl
      · exact (hstep d hd).symm
    let E1 := E'.filter fun d => T (W.org d)
    let E2 := E'.filter fun d => ¬ T (W.org d)
    have hE1 : Off (W.uf E1) x y := hmin _ ((Finset.filter_subset _ _).trans_ssubset hE'E)
    have hE2 : Off (W.uf E2) x y := hmin _ ((Finset.filter_subset _ _).trans_ssubset hE'E)
    have hab : W.org e ≠ W.org (W.flip e) := fun h1 => hreach (h1 ▸ .refl)
    have hee' := W.off e hab x y (fun hz => hx (heE hz)) (fun hz => hy (heE hz))
    have hTb : T (W.org (W.flip e)) := .refl
    have h12 := h.jan _ _ (uf_closed E1) (W.closed e) ((subsingleton_singleton (a := W.org (W.flip e))).anti (by
      rintro z ⟨hz, hz'⟩
      obtain ⟨d, hd, hz⟩ := mem_uf.1 hz
      obtain ⟨hd, hd'⟩ := Finset.mem_filter.1 hd
      rcases W.meet e d (hne d hd).1 (hne d hd).2 ⟨hz', hz⟩ with h1 | h1
      · exact absurd ((hends d hd z (W.meet' e d (hne d hd).1 (hne d hd).2 ⟨hz', hz⟩)).2 hd') (h1 ▸ hreach)
      · exact h1)).isPreconnected _ _ hE1 hee'
    refine off_mono (h.jan _ _ ((uf_closed E1).union (W.closed e)) (uf_closed E2)
      ((subsingleton_singleton (a := W.org e)).anti ?_).isPreconnected _ _ h12 hE2) ?_
    · rintro z ⟨hz | hz, hz'⟩
      · obtain ⟨d, hd, hz⟩ := mem_uf.1 hz
        obtain ⟨d', hd', hz'⟩ := mem_uf.1 hz'
        obtain ⟨hd, h1⟩ := Finset.mem_filter.1 hd
        obtain ⟨hd', h2⟩ := Finset.mem_filter.1 hd'
        have n1 : d' ≠ d := by rintro rfl; exact h2 h1
        have n2 : d' ≠ W.flip d := by rintro rfl; exact h2 ((hstep d hd).1 h1)
        have h3 := (hends d hd z (W.meet d d' n1 n2 ⟨hz, hz'⟩)).2 h1
        exact absurd ((hends d' hd' z (W.meet' d d' n1 n2 ⟨hz, hz'⟩)).1 h3) h2
      · obtain ⟨d, hd, hz'⟩ := mem_uf.1 hz'
        obtain ⟨hd, h2⟩ := Finset.mem_filter.1 hd
        rcases W.meet e d (hne d hd).1 (hne d hd).2 ⟨hz, hz'⟩ with h1 | h1
        · exact h1
        · exact absurd ((hends d hd z (W.meet' e d (hne d hd).1 (hne d hd).2 ⟨hz, hz'⟩)).1 (h1 ▸ hTb)) h2
    · refine hun.trans ?_
      rintro z (hz | hz)
      · obtain ⟨d, hd, hz⟩ := mem_uf.1 hz
        by_cases h1 : T (W.org d)
        · exact .inl (.inl (mem_uf.2 ⟨d, Finset.mem_filter.2 ⟨hd, h1⟩, hz⟩))
        · exact .inr (mem_uf.2 ⟨d, Finset.mem_filter.2 ⟨hd, h1⟩, hz⟩)
      · exact .inl (.inr hz)

/-- A separating finite set of darts contains a minimal one. -/
theorem exists_minimal {E : Finset α} {x y : X} (hE : ¬ Off (W.uf E) x y) :
    ∃ E' ⊆ E, ¬ Off (W.uf E') x y ∧ ∀ E'' ⊂ E', Off (W.uf E'') x y := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases h : ∃ E' ⊂ E, ¬ Off (W.uf E') x y
    · obtain ⟨E', h1, h2⟩ := h
      obtain ⟨E'', h3, h4⟩ := ih E' h1 h2
      exact ⟨E'', h3.trans h1.subset, h4⟩
    · push Not at h
      exact ⟨E, subset_rfl, hE, h⟩

end Web
end CriticalFK.P1486
