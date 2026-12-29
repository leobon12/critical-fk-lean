import CriticalFK.P486Rel

/-! P486: the relation of two collared disks is a homeomorphism of the collared disks. -/
noncomputable section
open Set Topology
namespace CriticalFK.P486
open ST1

variable {T X T' Y K B : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Sheet T X} {S' : Sheet T' Y}
  {nx : B → B} {st : Fin 3 → K ⊕ (B × Bool) → K ⊕ (B × Bool)}
  {F : Fan S K B nx st} {F' : Fan S' K B nx st}

theorem rel_iff {t : T} {p : Triangle} {z : Y} : Rel F F' t p z ↔
    (∃ a, t = F.fl (.inl a) ∧ z = S'.inc (F'.fl (.inl a)) p) ∨
    (∃ y, t = F.fl (.inr y) ∧ 2 * p.val.2 ≤ p.val.1 ∧ z = S'.inc (F'.fl (.inr y)) p) ∨
    (∃ b j, j ≤ 2 * F.m b + 1 ∧ ∃ σ ρ, t = F.arc b j ∧ p = cpt (2 * F.m b + 1) j σ ρ ∧
      z = F'.sweep b ((j + σ.1) / (2 * F.m b + 2)) ρ) := by
  constructor
  · rintro (⟨a, p⟩ | ⟨b, x, p, hp⟩ | ⟨b, j, hj, σ, ρ⟩)
    · exact Or.inl ⟨a, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨(b, x), rfl, hp, rfl⟩)
    · exact Or.inr (Or.inr ⟨b, j, hj, σ, ρ, rfl, rfl, rfl⟩)
  · rintro (⟨a, rfl, rfl⟩ | ⟨⟨b, x⟩, rfl, hp, rfl⟩ | ⟨b, j, hj, σ, ρ, rfl, rfl, rfl⟩)
    · exact Rel.core a p
    · exact Rel.side b x p hp
    · exact Rel.fan b j hj σ ρ

/-- An arc triangle is new or one of the two ends. -/
theorem arc_cases (F : Fan S K B nx st) (b : B) {j : ℕ} (hj : j ≤ 2 * F.m b + 1) :
    (j = 0 ∧ F.arc b j = F.fl (.inr (b, true))) ∨ (j = 2 * F.m b + 1 ∧ F.arc b j = F.fl (.inr (nx b, false))) ∨
    (1 ≤ j ∧ j ≤ 2 * F.m b) := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · exact Or.inl ⟨rfl, F.first b⟩
  · rcases hj.eq_or_lt with rfl | h2
    · exact Or.inr (Or.inl ⟨rfl, F.last b⟩)
    · exact Or.inr (Or.inr ⟨h, by omega⟩)

theorem arc_inl (F : Fan S K B nx st) (b : B) {j : ℕ} (hj : j ≤ 2 * F.m b + 1) (a : K) : F.arc b j ≠ F.fl (.inl a) := by
  rcases arc_cases F b hj with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h1, h2⟩
  · rw [h]; exact fun h => by simpa using F.inj h
  · rw [h]; exact fun h => by simpa using F.inj h
  · exact F.new b j _ h1 h2

theorem arc_eq (hC : Core nx st) (F : Fan S K B nx st) {b b' : B} {j j' : ℕ} (hj : j ≤ 2 * F.m b + 1) (hj' : j' ≤ 2 * F.m b' + 1)
    (h : F.arc b j = F.arc b' j') : b = b' ∧ j = j' := by
  rcases arc_cases F b hj with ⟨e, h1⟩ | ⟨e, h1⟩ | ⟨h1, h2⟩ <;>
  rcases arc_cases F b' hj' with ⟨e', h1'⟩ | ⟨e', h1'⟩ | ⟨h1', h2'⟩
  · rw [h1, h1'] at h
    have := F.inj h; simp at this; exact ⟨this, by rw [e, e']⟩
  · rw [h1, h1'] at h
    have := F.inj h; simp at this
  · rw [h1] at h; exact (F.new b' j' _ h1' h2' h.symm).elim
  · rw [h1, h1'] at h
    have := F.inj h; simp at this
  · rw [h1, h1'] at h
    have := F.inj h; simp at this
    obtain rfl := hC.nx_inj this
    exact ⟨rfl, by rw [e, e']⟩
  · rw [h1] at h; exact (F.new b' j' _ h1' h2' h.symm).elim
  · rw [h1'] at h; exact (F.new b j _ h1 h2 h).elim
  · rw [h1'] at h; exact (F.new b j _ h1 h2 h).elim
  · exact F.arc_inj _ _ _ _ h1 h2 h1' h2' h

theorem ori_inj (j : ℕ) {σ σ' : II} (h : ori j σ = ori j σ') : σ = σ' := by
  unfold ori at h
  split_ifs at h
  · rw [← unitInterval.symm_symm σ, h, unitInterval.symm_symm]
  · exact h

theorem cpt_inj (L j : ℕ) {σ ρ σ' ρ' : II} (h : cpt L j σ ρ = cpt L j σ' ρ') : ρ = ρ' ∧ (ρ = 0 ∨ σ = σ') := by
  have key : ρ.1 = ρ'.1 ∧ ρ.1 * (ori j σ).1 = ρ'.1 * (ori j σ').1 := by
    unfold cpt at h
    split_ifs at h
    · have h1 : 2 * ρ.1 * (ori j σ).1 / 3 = 2 * ρ'.1 * (ori j σ').1 / 3 := congrArg (fun p : Triangle => p.val.1) h
      have h2 : ρ.1 / 3 = ρ'.1 / 3 := congrArg (fun p : Triangle => p.val.2) h
      exact ⟨by linarith, by linarith⟩
    · have h1 : ρ.1 * (ori j σ).1 / 3 = ρ'.1 * (ori j σ').1 / 3 := congrArg (fun p : Triangle => p.val.1) h
      have h2 : ρ.1 * (1 - (ori j σ).1) / 3 = ρ'.1 * (1 - (ori j σ').1) / 3 := congrArg (fun p : Triangle => p.val.2) h
      exact ⟨by linarith, by linarith⟩
  refine ⟨Subtype.ext key.1, ?_⟩
  by_cases h0 : ρ.1 = 0
  · exact Or.inl (Subtype.ext h0)
  · right
    have h2 := key.2
    rw [← key.1] at h2
    exact ori_inj j (Subtype.ext (mul_left_cancel₀ h0 h2))

/-- A triangle at the disk: its point in the cone and near the disk goes to the same place. -/
theorem side_fan {y : B × Bool} {b : B} {j : ℕ} (hj : j ≤ 2 * F.m b + 1) {σ ρ : II} (ht : F.fl (.inr y) = F.arc b j)
    (hp : 2 * (cpt (2 * F.m b + 1) j σ ρ).val.2 ≤ (cpt (2 * F.m b + 1) j σ ρ).val.1) :
    F'.sweep b ((j + σ.1) / (2 * F.m b + 2)) ρ = S'.inc (F'.fl (.inr y)) (cpt (2 * F.m b + 1) j σ ρ) := by
  have h0 : j = 0 ∨ j = 2 * F.m b + 1 := by
    rcases arc_cases F b hj with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (F.new b j _ h1 h2 ht.symm).elim
  have hc : cpt (2 * F.m b + 1) j σ ρ = tr (ori j σ) ρ := by unfold cpt; exact ite_eq_left h0
  have h1 : ρ = 0 ∨ ori j σ = 1 := by
    rw [hc, tr_coord] at hp
    simp only at hp
    have h2 := ρ.2.1
    have h3 := (ori j σ).2.2
    by_cases h4 : ρ.1 = 0
    · exact Or.inl (Subtype.ext h4)
    · right
      have h5 : 0 < ρ.1 := lt_of_le_of_ne h2 (Ne.symm h4)
      apply Subtype.ext
      change (ori j σ).1 = 1
      nlinarith
  obtain ⟨b', x, e1, -, e3⟩ := rel_end (F := F) (F' := F') b h0 h1
  have : y = (b', x) := by simpa using F.inj (ht.trans e1)
  rw [e3, this]

theorem rel_fun (hC : Core nx st) {t : T} {p : Triangle} {z z' : Y} (h : Rel F F' t p z) (h' : Rel F F' t p z') : z = z' := by
  rw [rel_iff] at h h'
  rcases h with ⟨a, ht, hz⟩ | ⟨y, ht, hp, hz⟩ | ⟨b, j, hj, σ, ρ, ht, hp, hz⟩ <;>
  rcases h' with ⟨a', ht', hz'⟩ | ⟨y', ht', hp', hz'⟩ | ⟨b', j', hj', σ', ρ', ht', hp', hz'⟩
  · have := F.inj (ht.symm.trans ht'); simp at this; rw [hz, hz', this]
  · have := F.inj (ht.symm.trans ht'); simp at this
  · exact (arc_inl F b' hj' a (ht'.symm.trans ht)).elim
  · have := F.inj (ht.symm.trans ht'); simp at this
  · have := F.inj (ht.symm.trans ht'); simp at this; rw [hz, hz', this]
  · subst hp'
    rw [hz, hz', side_fan hj' (ht.symm.trans ht') hp]
  · exact (arc_inl F b hj a' (ht.symm.trans ht')).elim
  · subst hp
    rw [hz, hz', side_fan hj (ht'.symm.trans ht) hp']
  · obtain ⟨rfl, rfl⟩ := arc_eq hC F hj hj' (ht.symm.trans ht')
    obtain ⟨rfl, h3⟩ := cpt_inj _ _ (hp.symm.trans hp')
    rcases h3 with rfl | rfl
    · rw [hz, hz', F'.sweep_apex b (param_mem hj σ).1 (param_mem hj σ).2, F'.sweep_apex b (param_mem hj σ').1 (param_mem hj σ').2]
    · rw [hz, hz']

theorem rel_inv {t : T} {p : Triangle} {z : Y} (h : Rel F F' t p z) :
    ∃ t' p', S'.inc t' p' = z ∧ Rel F' F t' p' (S.inc t p) := by
  cases h with
  | core a p => exact ⟨_, _, rfl, Rel.core a p⟩
  | side b x p hp => exact ⟨_, _, rfl, Rel.side b x p hp⟩
  | fan b j hj σ ρ =>
    obtain ⟨j', hj', σ', e⟩ := F'.sweep_cell b (param_mem hj σ).1 (param_mem hj σ).2
    refine ⟨F'.arc b j', cpt (2 * F'.m b + 1) j' σ' ρ, ?_, (Rel.fan b j' hj' σ' ρ).copy rfl rfl ?_⟩
    · rw [e, F'.sweep_eq b hj']
    · rw [← e, F.sweep_eq b hj]

theorem rel_congr (hC : Core nx st) {t t' : T} {p p' : Triangle} {z : Y} (he : S.inc t p = S.inc t' p') (h : Rel F F' t p z) :
    Rel F F' t' p' z := by
  have h1 := S.lift (fun t p => {z | Rel F F' t p z}) (fun i t p hi => by
    ext z
    refine ⟨fun h => ?_, fun h => rel_step hC h i hi⟩
    have := rel_step hC h i hi
    rwa [S.inv] at this) he
  have h2 : z ∈ {z | Rel F F' t p z} := h
  rw [h1] at h2; exact h2

/-- The collared disk. -/
def reg (F : Fan S K B nx st) (F' : Fan S' K B nx st) : Set X := {x | ∃ t p z, Rel F F' t p z ∧ S.inc t p = x}

/-- The graph. -/
def gra (F : Fan S K B nx st) (F' : Fan S' K B nx st) : Set (X × Y) := {q | ∃ t p, Rel F F' t p q.2 ∧ S.inc t p = q.1}

theorem gra_compact [Finite K] [Finite B] : IsCompact (gra F F') := by
  have h : gra F F' = (⋃ a : K, range fun p : Triangle => (S.inc (F.fl (.inl a)) p, S'.inc (F'.fl (.inl a)) p)) ∪
      ((⋃ y : B × Bool, (fun p : Triangle => (S.inc (F.fl (.inr y)) p, S'.inc (F'.fl (.inr y)) p)) '' {p | 2 * p.val.2 ≤ p.val.1}) ∪
      ⋃ b : B, ⋃ j : Fin (2 * F.m b + 2), range fun q : II × II => (S.inc (F.arc b j) (cpt (2 * F.m b + 1) j q.1 q.2),
        F'.sweep b ((j + q.1.1) / (2 * F.m b + 2)) q.2)) := by
    ext ⟨x, z⟩
    simp only [gra, mem_ofPred_eq, rel_iff, mem_union, mem_iUnion, mem_range, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨t, p, (⟨a, rfl, rfl⟩ | ⟨y, rfl, hp, rfl⟩ | ⟨b, j, hj, σ, ρ, rfl, rfl, rfl⟩), rfl⟩
      · exact Or.inl ⟨a, p, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨y, p, hp, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨b, ⟨j, by omega⟩, (σ, ρ), rfl, rfl⟩)
    · rintro (⟨a, p, rfl, rfl⟩ | ⟨y, p, hp, rfl, rfl⟩ | ⟨b, j, ⟨σ, ρ⟩, rfl, rfl⟩)
      · exact ⟨_, p, Or.inl ⟨a, rfl, rfl⟩, rfl⟩
      · exact ⟨_, p, Or.inr (Or.inl ⟨y, rfl, hp, rfl⟩), rfl⟩
      · exact ⟨_, _, Or.inr (Or.inr ⟨b, j, by omega, σ, ρ, rfl, rfl, rfl⟩), rfl⟩
  rw [h]
  have hc : IsClosed {p : Triangle | 2 * p.val.2 ≤ p.val.1} := isClosed_le (by fun_prop) (by fun_prop)
  refine (isCompact_iUnion fun a => isCompact_range ((S.cont _).prodMk (S'.cont _))).union
    ((isCompact_iUnion fun y => hc.isCompact.image ((S.cont _).prodMk (S'.cont _))).union
    (isCompact_iUnion fun b => isCompact_iUnion fun j => isCompact_range (((S.cont _).comp (cpt_cont _ _)).prodMk
      ((F'.sweep_cont b).comp (f := fun q : II × II => (((j:ℕ) + q.1.1) / (2 * F.m b + 2), q.2)) (by fun_prop)))))

/-- The two collared disks are homeomorphic. -/
theorem exists_homeo [Finite K] [Finite B] [T2Space X] [T2Space Y] (hC : Core nx st) (F : Fan S K B nx st) (F' : Fan S' K B nx st) :
    ∃ φ : reg F F' ≃ₜ reg F' F, ∀ t p z (h : Rel F F' t p z), (φ ⟨S.inc t p, t, p, z, h, rfl⟩).1 = z := by
  have : CompactSpace (gra F F') := isCompact_iff_compactSpace.1 gra_compact
  have back : ∀ q ∈ gra F F', (q.2, q.1) ∈ gra F' F := by
    rintro ⟨x, z⟩ ⟨t, p, h, rfl⟩
    obtain ⟨t', p', h1, h2⟩ := rel_inv h
    exact ⟨t', p', h2, h1⟩
  have fn : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {T T' : Type} {S : Sheet T X} {S' : Sheet T' Y}
      {F : Fan S K B nx st} {F' : Fan S' K B nx st} {x : X} {y y' : Y}, (x, y) ∈ gra F F' → (x, y') ∈ gra F F' → y = y' := by
    rintro X Y _ _ T T' S S' F F' x y y' ⟨t, p, h, h1⟩ ⟨t', p', h', h1'⟩
    exact rel_fun hC (rel_congr hC (h1.trans h1'.symm) h) h'
  let e1 : gra F F' ≃ reg F F' := Equiv.ofBijective (fun q => ⟨q.1.1, by
      obtain ⟨t, p, h, h1⟩ := q.2; exact ⟨t, p, _, h, h1⟩⟩) ⟨fun q q' h => by
      have h1 : q.1.1 = q'.1.1 := congrArg Subtype.val h
      have h2 := q.2; have h3 := q'.2
      apply Subtype.ext
      refine Prod.ext h1 (fn (x := q.1.1) h2 ?_)
      rw [h1]; exact h3, fun ⟨x, t, p, z, h, h1⟩ => ⟨⟨(x, z), t, p, h, h1⟩, rfl⟩⟩
  let e2 : gra F F' ≃ reg F' F := Equiv.ofBijective (fun q => ⟨q.1.2, by
      obtain ⟨t, p, h, h1⟩ := back _ q.2; exact ⟨t, p, _, h, h1⟩⟩) ⟨fun q q' h => by
      have h1 : q.1.2 = q'.1.2 := congrArg Subtype.val h
      have h2 := back _ q.2; have h3 := back _ q'.2
      apply Subtype.ext
      refine Prod.ext (fn (x := q.1.2) h2 ?_) h1
      rw [h1]; exact h3, fun ⟨x, t, p, z, h, h1⟩ => by
        obtain ⟨t', p', h2, h3⟩ := rel_inv h
        exact ⟨⟨(z, x), t', p', by rw [← h1]; exact h3, h2⟩, rfl⟩⟩
  have c1 : Continuous e1 := by
    apply Continuous.subtype_mk
    exact continuous_fst.comp continuous_subtype_val
  have c2 : Continuous e2 := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp continuous_subtype_val
  refine ⟨(c1.homeoOfEquivCompactToT2).symm.trans c2.homeoOfEquivCompactToT2, fun t p z h => ?_⟩
  have : (c1.homeoOfEquivCompactToT2).symm ⟨S.inc t p, t, p, z, h, rfl⟩ = ⟨(S.inc t p, z), t, p, h, rfl⟩ := by
    rw [Homeomorph.symm_apply_eq]; rfl
  change ((c2.homeoOfEquivCompactToT2) ((c1.homeoOfEquivCompactToT2).symm _)).1 = z
  rw [this]; rfl

#print axioms exists_homeo
end CriticalFK.P486
