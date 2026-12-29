import CriticalFK.P1158Plan
import CriticalFK.P804Loops

/-! P1614: the change of the tape (`P1158.Gap3`). One permutation of the numbers of the sides (`Outside.names`)
acts on all birth keys, so the keys are permuted by an explicit permutation of `SeedKey`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1614
open I01 P594 S03 ST1 P84 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

/-- A crossed side outside of the disk is not on its rim. -/
theorem link_off (h : Outside x x' D D' ρ) {t a'} (ht : ρ (.inl t) a') : (.inl t : Sd x) ∉ rg D := by
  rintro ⟨b, hb⟩
  have hs : P490.Slot D.filling.2 b := by
    by_contra hn
    exact (h.left _).1 ⟨_, ht⟩ ⟨b, hb, hn⟩
  exact hs.uncrossed ((h.located.cross b).2 ⟨t, hb⟩)

theorem link_across (h : Outside x x' D D' ρ) {t t'} (ht : ρ (.inl t) (.inl t')) :
    ρ (.inl (across (representative x.2.1.1.1).1.val 1 t)) (.inl (across (representative x'.2.1.1.1).1.val 1 t')) :=
  h.flip _ _ ht (link_off h ht)

theorem link_seam (h : Outside x x' D D' ρ) {t t'} (ht : ρ (.inl t) (.inl t')) :
    ρ (.inl (seam (representative x.2.1.1.1) t)) (.inl (seam (representative x'.2.1.1.1) t')) := by
  have h1 := h.next _ _ ht
  have h2 := h.next _ _ h1
  have hl := h.link _ _ h1
  rcases P84.next_cases (representative x.2.1.1.1) t with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases P84.next_cases (representative x'.2.1.1.1) t' with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · rwa [a1, b1] at h1
  · rw [a1, b1] at hl
    obtain ⟨_, hh⟩ := hl.1 ⟨_, rfl⟩
    cases hh
  · rw [a1, b1] at hl
    obtain ⟨_, hh⟩ := hl.2 ⟨_, rfl⟩
    cases hh
  · rwa [a1, b1, a2, b2] at h2

/-- Two outer flags on one loop correspond to two flags on one loop. -/
theorem loop_one (h : Outside x x' D D' ρ) {s t s' t'} (hs : ρ (.inl s) (.inl s')) (ht : ρ (.inl t) (.inl t'))
    (he : physicalLoopKey (representative x.2.1.1.1) s = physicalLoopKey (representative x.2.1.1.1) t) :
    physicalLoopKey (representative x'.2.1.1.1) s' = physicalLoopKey (representative x'.2.1.1.1) t' := by
  rw [P659.loopKey_iff] at he ⊢
  obtain ⟨u, hu, hc⟩ := (P804.component_invariant (representative x.2.1.1.1)
    (fun v => ∃ v', ρ (.inl v) (.inl v') ∧ comp (representative x'.2.1.1.1) s' = comp (representative x'.2.1.1.1) v')
    (fun v ⟨v', h1, h2⟩ => ⟨_, link_across h h1, h2.trans (P70.link_component _ v').symm⟩)
    (fun v ⟨v', h1, h2⟩ => ⟨_, link_seam h h1, h2.trans (P70.seam_component _ v').symm⟩) he).1 ⟨s', hs, rfl⟩
  obtain rfl := Sum.inl.inj ((h.one _ _ _ _ hu ht).1 rfl)
  exact hc

/-- One permutation carries the keys of all outer loops. -/
theorem loop_names (h : Outside x x' D D' ρ) : ∃ θ : Equiv.Perm ℕ, ∀ s s', ρ (.inl s) (.inl s') →
    physicalLoopKey (representative x'.2.1.1.1) s' = θ (physicalLoopKey (representative x.2.1.1.1) s) := by
  let A : Set ℕ := {i | ∃ s s', ρ (.inl s) (.inl s') ∧ physicalLoopKey (representative x.2.1.1.1) s = i}
  have hA : A.Finite := (Set.finite_range (physicalLoopKey (representative x.2.1.1.1))).subset
    fun i ⟨s, _, _, hi⟩ => ⟨s, hi⟩
  have : Finite A := hA
  let g : A → ℕ := fun i => physicalLoopKey (representative x'.2.1.1.1) i.2.choose_spec.choose
  obtain ⟨θ, hθ⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : A → ℕ) g Subtype.val_injective (by
    intro i j hij
    have h1 := i.2.choose_spec.choose_spec
    have h2 := j.2.choose_spec.choose_spec
    exact Subtype.ext (h1.2.symm.trans ((loop_one h.symm h1.1 h2.1 hij).trans h2.2)))
  refine ⟨θ, fun s s' hs => ?_⟩
  let i : A := ⟨_, s, s', hs, rfl⟩
  have h1 := i.2.choose_spec.choose_spec
  exact (loop_one h h1.1 hs h1.2).symm.trans (hθ i).symm

/-- The action of a permutation of the side numbers on birth keys. -/
def keyMap (φ : Equiv.Perm ℕ) : List ℕ → List ℕ
  | c :: 0 :: v => if v.Pairwise (· ≤ ·) then c :: 0 :: (v.map φ).mergeSort (· ≤ ·) else c :: 0 :: v
  | L => L

theorem sort_sorted (v : List ℕ) : (v.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
  simpa using List.pairwise_mergeSort' (· ≤ ·) v

theorem sort_congr {v w : List ℕ} (h : v.Perm w) : v.mergeSort (· ≤ ·) = w.mergeSort (· ≤ ·) :=
  ((List.mergeSort_perm v _).trans (h.trans (List.mergeSort_perm w _).symm)).eq_of_pairwise'
    (sort_sorted v) (sort_sorted w)

theorem keyMap_sort (φ : Equiv.Perm ℕ) (c : ℕ) (v : List ℕ) :
    keyMap φ (c :: 0 :: v.mergeSort (· ≤ ·)) = c :: 0 :: (v.map φ).mergeSort (· ≤ ·) := by
  have h1 : keyMap φ (c :: 0 :: v.mergeSort (· ≤ ·)) = c :: 0 :: ((v.mergeSort (· ≤ ·)).map φ).mergeSort (· ≤ ·) :=
    ite_eq_left (sort_sorted v)
  rw [h1, sort_congr ((List.mergeSort_perm v _).map φ)]

theorem keyMap_inv (φ : Equiv.Perm ℕ) (L : List ℕ) : keyMap φ.symm (keyMap φ L) = L := by
  match L with
  | [] => rfl
  | [_] => rfl
  | _ :: (_ + 1) :: _ => rfl
  | c :: 0 :: v =>
    by_cases hv : v.Pairwise (· ≤ ·)
    · have h1 : keyMap φ (c :: 0 :: v) = c :: 0 :: (v.map φ).mergeSort (· ≤ ·) := ite_eq_left hv
      rw [h1, keyMap_sort, List.map_map]
      simp only [Equiv.symm_comp_self, List.map_id]
      rw [(List.mergeSort_perm v _).eq_of_pairwise' (sort_sorted v) hv]
    · have h1 : ∀ ψ, keyMap ψ (c :: 0 :: v) = c :: 0 :: v := fun ψ => ite_eq_right hv
      rw [h1, h1]

def keyPerm (φ : Equiv.Perm ℕ) : Equiv.Perm (List ℕ) :=
  ⟨keyMap φ, keyMap φ.symm, keyMap_inv φ, fun L => by simpa using keyMap_inv φ.symm L⟩

theorem keyPerm_lift {φ : Equiv.Perm ℕ} (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {K K'} (h : KeyLift ρ K K') :
    K' = keyPerm φ K := by
  obtain ⟨c, v, v', -, -, hv, rfl, rfl⟩ := h
  rw [lab_map hφ hv]
  exact (keyMap_sort φ c v).symm

/-- The code of a list, moved. -/
def codePerm (ψ : Equiv.Perm (List ℕ)) : Equiv.Perm ℕ :=
  (Denumerable.eqv (List ℕ)).symm.trans (ψ.trans (Denumerable.eqv (List ℕ)))

theorem codePerm_encode (ψ : Equiv.Perm (List ℕ)) (K : List ℕ) :
    codePerm ψ (Encodable.encode K) = Encodable.encode (ψ K) := by
  change (Denumerable.eqv (List ℕ)) (ψ ((Denumerable.eqv (List ℕ)).symm (Denumerable.eqv (List ℕ) K))) = _
  rw [Equiv.symm_apply_apply]; rfl

def headMap (κ : ℕ → ℕ) : List ℕ → List ℕ
  | [a, i, k] => [κ a, i, k]
  | L => L

theorem headMap_long (κ : ℕ → ℕ) {L : List ℕ} (h : L.length ≠ 3) : headMap κ L = L := by
  match L with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
  | [_, _, _] => exact absurd rfl h

theorem headMap_inv {κ μ : ℕ → ℕ} (h : ∀ a, μ (κ a) = a) (L : List ℕ) : headMap μ (headMap κ L) = L := by
  by_cases hL : L.length = 3
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hL
    simp [headMap, h]
  · rw [headMap_long κ hL, headMap_long μ hL]

/-- The permutation of all keys. -/
def tapeMap (θ : ℕ → ℕ) (ψ : List ℕ → List ℕ) (κ : ℕ → ℕ) (q : SeedKey) : SeedKey :=
  if q.1 = 0 then (q.1,q.2.1,θ q.2.2) else if q.1 = 5 then (q.1,headMap κ q.2.1,q.2.2) else (q.1,ψ q.2.1,q.2.2)

theorem tapeMap_inv {θ θ' : ℕ → ℕ} {ψ ψ' : List ℕ → List ℕ} {κ κ' : ℕ → ℕ} (h1 : ∀ a, θ' (θ a) = a)
    (h2 : ∀ a, ψ' (ψ a) = a) (h3 : ∀ a, κ' (κ a) = a) (q : SeedKey) :
    tapeMap θ' ψ' κ' (tapeMap θ ψ κ q) = q := by
  obtain ⟨q, L, j⟩ := q
  unfold tapeMap
  by_cases h : q = 0
  · simp [h, h1]
  · by_cases h' : q = 5
    · simp [h', headMap_inv h3]
    · simp [h, h', h2]

def tapePerm (θ : Equiv.Perm ℕ) (ψ : Equiv.Perm (List ℕ)) (κ : Equiv.Perm ℕ) : Equiv.Perm SeedKey :=
  ⟨tapeMap θ ψ κ, tapeMap θ.symm ψ.symm κ.symm,
    tapeMap_inv θ.symm_apply_apply ψ.symm_apply_apply κ.symm_apply_apply,
    tapeMap_inv θ.apply_symm_apply ψ.apply_symm_apply κ.apply_symm_apply⟩

/-- Reading the tape at moved keys. -/
def tapeEquiv (e : Equiv.Perm SeedKey) : Seeds ≃ᵐ Seeds where
  toFun u := u ∘ e.symm
  invFun u := u ∘ e
  left_inv u := by funext k; simp
  right_inv u := by funext k; simp
  measurable_toFun := measurable_pi_iff.2 fun k => measurable_pi_apply (e.symm k)
  measurable_invFun := measurable_pi_iff.2 fun k => measurable_pi_apply (e k)

theorem tapeEquiv_apply (e : Equiv.Perm SeedKey) (u : Seeds) {k k' : SeedKey} (h : e k = k') :
    u k = tapeEquiv e u k' := by
  subst h
  exact congrArg u (e.symm_apply_apply k).symm

theorem tapeEquiv_law (e : Equiv.Perm SeedKey) : MeasurePreserving (tapeEquiv e) seedsLaw seedsLaw :=
  ⟨(tapeEquiv e).measurable, P659.seeds_reindex e.symm.injective⟩

theorem Gap3_of : CriticalFK.P1158.Gap3 := by
  intro x x' D D' ρ h
  obtain ⟨θ, hθ⟩ := loop_names h
  obtain ⟨φ, hφ⟩ := h.names
  let e := tapePerm θ (keyPerm φ) (codePerm (keyPerm φ))
  refine ⟨tapeEquiv e, tapeEquiv_law e, fun u => ⟨fun s s' hs => ?_, fun q hq K K' hK j => ?_,
    fun K K' hK i k j => ?_, fun L hL j => ?_⟩⟩
  · refine tapeEquiv_apply e u ?_
    exact congrArg (fun i : ℕ => ((0, [], i) : SeedKey)) (hθ s s' hs).symm
  · refine tapeEquiv_apply e u ?_
    have hK' : K' = keyPerm φ K := keyPerm_lift (x := x) (x' := x') hφ hK
    rw [hK']
    rcases hq with rfl | rfl <;> rfl
  · refine tapeEquiv_apply e u ?_
    have hK' : K' = keyPerm φ K := keyPerm_lift (x := x) (x' := x') hφ hK
    rw [hK', ← codePerm_encode]
    rfl
  · refine tapeEquiv_apply e u ?_
    exact congrArg (fun L : List ℕ => ((5, L, j) : SeedKey)) (headMap_long _ hL)

end CriticalFK.P1614

#print axioms CriticalFK.P1614.Gap3_of
