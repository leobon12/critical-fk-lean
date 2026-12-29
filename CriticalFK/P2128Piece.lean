import CriticalFK.P2128Slice
import CriticalFK.P2128Data

/-! P2128: the pieces of a scene as slices of loops (`face_slice`, `central_slice`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 S03 S08 P1856 P2051

section read
variable {S : Scene} {k : ℕ} {p : MosaicPiece S.real.sample}

/-- The flags of the raw block with the corrected order of the central slice. -/
def flagR (S : Scene) (a : Spot) : Option (Fl S) :=
  (((S.piece a.1).bind fun p => (rawSides p)[a.2.1]?).bind crossedFlag).map fun t => if a.2.2 then S03.seam S.map t else t

theorem flag_piece (hp : S.piece k = some p) (n b) : flagR S (k,n,b) = fl (M := S.map) (rawSides p) n b := by
  unfold flagR fl; dsimp only; rw [hp]; rfl
theorem flag_none (hp : S.piece k = none) (n b) : flagR S (k,n,b) = none := by unfold flagR; dsimp only; rw [hp]; rfl

theorem port_piece (hp : S.piece k = some p) (o : Bool) (y : ℕ) : P2051.port S k o y = ((if o then p.outputs else p.inputs)[y]?).getD [] := by
  cases h1 : member S k with
  | none =>
    unfold Scene.piece blockPiece at hp
    unfold member at h1
    rw [h1] at hp; cases hp
  | some i =>
    rw [P2138.piece_of h1] at hp
    unfold P2051.port
    rw [h1, Option.map_some, Option.getD_some]
    unfold chartInterface
    rw [show (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)[((i,o,y) : BoundaryPort).1]? = some p from hp]

theorem no_slot {r} (hr : request S k = some r) (h1 : r.isSweep = false) (h2 : ∀ a t, r ≠ .terminal a t) (y n v) : ¬ P2051.Slot S k y n v := by
  unfold P2051.Slot
  rw [hr]
  cases r with
  | sweep a t u => cases h1
  | terminal a t => exact absurd rfl (h2 a t)
  | _ => exact id

variable {N : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide S.map} {β : Bool} {k₀ : ℕ} {f : Fin N → ℕ}

theorem mem_interface {lo hi : ℕ} {c : Bool} {v n : ℕ} : (v,n) ∈ (panelOf w δ k₀ f).interface lo hi c ↔
    ∃ i, ((List.finRange N).filter fun i => lo ≤ f i ∧ f i < hi ∧ w i = c)[n]? = some i ∧ v = lb (tutteNext S.map (δ i (!w i))) := by
  change (v,n) ∈ (((List.finRange N).filter fun i => lo ≤ f i ∧ f i < hi ∧ w i = c).filterMap (some ∘ fun i => lb (tutteNext S.map (δ i (!w i))))).zipIdx ↔ _
  rw [List.filterMap_eq_map, List.mem_zipIdx_iff_getElem?]
  dsimp only
  rw [List.getElem?_map, Option.map_eq_some_iff]
  exact exists_congr fun i => and_congr_right fun _ => eq_comm

theorem flags_map (H : Loop S.map w δ β) (I : List (Fin N)) : (I.filterMap fun i => crossedFlag (δ i (w i))).map Sum.inl = I.map fun i => δ i (w i) := by
  choose v hv using fun i => H.cross i (w i)
  rw [show (fun i => crossedFlag (δ i (w i))) = some ∘ v from funext fun i => by rw [hv]; rfl, List.filterMap_eq_map, List.map_map]
  exact List.map_congr_left fun i _ => (hv i).symm

/-- The rims of a slice. -/
theorem slice_rims {J : List (Fin N)} {lo hi : ℕ} (hf : ∀ c, (J.filter fun i => w i = c) = (List.finRange N).filter fun i => lo ≤ f i ∧ f i < hi ∧ w i = c)
    (hr : ∀ y, P2051.rim S k y = ([(panelOf w δ k₀ f).interface lo hi true,(panelOf w δ k₀ f).interface lo hi false][y]?).getD []) (y n v : ℕ) :
    (v,n) ∈ P2051.rim S k y ↔ ∃ c : Bool, y = (if c then 0 else 1) ∧ ∃ i, (J.filter fun i => w i = c)[n]? = some i ∧ v = lb (tutteNext S.map (δ i (!w i))) := by
  rw [hr]
  match y with
  | 0 =>
    rw [List.getElem?_cons_zero, Option.getD_some, mem_interface, ← hf]
    exact ⟨fun h => ⟨true, rfl, h⟩, fun ⟨c, h1, h2⟩ => by cases c; · cases h1
                                                          · exact h2⟩
  | 1 =>
    rw [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, mem_interface, ← hf]
    exact ⟨fun h => ⟨false, rfl, h⟩, fun ⟨c, h1, h2⟩ => by cases c; · exact h2
                                                           · cases h1⟩
  | y+2 =>
    refine iff_of_false (by simp) ?_
    rintro ⟨c, h1, -⟩; cases c <;> simp at h1

/-- Bad places of a slice of a monotone panel. -/
theorem cut_few {lo hi : ℕ} (hc : ∀ i j l : Fin N, i ≤ j → j ≤ l → lo ≤ f i ∧ f i < hi → lo ≤ f l ∧ f l < hi → lo ≤ f j ∧ f j < hi) : (Bad (cutOf f lo hi)).encard ≤ 5 := by
  have h := bad_head (I := cutOf f lo hi) (convex_next hc) (fun _ => False) (fun _ _ _ _ h => h.elim) ((cut_sorted lo hi).imp fun h => h.ne)
  have e : (cutOf f lo hi).filter (fun _ => False) ++ (cutOf f lo hi).filter (fun _ => ¬ False) = cutOf f lo hi := by
    rw [List.filter_eq_nil_iff.2 (by simp), List.filter_eq_self.2 (by simp)]; rfl
  rwa [e] at h

theorem head_few {lo hi : ℕ} (hc : ∀ i j l : Fin N, i ≤ j → j ≤ l → lo ≤ f i ∧ f i < hi → lo ≤ f l ∧ f l < hi → lo ≤ f j ∧ f j < hi) (h1 : ∀ i j, w i = true → w j = true → f i = lo → f j = lo → i = j) :
    (Bad (headOf w f lo hi)).encard ≤ 5 :=
  bad_head (I := cutOf f lo hi) (convex_next hc) (fun i => w i = true ∧ f i = lo) (fun i _ j _ h h' => h1 i j h.1 h'.1 h.2 h'.2) ((cut_sorted lo hi).imp fun h => h.ne)
end read

/-! ### The central ring -/
section central
variable {S : Scene} {k : ℕ} {p : MosaicPiece S.real.sample}

theorem central_slice (hF : S.Fit) (hp : S.piece k = some p) {t u} (hr : request S k = some (.central t u)) :
    ∃ (N : ℕ) (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide S.map) (J : List (Fin N)) (R : ℕ), Sliced S (flagR S) k w δ true J R ∧ J.map w = letters false p.outerCount (runsOf p) := by
  have hq : p.request = .central t u := by
    obtain ⟨i, -, -, h⟩ := piece_read hr
    rw [Option.some.inj (hp.symm.trans h)]; rfl
  have hV := piece_valid hF hp
  unfold MosaicPiece.Valid at hV
  rw [hq] at hV
  obtain ⟨-, -, -, -, -, -, -, -, -, hlt, hle⟩ := hV
  obtain ⟨N, w, δ, h1, h2, h3⟩ := central_loop hF.1.2
  have hP : p.panel = panelOf w δ (palmBlue S.real.sample) fun i => cnt w (i.val+1) - 1 := by
    unfold MosaicPiece.panel; rw [hq]; exact h1
  have hone (k) (hk : k < p.outerStop) : One w (fun i => cnt w (i.val+1) - 1) k := one_cnt (by rw [cnt_card, h3]; omega)
  have hm : ∀ i j : Fin N, i ≤ j → cnt w (i.val+1) - 1 ≤ cnt w (j.val+1) - 1 := mono_cnt
  have hrim (y) : P2051.rim S k y = ([p.panel.interface p.outerStart p.outerStop true,p.panel.interface p.outerStart p.outerStop false][y]?).getD [] := by
    unfold P2051.rim MosaicPiece.outputs; rw [hp, Option.map_some, Option.getD_some, hq]
  have hport (y) : P2051.port S k true y = P2051.rim S k y := by
    rw [hrim, port_piece hp]; unfold MosaicPiece.outputs; rw [hq]; rfl
  have hsides : rawSides p = rl w δ (headOf w (fun i => cnt w (i.val+1) - 1) p.outerStart p.outerStop) := by
    have e : rawSides p = headSides p := by unfold rawSides; rw [hq]
    rw [e]
    unfold headSides
    rw [hP]
    refine (flags_map h2 _).trans (congrArg (List.map _) ?_)
    unfold headOf cutOf
    dsimp only [panelOf]
    congr 1
    refine List.filter_congr fun i _ => ?_
    exact decide_not.symm
  have hrims := slice_rims (S := S) (k := k) (δ := δ) (k₀ := palmBlue S.real.sample) (head_filter (w := w) (lo := p.outerStart) (hi := p.outerStop) hm) fun y => by rw [hrim, hP]
  refine ⟨N, w, δ, headOf w (fun i => cnt w (i.val+1) - 1) p.outerStart p.outerStop, 0, ⟨h2, head_nodup, fun n b => by rw [flag_piece hp, hsides], no_slot hr rfl (fun _ _ => nofun), hrims, fun n i hi _ => ?_, ?_⟩, ?_⟩
  · refine ⟨if w i then 0 else 1, ((((headOf w (fun i => cnt w (i.val+1) - 1) p.outerStart p.outerStop).map fun j => decide (w j = w i)).take n).count true), ?_⟩
    rw [hport]
    exact (hrims _ _ _).2 ⟨w i, rfl, i, (filter_place head_nodup hi).2 ⟨by simp, rfl⟩, rfl⟩
  · refine head_few (fun i j l hij hjl hi hl => ?_) fun i j hi hj h4 h5 => ?_
    · have a1 := hm i j hij
      have a2 := hm j l hjl
      exact ⟨hi.1.trans a1, a2.trans_lt hl.2⟩
    · obtain ⟨c, -, -, h6⟩ := hone p.outerStart hlt
      rw [h6 i h4 hi, h6 j h5 hj]
  · rw [head_norm hlt hm fun k hk _ => lead_cnt (.inl (by omega)), norm_runs fun k _ hk => hone k hk]
    unfold runsOf size
    rw [hP]; rfl
end central
end CriticalFK.P2128
#print axioms CriticalFK.P2128.central_slice
