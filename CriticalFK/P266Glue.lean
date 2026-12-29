import CriticalFK.P266Fold
import CriticalFK.F01Fibers

/-! P266: triangles with sides glued in pairs form a sphere if the surface is connected and has
Euler characteristic two. First a polygon is made of the triangles, along a tree; then it is folded. -/
noncomputable section
open Set Topology Metric Relation
namespace CriticalFK.P266
open F01 (Triangle Interval edge corner reverseParam sideReparam SidePairing)

variable {n : ℕ} (P : SidePairing n)

/-- The triangles `A` are glued to one `m`-gon by the maps `f`; its sides are `σ`. -/
structure Stage (A : Finset (Fin n)) (m : ℕ) (f : Fin n → Triangle → Dsk) (σ : ZMod m → Fin n × Fin 3) : Prop where
  cont : ∀ i ∈ A, Continuous (f i)
  surj : ∀ z, ∃ i ∈ A, ∃ q, f i q = z
  fib : ∀ i ∈ A, ∀ i' ∈ A, ∀ q q', f i q = f i' q' → P.face i q = P.face i' q'
  inj : Function.Injective σ
  mem : ∀ j, (σ j).1 ∈ A
  val : ∀ j (t : Interval), f (σ j).1 (edge (σ j).2 t) = sd m j t
  glued : ∀ s : Fin n × Fin 3, s.1 ∈ A → s ∉ range σ → (P.pair s).1 ∈ A ∧ P.pair s ∉ range σ ∧
    ∀ t, f s.1 (edge s.2 t) = f (P.pair s).1 (edge (P.pair s).2 (reverseParam t))
  crnr : ∀ i ∈ A, ∀ c, ∃ j, f i (corner c) = sd m j 0

def suc (j : ZMod 3) : Fin 3 := (show Fin 3 from j) + 1

theorem stage_first (i₀ : Fin n) : ∃ f σ, Stage P {i₀} 3 f σ := by
  obtain ⟨T, hT⟩ := exists_triangle_disc
  have val : ∀ (j : ZMod 3) (t : Interval), T.symm (edge (suc j) t) = sd 3 j t := by
    intro j t
    rw [Homeomorph.symm_apply_eq]
    obtain ⟨h1, h2, h3⟩ := hT t
    have h4 : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    rcases h4 with rfl | rfl | rfl
    · change edge 1 t = T (bd (((0 : ℕ) + (t : ℝ)) / (3 : ℕ))); rw [← h1]; norm_num
    · change edge 2 t = T (bd (((1 : ℕ) + (t : ℝ)) / (3 : ℕ))); rw [← h2]; norm_num
    · change edge 0 t = T (bd (((2 : ℕ) + (t : ℝ)) / (3 : ℕ))); rw [← h3]; norm_num
  have onto : ∀ c : Fin 3, ∃ j : ZMod 3, suc j = c := by decide
  refine ⟨fun _ => T.symm, fun j => (i₀, suc j), ?_⟩
  refine ⟨fun _ _ => T.symm.continuous, fun z => ⟨i₀, Finset.mem_singleton_self _, T z, T.symm_apply_apply z⟩,
    ?_, ?_, fun _ => Finset.mem_singleton_self _, val, ?_, ?_⟩
  · intro i hi i' hi' q q' h
    rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hi', T.symm.injective h]
  · intro j j' h
    have sinj : ∀ j j' : ZMod 3, suc j = suc j' → j = j' := by decide
    exact sinj j j' (Prod.mk.inj h).2
  · rintro ⟨i, c⟩ hi hs
    obtain ⟨j, hj⟩ := onto c
    exact (hs ⟨j, Prod.ext (Finset.mem_singleton.mp hi).symm hj⟩).elim
  · intro i _ c
    obtain ⟨j, hj⟩ := onto c
    exact ⟨j, by rw [← hj, ← F01.edge_zero, val]⟩

variable {P}

theorem Stage.turned {A : Finset (Fin n)} {m : ℕ} [NeZero m] {f σ} (h : Stage P A m f σ) (c : ZMod m) :
    ∃ f', Stage P A m f' (fun x => σ (c + x)) := by
  have hr : range (fun x => σ (c + x)) = range σ := by
    ext s; constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x - c, by simp only; rw [add_sub_cancel]⟩
  let T := turn ((-c).val / m)
  have hT : ∀ (j : ZMod m) (t : ℝ), T (sd m j t) = sd m (-c + j) t := fun j t => turn_sd (-c) j t
  refine ⟨fun i q => T (f i q), ⟨fun i hi => T.continuous.comp (h.cont i hi), ?_, ?_, ?_, fun j => h.mem _, ?_, ?_, ?_⟩⟩
  · intro z
    obtain ⟨i, hi, q, hq⟩ := h.surj (T.symm z)
    exact ⟨i, hi, q, by rw [hq, T.apply_symm_apply]⟩
  · intro i hi i' hi' q q' hq; exact h.fib i hi i' hi' q q' (T.injective hq)
  · intro x y hxy; exact add_left_cancel (h.inj hxy)
  · intro j t; rw [h.val, hT, neg_add_cancel_left]
  · intro s hs hs'
    rw [hr] at hs' ⊢
    obtain ⟨h1, h2, h3⟩ := h.glued s hs hs'
    exact ⟨h1, h2, fun t => congrArg T (h3 t)⟩
  · intro i hi c'
    obtain ⟨j, hj⟩ := h.crnr i hi c'
    exact ⟨-c + j, by rw [hj, hT]⟩

theorem Stage.next {A : Finset (Fin n)} {q : ℕ} {f σ} (h : Stage P A (q + 2) f σ)
    {s : Fin n × Fin 3} (hs : s.1 ∈ A) (hs' : (P.pair s).1 ∉ A) :
    ∃ f' σ', Stage P (insert (P.pair s).1 A) (q + 3) f' σ' := by
  classical
  -- `s` is a side of the polygon; turn it to the last place
  have h0 : s ∈ range σ := by
    by_contra hn; exact hs' (h.glued s hs hn).1
  obtain ⟨j₀, hj₀⟩ := h0
  obtain ⟨f, h⟩ := h.turned (j₀ + 1)
  have hz : ((q + 1 : ℕ) : ZMod (q + 2)) = -1 := by
    have : (((q + 1 : ℕ) + 1 : ℕ) : ZMod (q + 2)) = 0 := ZMod.natCast_self (q + 2)
    rw [Nat.cast_add, Nat.cast_one] at this
    exact eq_neg_of_add_eq_zero_left this
  have hlast : (fun x => σ (j₀ + 1 + x)) ((q + 1 : ℕ) : ZMod (q + 2)) = s := by
    simp only; rw [hz, add_neg_cancel_right, hj₀]
  revert h hlast
  generalize (fun x => σ (j₀ + 1 + x)) = σ
  intro h hlast
  clear hj₀
  set i' := (P.pair s).1 with hi'
  set k := (P.pair s).2 with hk
  have hpair : P.pair s = (i', k) := rfl
  have hpair' : P.pair (i', k) = s := by rw [← hpair, P.involutive]
  have hp : (0 : ℝ) < q + 1 := by positivity
  obtain ⟨u, v, uc, vc, ui, vi, cov, u1, uv, uv'⟩ := exists_merge hp
  have c2 : ((q + 2 : ℕ) : ℝ) = (q : ℝ) + 1 + 1 := by push_cast; ring
  have c3 : ((q + 3 : ℕ) : ℝ) = (q : ℝ) + 1 + 2 := by push_cast; ring
  have valq1 : ((q + 1 : ℕ) : ZMod (q + 2)).val = q + 1 := ZMod.val_natCast_of_lt (by omega)
  have lastsd : ∀ t : ℝ, sd (q + 2) ((q + 1 : ℕ) : ZMod (q + 2)) t = bd (((q : ℝ) + 1 + t) / (q + 1 + 1)) := by
    intro t; unfold sd; rw [valq1, c2]; push_cast; rfl
  have fs : ∀ t : Interval, f s.1 (edge s.2 t) = bd (((q : ℝ) + 1 + t) / (q + 1 + 1)) := by
    intro t; rw [← lastsd, ← h.val, hlast]
  let f' : Fin n → Triangle → Dsk := fun i => if i = i' then v ∘ sideReparam k else u ∘ f i
  have fA : ∀ i ∈ A, f' i = u ∘ f i := fun i hi =>
    ite_eq_right (show ¬ i = i' from fun he => hs' (by rw [he] at hi; exact hi))
  have fN : f' i' = v ∘ sideReparam k := ite_eq_left rfl
  let σ' : ZMod (q + 3) → Fin n × Fin 3 := fun x =>
    if x.val < q + 1 then σ (x.val : ZMod (q + 2)) else if x.val = q + 1 then (i', k + 1) else (i', k + 2)
  have σ1 : ∀ x : ZMod (q + 3), x.val < q + 1 → σ' x = σ (x.val : ZMod (q + 2)) := fun x hx => ite_eq_left hx
  have σ2 : ∀ x : ZMod (q + 3), x.val = q + 1 → σ' x = (i', k + 1) := fun x hx => by
    simp only [σ', hx, lt_irrefl, ite_false, ite_true]
  have σ3 : ∀ x : ZMod (q + 3), x.val = q + 2 → σ' x = (i', k + 2) := fun x hx => by
    have h1 : ¬ (q + 2 < q + 1) := by omega
    have h2 : ¬ (q + 2 = q + 1) := by omega
    simp only [σ', hx, h1, h2, ite_false]
  have tri : ∀ x : ZMod (q + 3), x.val < q + 1 ∨ x.val = q + 1 ∨ x.val = q + 2 := by
    intro x; have := ZMod.val_lt x; omega
  have k3 : ∀ c : Fin 3, c = k ∨ c = k + 1 ∨ c = k + 2 :=
    (by decide : ∀ k c : Fin 3, c = k ∨ c = k + 1 ∨ c = k + 2) k
  have kne : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 :=
    (by decide : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2) k
  have old_side : ∀ x : ZMod (q + 3), x.val < q + 1 →
      ((x.val : ZMod (q + 2)).val = x.val ∧ (x.val : ZMod (q + 2)) ≠ ((q + 1 : ℕ) : ZMod (q + 2))) := by
    intro x hx
    have h1 : (x.val : ZMod (q + 2)).val = x.val := ZMod.val_natCast_of_lt (by omega)
    refine ⟨h1, fun he => ?_⟩
    have := congrArg ZMod.val he
    rw [h1, valq1] at this; omega
  have range_old : ∀ s0 : Fin n × Fin 3, s0.1 ∈ A → s0 ∈ range σ' → s0 ∈ range σ ∧ s0 ≠ s := by
    rintro _ h1 ⟨x, rfl⟩
    rcases tri x with hx | hx | hx
    · rw [σ1 x hx]
      refine ⟨⟨_, rfl⟩, fun he => (old_side x hx).2 (h.inj (he.trans hlast.symm))⟩
    · rw [σ2 x hx] at h1; exact (hs' h1).elim
    · rw [σ3 x hx] at h1; exact (hs' h1).elim
  have range_new : (i', k) ∉ range σ' := by
    rintro ⟨x, hx'⟩
    rcases tri x with hx | hx | hx
    · rw [σ1 x hx] at hx'; exact hs' (by have := h.mem (x.val : ZMod (q + 2)); rwa [hx'] at this)
    · rw [σ2 x hx] at hx'; exact kne.1 (Prod.mk.inj hx').2
    · rw [σ3 x hx] at hx'; exact kne.2.1 (Prod.mk.inj hx').2
  have glue_eq : ∀ t : Interval, f' s.1 (edge s.2 t) = f' i' (edge k (reverseParam t)) := by
    intro t
    rw [fA s.1 hs, fN, Function.comp_apply, Function.comp_apply, fs, (sideReparam_next k _).1]
    have := (uv (reverseParam t)).2.2
    rw [← this]; congr 3; change (q : ℝ) + 1 + t = q + 1 + (1 - (1 - t)); ring
  refine ⟨f', σ', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [fN]; exact vc.comp (sideReparam k).continuous
    · rw [fA i hi]; exact uc.comp (h.cont i hi)
  · intro z
    rcases cov z with ⟨y, rfl⟩ | ⟨r, rfl⟩
    · obtain ⟨i, hi, r, rfl⟩ := h.surj y
      exact ⟨i, Finset.mem_insert_of_mem hi, r, by rw [fA i hi]; rfl⟩
    · refine ⟨i', Finset.mem_insert_self _ _, (sideReparam k).symm r, ?_⟩
      rw [fN, Function.comp_apply, Homeomorph.apply_symm_apply]
  · have mixed : ∀ i ∈ A, ∀ r r', f' i r = f' i' r' → P.face i r = P.face i' r' := by
      intro i hi r r' hrr
      rw [fA i hi, fN] at hrr
      obtain ⟨t, h1, h2⟩ := uv' _ _ hrr
      have h3 : r' = edge k t := (sideReparam k).injective (h2.trans (sideReparam_next k t).1.symm)
      have h4 := fs (reverseParam t)
      have h5 := h.fib i hi s.1 hs r (edge s.2 (reverseParam t)) (h1.trans h4.symm)
      rw [h5, h3, P.paired_edges_eq s, hpair, F01.reverseParam_involutive]
    intro i hi j hj r r' hrr
    rcases Finset.mem_insert.mp hi with h1 | h1 <;> rcases Finset.mem_insert.mp hj with h2 | h2
    · subst h1; rw [h2] at hrr ⊢
      rw [fN] at hrr
      rw [(sideReparam k).injective (vi hrr)]
    · subst h1; exact (mixed j h2 r' r hrr.symm).symm
    · subst h2; exact mixed i h1 r r' hrr
    · rw [fA i h1, fA j h2] at hrr
      exact h.fib i h1 j h2 r r' (ui hrr)
  · intro x y hxy
    apply ZMod.val_injective
    rcases tri x with hx | hx | hx <;> rcases tri y with hy | hy | hy
    · rw [σ1 x hx, σ1 y hy] at hxy
      have := congrArg ZMod.val (h.inj hxy)
      rwa [(old_side x hx).1, (old_side y hy).1] at this
    · rw [σ1 x hx, σ2 y hy] at hxy
      exact (hs' (by have := h.mem (x.val : ZMod (q + 2)); rwa [hxy] at this)).elim
    · rw [σ1 x hx, σ3 y hy] at hxy
      exact (hs' (by have := h.mem (x.val : ZMod (q + 2)); rwa [hxy] at this)).elim
    · rw [σ2 x hx, σ1 y hy] at hxy
      exact (hs' (by have := h.mem (y.val : ZMod (q + 2)); rwa [← hxy] at this)).elim
    · rw [hx, hy]
    · rw [σ2 x hx, σ3 y hy] at hxy; exact (kne.2.2 (Prod.mk.inj hxy).2).elim
    · rw [σ3 x hx, σ1 y hy] at hxy
      exact (hs' (by have := h.mem (y.val : ZMod (q + 2)); rwa [← hxy] at this)).elim
    · rw [σ3 x hx, σ2 y hy] at hxy; exact (kne.2.2 (Prod.mk.inj hxy).2.symm).elim
    · rw [hx, hy]
  · intro x
    rcases tri x with hx | hx | hx
    · rw [σ1 x hx]; exact Finset.mem_insert_of_mem (h.mem _)
    · rw [σ2 x hx]; exact Finset.mem_insert_self _ _
    · rw [σ3 x hx]; exact Finset.mem_insert_self _ _
  · intro x t
    rcases tri x with hx | hx | hx
    · rw [σ1 x hx, fA _ (h.mem _), Function.comp_apply, h.val]
      unfold sd
      rw [(old_side x hx).1, c2, c3]
      have h1 : ((x.val + 1 : ℕ) : ℝ) ≤ (q + 1 : ℕ) := by exact_mod_cast hx
      push_cast at h1
      exact u1 _ ⟨by have := t.2.1; positivity, by linarith [t.2.2]⟩
    · rw [σ2 x hx]
      change f' i' (edge (k + 1) t) = _
      rw [fN, Function.comp_apply, (sideReparam_next k t).2.1, (uv t).1]
      unfold sd; rw [hx, c3]; push_cast; rfl
    · rw [σ3 x hx]
      change f' i' (edge (k + 2) t) = _
      rw [fN, Function.comp_apply, (sideReparam_next k t).2.2, (uv t).2.1]
      unfold sd; rw [hx, c3]; congr 2; push_cast; ring
  · intro s0 h1 h2
    rcases Finset.mem_insert.mp h1 with h1 | h1
    · have h3 : s0 = (i', k) := by
        obtain ⟨a, c⟩ := s0
        change a = i' at h1; subst h1
        rcases k3 c with rfl | rfl | rfl
        · rfl
        · exact (h2 ⟨((q + 1 : ℕ) : ZMod (q + 3)), σ2 _ (ZMod.val_natCast_of_lt (by omega))⟩).elim
        · exact (h2 ⟨((q + 2 : ℕ) : ZMod (q + 3)), σ3 _ (ZMod.val_natCast_of_lt (by omega))⟩).elim
      rw [h3, hpair']
      refine ⟨Finset.mem_insert_of_mem hs, fun h4 => (range_old s hs h4).2 rfl, fun t => ?_⟩
      rw [glue_eq, F01.reverseParam_involutive]
    · by_cases h3 : s0 ∈ range σ
      · obtain ⟨y, hy⟩ := h3
        have hylt := ZMod.val_lt y
        have h4 : y = ((q + 1 : ℕ) : ZMod (q + 2)) := by
          by_contra hne
          have h5 : y.val < q + 1 := by
            rcases Nat.lt_or_ge y.val (q + 1) with h5 | h5
            · exact h5
            · exact (hne (ZMod.val_injective _ (by rw [valq1]; omega))).elim
          have h6 : ((y.val : ℕ) : ZMod (q + 3)).val = y.val := ZMod.val_natCast_of_lt (by omega)
          refine h2 ⟨((y.val : ℕ) : ZMod (q + 3)), ?_⟩
          rw [σ1 _ (by rw [h6]; exact h5), h6, ZMod.natCast_zmod_val, hy]
        have h5 : s0 = s := by rw [← hy, h4, hlast]
        rw [h5, hpair]
        exact ⟨Finset.mem_insert_self _ _, range_new, glue_eq⟩
      · obtain ⟨h4, h5, h6⟩ := h.glued s0 h1 h3
        refine ⟨Finset.mem_insert_of_mem h4, fun h7 => h5 (range_old _ h4 h7).1, fun t => ?_⟩
        rw [fA _ h1, fA _ h4, Function.comp_apply, Function.comp_apply, h6]
  · intro i hi c
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have h0 : (⟨0, by norm_num⟩ : Interval).val = 0 := rfl
      rw [fN, Function.comp_apply]
      rcases k3 c with rfl | rfl | rfl
      · refine ⟨0, ?_⟩
        rw [← F01.edge_zero, (sideReparam_next _ _).1, F01.edge_zero]
        have h1 := (uv ⟨1, by norm_num⟩).2.1
        rw [F01.edge_one] at h1
        refine h1.trans ?_
        unfold sd
        rw [ZMod.val_zero, bd_eq_iff]
        exact ⟨1, by push_cast; field_simp; ring⟩
      · refine ⟨((q + 1 : ℕ) : ZMod (q + 3)), ?_⟩
        rw [← F01.edge_zero, (sideReparam_next _ _).2.1, (uv _).1]
        unfold sd
        rw [ZMod.val_natCast_of_lt (by omega), c3]; push_cast; rfl
      · refine ⟨((q + 2 : ℕ) : ZMod (q + 3)), ?_⟩
        rw [← F01.edge_zero, (sideReparam_next _ _).2.2, (uv _).2.1]
        unfold sd
        rw [ZMod.val_natCast_of_lt (by omega), c3]; congr 2; push_cast; ring
    · obtain ⟨j, hj⟩ := h.crnr i hi c
      have hjl := ZMod.val_lt j
      refine ⟨((j.val : ℕ) : ZMod (q + 3)), ?_⟩
      rw [fA i hi, Function.comp_apply, hj]
      unfold sd
      rw [ZMod.val_natCast_of_lt (by omega), c2, c3]
      have h1 : ((j.val : ℕ) : ℝ) ≤ (q + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_iff.mp hjl
      push_cast at h1
      exact u1 _ ⟨by positivity, by linarith⟩

/-- The surface is connected: no proper nonempty set of triangles is closed under the pairing. -/
def Linked (P : SidePairing n) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → ∃ s : Fin n × Fin 3, s.1 ∈ A ∧ (P.pair s).1 ∉ A

theorem exists_full_stage (h0 : 0 < n) (hc : Linked P) :
    ∃ f σ, Stage P Finset.univ (n + 2) f σ := by
  classical
  have key : ∀ q, q < n → ∃ A : Finset (Fin n), A.card = q + 1 ∧ ∃ f σ, Stage P A (q + 1 + 2) f σ := by
    intro q
    induction q with
    | zero =>
      intro _
      obtain ⟨f, σ, h⟩ := stage_first P ⟨0, h0⟩
      exact ⟨_, Finset.card_singleton _, f, σ, h⟩
    | succ q ih =>
      intro hq
      obtain ⟨A, hA, f, σ, h⟩ := ih (by omega)
      obtain ⟨s, hs, hs'⟩ := hc A (Finset.card_pos.mp (by omega)) (by
        rintro rfl; rw [Finset.card_univ, Fintype.card_fin] at hA; omega)
      obtain ⟨f', σ', h'⟩ := h.next (q := q + 1) hs hs'
      exact ⟨_, by rw [Finset.card_insert_of_notMem hs', hA], f', σ', h'⟩
  obtain ⟨A, hA, f, σ, h⟩ := key (n - 1) (by omega)
  have h1 : A = Finset.univ := Finset.eq_univ_of_card _ (by rw [hA, Fintype.card_fin]; omega)
  have h2 : n - 1 + 1 = n := by omega
  subst h1
  revert f σ h
  rw [h2]
  exact fun f σ h => ⟨f, σ, h⟩

/-- A connected surface with Euler characteristic two, made of triangles, is a sphere:
`V - 3n/2 + n = 2`. -/
theorem sphere_of_euler (h0 : 0 < n) (hc : Linked P) (hV : 2 * P.vertices.ncard = n + 4) :
    Nonempty (P.Space ≃ₜ OnePoint ℂ) := by
  obtain ⟨f, σ, h⟩ := exists_full_stage h0 hc
  have un : ∀ i : Fin n, i ∈ Finset.univ := Finset.mem_univ
  have pr : ∀ j, ∃ j', P.pair (σ j) = σ j' := by
    intro j
    by_contra hn
    have h1 : P.pair (σ j) ∉ range σ := fun ⟨j', hj'⟩ => hn ⟨j', hj'.symm⟩
    exact (h.glued _ (un _) h1).2.1 (by rw [P.involutive]; exact ⟨j, rfl⟩)
  choose τ hτ using pr
  have τi : Function.Involutive τ := fun j => h.inj (by rw [← hτ, ← hτ, P.involutive])
  have τf : ∀ j, τ j ≠ j := fun j hj => P.no_fixed (σ j) (by rw [hτ, hj])
  let Φ : Fin n × Triangle → Dsk := fun x => f x.1 x.2
  have Φc : Continuous Φ := continuous_prod_of_discrete_left.mpr fun i => h.cont i (un i)
  have Φs : Function.Surjective Φ := fun z => by
    obtain ⟨i, -, q, hq⟩ := h.surj z; exact ⟨(i, q), hq⟩
  have desc : ∀ x y, EqvGen P.Rel x y ↔ EqvGen (PR (n + 2) τ) (Φ x) (Φ y) := by
    apply descend Φs
    · rintro _ _ ⟨s, t, rfl, rfl⟩
      by_cases hs : s ∈ range σ
      · obtain ⟨j, rfl⟩ := hs
        refine .rel _ _ ⟨j, t, h.val j t, ?_⟩
        rw [hτ]; exact h.val _ _
      · change EqvGen _ (f s.1 (edge s.2 t)) (f (P.pair s).1 (edge (P.pair s).2 (reverseParam t)))
        rw [(h.glued s (un _) hs).2.2 t]; exact .refl _
    · intro x y hxy
      exact Quotient.exact (h.fib x.1 (un _) y.1 (un _) x.2 y.2 hxy)
    · rintro _ _ ⟨j, t, rfl, rfl⟩
      refine ⟨((σ j).1, edge (σ j).2 t), ((σ (τ j)).1, edge (σ (τ j)).2 (reverseParam t)), h.val _ _, h.val _ _, ?_⟩
      exact .rel _ _ ⟨σ j, t, rfl, by rw [hτ]⟩
  let C : Set (Fin n × Triangle) := range fun s : Fin n × Fin 3 => (s.1, corner s.2)
  have hC : classes P.Rel C = P.vertices := by
    unfold classes; rw [← range_comp]; rfl
  have hΦ : Φ '' C = crn (n + 2) := by
    ext z
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      obtain ⟨j, hj⟩ := h.crnr s.1 (un _) s.2
      exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨_, ⟨σ j, rfl⟩, ?_⟩
      change f (σ j).1 (corner (σ j).2) = _
      rw [← F01.edge_zero, h.val]
  have hcount : (classes (PR (n + 2) τ) (crn (n + 2))).ncard = P.vertices.ncard := by
    have h1 := classes_ncard desc C
    rw [hΦ] at h1
    exact h1.symm.trans (congrArg ncard hC)
  obtain ⟨G, G1, G2, G3⟩ := polygon_closes (n + 2) τ τi τf (by omega)
  have fibers : ∀ x y, G (Φ x) = G (Φ y) ↔ EqvGen P.Rel x y := fun x y => (G3 _ _).trans (desc x y).symm
  let g : P.Space → OnePoint ℂ := Quotient.lift (G ∘ Φ) fun x y hxy => (fibers x y).mpr hxy
  have gc : Continuous g := (G1.comp Φc).quotient_lift _
  have gb : Function.Bijective g := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
      exact Quotient.sound ((fibers x y).mp hxy)
    · intro z
      obtain ⟨x, hx⟩ := (G2.comp Φs) z
      exact ⟨Quotient.mk _ x, hx⟩
  exact ⟨(show Continuous (Equiv.ofBijective g gb) from gc).homeoOfEquivCompactToT2⟩

#print axioms sphere_of_euler
end CriticalFK.P266
