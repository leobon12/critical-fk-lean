import CriticalFK.P2268List
import CriticalFK.P2268Eat
import CriticalFK.P2268See
import CriticalFK.P2268Face
import CriticalFK.P2263
import CriticalFK.P2254
import CriticalFK.P2180All
import CriticalFK.P2180Source
import CriticalFK.P2204Lists

/-! P2268, part 8, one sample. `Cons`: what a passage or terminal reads near its slot 0 of the labels F of a source; `cons_of`: every passage and terminal has it, for passages and rings as sources (`seen_of`). `pair_of`: runs, long arcs, full lists of source and consumer.
`lead_core`: the rule. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2268
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P1680 P2264
open P1648 (Eater rimB rimB_eq)
open P873 (IsCentral)
open P2181 (Hit Last sg)
open P2204 (Arc lastOf num)

section lists
variable {P : ℕ → ℝ} {F : ℕ → List (ℕ × ℕ)} {G : ℕ → ℕ → List (ℕ × ℕ)}

/-- The two lists G 0, G 1 of a consumer near the slot 0; last case: the consumer reads one whole rim. -/
def Cons (P : ℕ → ℝ) (F : ℕ → List (ℕ × ℕ)) (G : ℕ → ℕ → List (ℕ × ℕ)) : Prop :=
  (∀ v < 2, (∀ᶠ j in atTop, ∀ d, ¬ Hit (F j) (G v j) d 0) ∨ Tap P (Sl F (G v)) ∨ Tap P (Sl F (G (1 - v))) ∧ ∀ᶠ j in atTop, ∀ d, Hit (F j) (G v j) d 0 → Hit (F j) (G (1 - v) j) d 0) ∨
    (Tap P (Sl F (G 0)) ∨ ∀ᶠ j in atTop, ∀ d, Hit (F j) (G 0 j) d 0 → d = 0) ∧ ∀ᶠ j in atTop, G 1 j = []

/-- **The rule**, for lists. -/
theorem lead_core (hP : Tendsto P atTop atTop) (C : Cons P F G) (hs : ∀ v < 2, ∀ᶠ j in atTop, (G v j).Pairwise fun a b => a.2 < b.2) {v : ℕ} (hv : v < 2) (H : Pair P F (G v)) {σ : Bool} {k : ℕ}
    (hk : ∀ᶠ j in atTop, k < (transportValues (F j) (G v j) σ).length) (hσ : ∀ᶠ j in atTop, transportReversed (F j) (G v j) = σ)
    {ω δ : ℝ} (hω : Tendsto (fun j => (lastOf (F j) (G v j) σ (num F (G v) σ k j) : ℝ) / P j) atTop (𝓝 ω)) (hδ : Tendsto (fun j => (num F (G v) σ k j : ℝ) / P j) atTop (𝓝 δ))
    (hn : ¬ ∃ α, Arc P F (G v) σ (num F (G v) σ k) α ω) :
    δ = -((sg σ : ℝ) * ω) ∧ ((∃ (τ : Bool) (w : ℕ → ℤ) (r α β : ℝ), Tendsto (fun j => (w j : ℝ) / P j) atTop (𝓝 r) ∧ Arc P F (G (1 - v)) τ w α β ∧ α ≤ ω ∧ ω ≤ β ∧ r + (sg τ : ℝ) * ω = 0) ∨
      ω = 0 ∧ ∀ᶠ j in atTop, G (1 - v) j = []) := by
  have fin := fun T => lead_lists H hP hk hσ hω hn (hs (1 - v) (by omega)) T
  rcases C with C | ⟨C, e⟩
  · rcases C v hv with h | h
    · obtain ⟨y, h1, -⟩ := (branch H hP hk hσ hω).resolve_left hn
      obtain ⟨j, a, b⟩ := (h.and h1).exists
      exact (a _ b.1.1).elim
    · obtain ⟨h1, h2⟩ := fin h
      exact ⟨tendsto_nhds_unique hδ h1, .inl h2⟩
  · obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
    · rcases C with C | C
      · obtain ⟨h1, h2⟩ := fin (.inl C)
        exact ⟨tendsto_nhds_unique hδ h1, .inl h2⟩
      · obtain ⟨y, h1, h2⟩ := (branch H hP hk hσ hω).resolve_left hn
        have y0 : ∀ᶠ j in atTop, y j = 0 := by filter_upwards [C, h1] with j a b; exact a _ b.1.1
        have w0 : ω = 0 := tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (y0.mono fun j hj => by simp [hj]))
        refine ⟨?_, .inr ⟨w0, e⟩⟩
        rw [w0, mul_zero, neg_zero]
        refine tendsto_nhds_unique hδ (tendsto_const_nhds.congr' ?_)
        filter_upwards [y0, h1] with j a b
        rw [← b.2, a]; simp [P2181.val]
    · obtain ⟨j, a, b⟩ := (e.and hk).exists
      have e0 : transportValues (F j) [] σ = [] := by
        unfold transportValues
        rw [List.flatMap_eq_nil_iff.2 fun _ _ => by simp]; rfl
      rw [a, e0] at b
      exact (Nat.not_lt_zero _ b).elim
end lists

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

theorem early_of {t : MosaicTime} (H : First t) : P2256.Early t := by
  rcases H with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> trivial

/-- From `Front` to the lists. -/
theorem cons_front (hP : Tendsto p.scale atTop atTop) {t : MosaicTime} {G : ℕ → ℕ → List (ℕ × ℕ)} (H : Front p ω h m S n t) (al : ∀ k < 2, Alike p.scale (SlotAt p ω h m S n t (sideOf k)) (Sl S (G k)))
    (ze : ∀ k < 2, ∀ k' < 2, ∀ᶠ j in atTop, ∀ d, Hit (S j) (G k j) d 0 → Hit (S j) (G k' j) d 0) : Cons p.scale S G := by
  refine .inl fun v hv => ?_
  rcases H with H | ⟨s, H⟩
  · left
    obtain ⟨δ, h0, h1⟩ := al v hv
    filter_upwards [H, h1, hP.eventually_ge_atTop 0] with j a b c d hd
    have h2 := (b 0 d le_rfl (by push_cast; positivity)).2 ⟨d, 0, rfl, rfl, hd⟩
    unfold SlotAt AtS at h2
    unfold AtS at a
    obtain ⟨z, h3, h4⟩ := h2
    rcases h4 with ⟨-, h4⟩ | ⟨h4, -⟩
    · exact a _ ⟨z, h3, h4⟩
    · omega
  · right
    obtain ⟨k, hk, rfl⟩ : ∃ k < 2, sideOf k = s := by cases s; exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩]
    have T := H.congr hP (al k hk)
    by_cases e : k = v
    · exact .inl (e ▸ T)
    · obtain rfl : k = 1 - v := by omega
      exact .inr ⟨T, ze v hv _ (by omega)⟩

section
variable (Z : Sure p ω h m) (T : P1644.Set3 p ω m) {l : ℕ} {r' : MosaicRequest} (hl : (mosaicRequests h)[l]? = some r') (kl : r'.isSweep = true ∨ ∃ a t, r' = .terminal a t)
include Z T hl kl

/-- **Every consumer**: from what is seen at its first state. -/
theorem cons_of (see : ∀ t', Eater p ω h m l r' t' → First t' → Front p ω h m S r'.address t' ∧ Root p ω S r'.address) :
    Cons p.scale S fun v j => chartInterface (p.finite j ω) (p.scale j) h m (l, false, v) := by
  have E := Z.gen.env
  have hP := Z.gen.scale
  have X : P2256.Gem p ω h m := ⟨Z.gen, T⟩
  rcases kl with kl | ⟨n, t, rfl⟩
  · obtain ⟨n, t, u, rfl⟩ : ∃ n t u, r' = .sweep n t u := by cases r' <;> simp_all [MosaicRequest.isSweep]
    have W : Eater p ω h m l (.sweep n t u) t :=
      { get := hl, cen := (by rintro ⟨_, _, h⟩; cases h), fre := (by rintro a h; cases h), work := ⟨hl, rfl, .inl rfl⟩
        cut := .sweep_first (List.mem_of_getElem? hl), first := .of_forall fun j => rfl
        live := (P1647.sweep_states E hl).mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩ }
    have hf := first_sweep E hl
    exact cons_front (n := n) (t := t) hP (see t W hf).1 (fun k hk => sweep_alike X hl (early_of hf) hk) fun k hk k' hk' => sweep_zero E hl hk hk'
  · have hv := E.set.legal.at hl
    have hc : ¬ IsCentral (.terminal n t) := by rintro ⟨_, _, h⟩; cases h
    have hlv : Live p ω h m n t := live_of E hl hc (hv.mono fun j hj => hj.2.2.1)
    have W : Eater p ω h m l (.terminal n t) t :=
      { get := hl, cen := hc, fre := (by rintro a h; cases h), work := ⟨hl, rfl, .inr (.inr ⟨t, rfl⟩)⟩
        cut := .stop (List.mem_of_getElem? hl), first := .of_forall fun j => rfl, live := hlv }
    obtain ⟨h1, h2⟩ := see t W (first_term E hl)
    rcases term_lists E hl hlv with H | ⟨rfl, -, H⟩
    · exact cons_front (n := n) (t := t) hP h1 (fun k hk => term_alike Z.gen hl H hk) fun k hk k' hk' => term_zero H hk hk'
    · refine .inr ⟨?_, H.mono fun j a => a.2⟩
      have e : ∀ᶠ j in atTop, ∀ c d : ℤ, Rel (rimB (p.finite j ω) n) (S j) c d ↔ Sl S (fun j => chartInterface (p.finite j ω) (p.scale j) h m (l, false, 0)) j c d := by
        filter_upwards [H] with j a c d
        unfold Sl Hit
        dsimp only
        rw [a.1]
        constructor
        · rintro ⟨q, v, e, q1, q2, q3, q4⟩
          exact ⟨e, q, q2, q1, v, q4, List.mem_zipIdx_iff_getElem?.2 q3⟩
        · rintro ⟨e, q, q1, q2, v, q3, q4⟩
          exact ⟨q, v, e, q2, q1, List.mem_zipIdx_iff_getElem?.1 q4, q3⟩
      rcases h2 with h2 | h2
      · exact .inl (h2.congr hP ⟨1, one_pos, e.mono fun j a c d _ _ => a c d⟩)
      · right
        filter_upwards [h2, e] with j a b d hd
        exact_mod_cast a d ((b 0 d).2 ⟨d, 0, rfl, rfl, hd⟩)

variable {i u : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ki : r.isSweep = true ∨ r.isChunk = true) (hu : u < 2)
include hi ki hu

/-- **Source and consumer.** -/
theorem pair_of {v : ℕ} (hv : v < 2) : Pair p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, u)) fun j => chartInterface (p.finite j ω) (p.scale j) h m (l, false, v) := by
  have E := Z.gen.env
  have hj : r'.isJump = false := by rcases kl with kl | ⟨a, t, rfl⟩; exacts [by cases r' <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump], rfl]
  have kl' : (∃ a t u, (mosaicRequests h)[l]? = some (.sweep a t u)) ∨ ∃ a t, (mosaicRequests h)[l]? = some (.terminal a t) := by
    rcases kl with kl | ⟨a, t, rfl⟩
    · cases r' <;> simp_all [MosaicRequest.isSweep]
    · exact .inr ⟨a, t, hl⟩
  have so := fun j => P2181.eaten_sorted (m := m) (x := p.finite j ω) (P := p.scale j) hl hj v
  rcases ki with ki | ki
  · obtain ⟨n, a, b, rfl⟩ : ∃ n a b, r = .sweep n a b := by cases r <;> simp_all [MosaicRequest.isSweep]
    obtain ⟨K, C, ht, σ, hσ, h1, h2⟩ := P2180.all_runny E hi hu l v
    obtain ⟨L, hL⟩ := P2180.source_full E.set hi hu
    refine ⟨⟨K, C, ht, σ, hσ, .of_forall hL.1, h1, h2⟩, P2204.full_conv hL, P2254.all_long Z.gen hi hu hv kl', .of_forall so, ?_⟩
    rcases source_eq (m := m) hi u with ⟨s0, hs⟩ | hs
    · simp only [hs]
      filter_upwards [sweep_states E hi] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
      rw [newLabels_eq h3 h4]
      exact (P1647.one_side (valid_state h1 h2 h4).2.1 s0).filter _
    · simp only [hs]; exact .of_forall fun j v d d' h => by cases h
  · have rest : P2181.Full p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, u)) ∧ ∀ᶠ j in atTop, One (chartInterface (p.finite j ω) (p.scale j) h m (i, true, u)) := by
      cases r with
      | central a b => exact ⟨(P2181.slice_full E Z.ring.slice hi (.inl ⟨a, b, rfl⟩) hu).1, P2181.slice_one E hi (.inl ⟨a, b, rfl⟩) hu⟩
      | chunk n ε a b => exact ⟨(P2181.slice_full E Z.ring.slice hi (.inr ⟨n, ε, a, b, rfl⟩) hu).1, P2181.slice_one E hi (.inr ⟨n, ε, a, b, rfl⟩) hu⟩
      | face a κ => exact ⟨face_full Z hi hu, face_one Z hi hu⟩
      | _ => simp [MosaicRequest.isChunk] at ki
    exact ⟨P2181.slice_runs E hi ki hu l v, rest.1, P2263.slice_long ⟨Z.gen, Z.ring⟩ hi ki hu hv kl', .of_forall so, rest.2⟩

/-- **What a consumer sees of a source.** -/
theorem source_cons : Cons p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, u)) fun v j => chartInterface (p.finite j ω) (p.scale j) h m (l, false, v) := by
  have E := Z.gen.env
  have one := (pair_of Z T hl kl hi ki hu (v := 0) (by omega)).uniq
  refine cons_of Z T hl kl fun t' W hf => ?_
  rcases ki with ki | ki
  · obtain ⟨n, a, b, rfl⟩ : ∃ n a b, r = .sweep n a b := by cases r <;> simp_all [MosaicRequest.isSweep]
    rcases source_eq (m := m) hi u with ⟨s0, hs⟩ | hs
    · simp only [hs] at one ⊢
      have hb := last_plain E hi
      exact ⟨pass_front Z W hf hi hb s0 one, pass_root Z W hi hb s0 one⟩
    · simp only [hs]
      exact ⟨.inl (.of_forall fun j d ⟨z, _, d', _, h⟩ => by cases h), root_none (.of_forall fun j k d ⟨_, _, _, _, _, _, h⟩ => by cases h)⟩
  · exact ⟨slice_front Z W hf hi ki hu one, slice_root Z W hi ki hu one⟩
end

end CriticalFK.P2268
#print axioms CriticalFK.P2268.lead_core
#print axioms CriticalFK.P2268.pair_of
#print axioms CriticalFK.P2268.source_cons
