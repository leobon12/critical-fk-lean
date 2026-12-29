import CriticalFK.P1494Read
import CriticalFK.P580Transfer

/-! P1494: the certificate of a protected separator is the path of a candidate in every completion which carries
the retained flags. -/
noncomputable section
open Set Function Topology Filter MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1494
open ST1 S03 I01 P490 P1742 P1486 P579

section Cert
variable (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2)

/-- The certificate: the names of the darts of the sites, the number of edges, and the sides of the tips. The names
`N0`, `N0 + 1` of the edges occur nowhere else. -/
def cert (S : Set (JSphere J)) (L : List (Site (ST4.size J.index))) (x : Dart (ST4.size J.index) → ℕ) (N0 : ℕ) :
    S20.SeparatorCertificate where
  edges := List.replicate (L.length - 1) (N0, N0 + 1)
  vertices := []
  pairings := []
  pathOrder := L.map fun u => x u.1
  rootSectors := none
  beforeSides := ((List.range (outerCut e r false + 1)).map fun i =>
    decide (tipAt red y J (y.base - (outerCut e r false - i)) ∈ S)).destutter (· ≠ ·)
  afterSides := ((List.range (outerCut e r true + 1)).map fun i => decide (tipAt red y J (y.base + i) ∈ S)).destutter (· ≠ ·)

variable {red e r P y J}

theorem carried_joined {d : ℕ} (z : BalancedCompletion red d) : Coloured.ExactAt red z.joined ∧
    finiteBalancedGeometry red z.1.1.main = Coloured.geometryOf z.joined red 1 z.1.1.main.disk.2 := by
  have hs := z.2.choose_spec
  refine ⟨hs.2.1, ?_⟩
  unfold finiteBalancedGeometry Coloured.drawing
  rw [hs.1]; rfl

theorem moved_of {d : ℕ} {a : Fin d} {z : BalancedCompletion red d} {φ σ N F} (c : H19.Carried red e r P y J a z φ σ N F) :
    Moved red J z.joined (nearY red e r P y J) (farY red e r P y J) φ N F :=
  ⟨c.cont, c.inj, c.closed.1, c.closed.2.1, c.closed.2.2, c.cover, c.near, c.far⟩

theorem slot_base {p : ℕ} {D : S03.Disk p} {J : JoinedDisk p D} (h : Coloured.ExactAt red J) {m : ℕ} (hm : m < 2*p) :
    base h m ⊆ (Coloured.interiorAt red J).slotTrace (m/2) := by
  rw [slot_eq h (by omega)]
  rcases Nat.mod_two_eq_zero_or_one m with h1 | h1
  · exact (show base h m = base h (2*(m/2)) by congr 1; omega) ▸ subset_union_left
  · exact (show base h m = base h (2*(m/2)+1) by congr 1; omega) ▸ subset_union_right

/-- The two rims agree on a window of half slots. -/
theorem window {Γ R S : Set (JSphere J)} (h : Coloured.ExactAt red J) (hp : 0 < y.main.1)
    (q : Sep red J (nearY red e r P y J) (farY red e r P y J) Γ R S)
    {d : ℕ} {a : Fin d} {z : BalancedCompletion red d} {φ σ N F} (h' : Coloured.ExactAt red z.joined) (hp' : 0 < z.1.1.main.1)
    (c : P1494.Carried red e r P y J a z φ σ N F) :
    ∃ a a' n : ℕ, 1 ≤ a ∧ 1 ≤ a' ∧ a + n ≤ 2*y.main.1 ∧ a' + n ≤ 2*z.1.1.main.1 ∧ a % 2 = a' % 2 ∧
      (∀ m < 2*y.main.1, m < a ∨ a + n ≤ m + 1 → base h m ⊆ Ex Γ S) ∧
      (∀ m < 2*z.1.1.main.1, m < a' ∨ a' + n ≤ m + 1 → base h' m ⊆ F) ∧
      ∀ k < n, Place red J (nearY red e r P y J) (farY red e r P y J) φ N F (base h (a+k)) (base h' (a'+k)) := by
  have hfar : farY red e r P y J ⊆ Ex Γ S := q.hull_far 0 (by norm_num)
  by_cases hk : e.kind = .initialWall
  · obtain ⟨lo, lo', len, h1, h2, h3, h4, h5, h6, h7⟩ := c.half hk
    have h3 : lo + len < y.main.1 := h3
    have h4 : lo' + len < z.1.1.main.1 := h4
    refine ⟨2*lo, 2*lo', 2*len+2, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro m hm hmm
      exact (slot_base h hm).trans ((h5 _ (show m/2 < y.main.1 by omega) (by omega)).trans hfar)
    · intro m hm hmm
      exact (slot_base h' hm).trans (h6 _ (show m/2 < z.1.1.main.1 by omega) (by omega))
    · intro k hk
      have h8 := h7 (k/2) (by omega) (decide (k % 2 = 1))
      rw [half_eq h (by omega), half_eq h' (by omega)] at h8
      have e1 : 2*(lo + k/2) + (if decide (k % 2 = 1) = true then 1 else 0) = 2*lo + k := by
        by_cases hb : k % 2 = 1 <;> simp [hb] <;> omega
      have e2 : 2*(lo' + k/2) + (if decide (k % 2 = 1) = true then 1 else 0) = 2*lo' + k := by
        by_cases hb : k % 2 = 1 <;> simp [hb] <;> omega
      rw [e1, e2] at h8
      exact h8
  · refine ⟨1, 1, 0, le_rfl, le_rfl, by omega, by omega, rfl, ?_, ?_, fun k hk => absurd hk (by omega)⟩
    · intro m hm _
      refine Subset.trans ?_ hfar
      have h1 : closure (K red J)ᶜ ⊆ farY red e r P y J := by
        have : (passagePieces red e r P y J).exteriorWithRetainedRim = closure (K red J)ᶜ := by
          simp only [passagePieces, hk, ite_false]
        rw [← this]; exact subset_union_right.trans subset_closure
      refine Subset.trans ?_ h1
      rintro _ ⟨t, -, rfl⟩
      rw [mem_closure_iff_frequently]
      exact ((P84.inclusion_continuous (P1742.mp J).1.val (rf h m)).tendsto t).frequently
        ((freq_ap (red := red) t).mono fun t' ht' => not_cell h (rf_ring h hm) ht')
    · intro m hm _
      exact (slot_base h' hm).trans (c.old.rim hk _ (show m/2 < z.1.1.main.1 by omega))

/-- **The certificate is matched** in a completion. -/
theorem match_of (h : Coloured.ExactAt red J) (hp : 0 < y.main.1) {Γ R S : Set (JSphere J)}
    (q : Sep red J (nearY red e r P y J) (farY red e r P y J) Γ R S) {L : List (Site (ST4.size J.index))} {circ : Bool}
    (L2 : 2 ≤ L.length) (Lc : L.IsChain (Adj (P1742.mp J)))
    (Ln : if circ then L.dropLast.Nodup ∧ L.head? = L.getLast? else L.Nodup) (LT : Tc (P1742.mp J) L = R)
    (Lh : ∀ u ∈ L, half (P1742.mp J) u.1 ⊆ R) (hcirc : circ = true → Γ ⊆ R) (ht : TipEnds red e r P y J)
    {x : Dart (ST4.size J.index) → ℕ} (hx : InjOn x (quietDartsY red e r P y J)) {N0 : ℕ} (hN0 : ∀ d, x d < N0)
    {d : ℕ} {a : Fin d} {z : BalancedCompletion red d} {φ σ N F} (c : P1494.Carried red e r P y J a z φ σ N F) :
    ∃ j, P579.CertificateMatches a (cert red e r y J S L x N0) z e r j := by
  obtain ⟨h', hg⟩ := carried_joined z
  have hp' : 0 < z.1.1.main.1 := by obtain ⟨i, -⟩ := h'.2.2.2.2; have := i.isLt; omega
  have v := moved_of c.old
  have qd : ∀ d, half (P1742.mp J) d ⊆ R → d ∈ quietDartsY red e r P y J := fun d hd => q.quiet_dart h hd
  have cc : Carry (P1742.mp J) (P1742.mp z.joined) φ σ R := ⟨fun d hd => c.old.edge d (qd d hd), fun d hd _ => c.old.flip d (qd d hd),
    fun d d' hd hd' => c.old.dart (qd d hd) (qd d' hd')⟩
  have hH : ∀ w ∈ R, ∃ d, half (P1742.mp J) d ⊆ R ∧ w ∈ half (P1742.mp J) d := by
    intro w hw; rw [← LT] at hw ⊢; exact Tc_half (P1742.mp J) L hw
  have hne : R.Nonempty := by
    obtain ⟨d, hd⟩ := Tc_ne (P1742.mp J) L2; exact ⟨_, LT ▸ hd (V_half _ d)⟩
  obtain ⟨b1, b2, n, w1, w2, w3, w4, w5, w6, w7, w8⟩ := window h hp q h' hp' c
  have hroom := c.old.room
  obtain ⟨o1, o2, o3, o4, -, -, o5⟩ := ht
  set g := finiteBalancedGeometry red z.1.1.main with hgdef
  set b := completionBase a z with hb
  -- a point on each side
  obtain ⟨x0, hx0, hx0'⟩ := c.old.gap (b : ℝ) ⟨by exact_mod_cast Nat.sub_le _ _, by exact_mod_cast Nat.le_add_right _ _⟩
  obtain ⟨y0, hy0, -⟩ := c.old.outer 0 (by omega) (.inl (by omega)) 0 (by constructor <;> norm_num)
  have hx0A : x0 ∈ As red J (nearY red e r P y J) (farY red e r P y J) S φ N := .inl hx0
  have hy0B : y0 ∈ As red J (nearY red e r P y J) (farY red e r P y J) (Ex Γ S) φ F := .inl hy0
  obtain ⟨C, T, e0, l, hP, hfl, hC, hRC, hCK, hCR, hsep⟩ := cut q h h' hp v cc (LT ▸ Tc_closed (P1742.mp J) L)
    (LT ▸ Tc_pre (P1742.mp J) L2 Lc) hH hne w1 w2 w3 w4 w5 w6 w7 w8 hx0A hy0B
  have cov := As_cover q h hp v
  have offC : ∀ w, w ∈ As red J (nearY red e r P y J) (farY red e r P y J) S φ N ∪
      As red J (nearY red e r P y J) (farY red e r P y J) (Ex Γ S) φ F → w ∉ C := by
    intro w hw hwC
    have hwR := hCK ⟨hwC, cov ▸ .inl hw⟩
    exact hw.elim (fun hw => disjoint_left.1 (As_R q h hp v) hw hwR) (fun hw => disjoint_left.1 (Bs_R q h hp v) hw hwR)
  obtain ⟨t1, t2⟩ := cc.list L Lc Lh LT.subset
  have hmap : ∀ l : List (Site (ST4.size J.index)), (∀ u ∈ l, u ∈ L) → l.Nodup → ((l.map (sm σ)).map cdS).Nodup := by
    intro l hl hn
    refine (hn.map_on fun u hu w hw he => ?_).map cdS_inj
    have h1 := cc.inj _ _ (Lh u (hl u hu)) (Lh w (hl w hw)) (congrArg Prod.fst he)
    exact Prod.ext h1 (show (sm σ u).2 = (sm σ w).2 from congrArg Prod.snd he)
  obtain ⟨j, f1, f2, f3, f4, f5⟩ := finish red z.joined z.1.1.main.disk.2 hP hfl hC (offC x0 (.inl hx0A)) ((L.map (sm σ)).map cdS) circ
    (by simpa using L2) (chain_cd _ t1) (by
      split_ifs with hci
      · rw [ite_eq_left hci] at Ln
        refine ⟨?_, by rw [List.head?_map, List.head?_map, List.getLast?_map, List.getLast?_map, Ln.2]⟩
        rw [← List.map_dropLast, ← List.map_dropLast]
        exact hmap _ (fun u hu => List.mem_of_mem_dropLast hu) Ln.1
      · rw [ite_eq_right hci] at Ln
        exact hmap _ (fun _ hu => hu) Ln)
    (by rw [real_cd, t2, LT]; rfl) (subset_union_right.trans cov.subset) hRC hCK (fun hci => hCR (hcirc hci))
  rw [← hg] at f1 f2 f3 f5
  -- the sides
  have hx0C : z.joined.place x0 ∉ z.joined.place '' C := by
    rintro ⟨w, hw, he⟩; exact offC x0 (.inl hx0A) (place_inj _ he ▸ hw)
  have plC : ∀ w, w ∉ C → z.joined.place w ∈ (z.joined.place '' C)ᶜ := by
    rintro w hw ⟨w', hw', he⟩; exact hw (place_inj _ he ▸ hw')
  have sep' : ∀ w ∈ As red J (nearY red e r P y J) (farY red e r P y J) S φ N,
      ∀ w' ∈ As red J (nearY red e r P y J) (farY red e r P y J) (Ex Γ S) φ F,
      z.joined.place w' ∉ connectedComponentIn (z.joined.place '' C)ᶜ (z.joined.place w) := by
    intro w hw w' hw' hoff
    refine hsep w hw w' hw' ?_
    have h4 : Off (plH z.joined.sample '' C) (plH z.joined.sample w) (plH z.joined.sample w') := by
      rw [← place_eq]; exact hoff
    have h5 := F06.off_homeomorph (plH z.joined.sample).symm h4
    simpa only [image_image, Homeomorph.symm_apply_apply, image_id'] using h5
  have inB : ∀ w ∈ As red J (nearY red e r P y J) (farY red e r P y J) (Ex Γ S) φ F, z.joined.place w ∉ (g.candidates j).side := by
    intro w hw; rw [f5]; exact sep' x0 hx0A w hw
  have inA : ∀ w ∈ As red J (nearY red e r P y J) (farY red e r P y J) S φ N, z.joined.place w ∈ (g.candidates j).side := by
    intro w hw; rw [f5]
    by_contra hn
    refine MoT.Pf.S01_M4.not_three sphere_like f4 hx0C (plC y0 (offC y0 (.inr hy0B))) (plC w (offC w (.inl hw)))
      (sep' x0 hx0A y0 hy0B) hn fun hcon => ?_
    refine sep' w hw y0 hy0B ?_
    rw [← connectedComponentIn_eq hcon]
    exact mem_connectedComponentIn (plC y0 (offC y0 (.inr hy0B)))
  have inC : ∀ w ∈ C, z.joined.place w ∉ (g.candidates j).side := by
    intro w hw hn; rw [f5] at hn
    exact connectedComponentIn_subset _ _ hn ⟨w, hw, rfl⟩
  have hAK : ∀ w ∈ K red z.joined, z.joined.place w ∈ (g.candidates j).side →
      w ∈ As red J (nearY red e r P y J) (farY red e r P y J) S φ N := by
    intro w hw hs
    rw [← cov] at hw
    rcases hw with (hw | hw) | hw
    · exact hw
    · exact (inB w hw hs).elim
    · exact (inC w (hRC hw) hs).elim
  have tipside : ∀ (t : JSphere J) (t' : JSphere z.joined), H19.SamePlace red e r P y J z φ N F {t} {t'} →
      decide (z.joined.place t' ∈ (g.candidates j).side) = decide (t ∈ S) := by
    intro t t' hp1
    have h1 := place_iff q v (x := t) (x' := t') hp1
    refine decide_eq_decide.2 ⟨fun hs => h1.1 (hAK t' ?_ hs), fun hs => inA _ (h1.2 hs)⟩
    rcases hp1 with ⟨a1, a2⟩ | ⟨-, a2⟩ | ⟨-, a2⟩
    · rw [image_singleton, singleton_eq_singleton_iff] at a2
      exact a2 ▸ c.old.cell (a1 rfl)
    · exact cov ▸ .inl (.inl (.inl (a2 rfl)))
    · exact cov ▸ .inl (.inr (.inl (a2 rfl)))
  have farS : ∀ t ∈ farY red e r P y J, decide (t ∈ S) = false := fun t ht =>
    decide_eq_false fun hs => disjoint_left.1 Sep.ex_dis hs (q.hull_far 0 (by norm_num) ht)
  have outF : ∀ u : ℕ, u ≤ z.1.1.main.word.length → (u < b - outerCut e r false ∨ b + outerCut e r true ≤ u) →
      decide (g.trajectory u ∈ (g.candidates j).side) = false := by
    intro u hu hu'
    have key : g.trajectory u ∈ z.joined.place '' F := by
      by_cases hlt : u < z.1.1.main.word.length
      · exact c.old.outer u hlt hu' u ⟨le_rfl, by linarith⟩
      · obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
        by_cases hk : b + outerCut e r true ≤ k
        · exact c.old.outer k (by omega) (.inr hk) _ ⟨by push_cast; linarith, by push_cast; linarith⟩
        · exact absurd hroom.2 (by omega)
    obtain ⟨w, hw, he⟩ := key
    rw [← he]; exact decide_eq_false (inB w (.inl hw))
  refine ⟨j, ⟨?_, f1, ?_, ?_, ?_, ?_⟩⟩
  · -- the names
    obtain ⟨d0⟩ : Nonempty (Dart (ST4.size z.joined.index)) := ⟨siteDart _ 0⟩
    let E : ℕ → Dart (ST4.size z.joined.index) := fun k =>
      if hk : ∃ d ∈ quietDartsY red e r P y J, x d = k then σ hk.choose else if k = N0 then d0 else edgeFlip _ d0
    have hE : ∀ d ∈ quietDartsY red e r P y J, E (x d) = σ d := by
      intro d hd
      have hk : ∃ d' ∈ quietDartsY red e r P y J, x d' = x d := ⟨d, hd, rfl⟩
      simp only [E]; rw [dite_eq_left hk, hx hk.choose_spec.1 hd hk.choose_spec.2]
    have hE0 : E N0 = d0 := by
      simp only [E]; rw [dite_eq_right]
      · simp
      rintro ⟨d, -, hd⟩; exact (hN0 d).ne hd
    have hE1 : E (N0+1) = edgeFlip _ d0 := by
      simp only [E]; rw [dite_eq_right, ite_eq_right (by omega)]
      rintro ⟨d, -, hd⟩; have := hN0 d; omega
    refine ⟨E, ⟨?_, by simp [cert], by simp [cert], ?_, by simp [cert]⟩, ?_, ?_⟩
    · have hsup : ∀ k ∈ (cert red e r y J S L x N0).support, ∃ d ∈ quietDartsY red e r P y J, x d = k := by
        intro k hk
        have hk : ∃ u ∈ L, x u.1 = k := by simpa [S20.SeparatorCertificate.support, cert] using hk
        obtain ⟨u, hu, rfl⟩ := hk
        exact ⟨u.1, qd _ (Lh u hu), rfl⟩
      intro k hk k' hk' he
      obtain ⟨d1, hd1, rfl⟩ := hsup k hk
      obtain ⟨d2, hd2, rfl⟩ := hsup k' hk'
      rw [hE d1 hd1, hE d2 hd2] at he
      rw [c.old.dart hd1 hd2 he]
    · intro k hk
      obtain rfl := List.eq_of_mem_replicate (show k ∈ List.replicate _ (N0, N0+1) from hk)
      change edgeFlip _ (E N0) = E (N0+1)
      rw [hE0, hE1]
    · change ((g.candidates j).vertices).length = _
      rw [f2]; simp [cert]
    · intro i k k' hk hk'
      have hk : ((L.map (sm σ)).map cdS)[i]? = some k := f2 ▸ hk
      have hk' : (L.map fun u => x u.1)[i]? = some k' := hk'
      rw [List.getElem?_map, List.getElem?_map] at hk
      rw [List.getElem?_map] at hk'
      cases hLi : L[i]? with
      | none => rw [hLi] at hk; simp at hk
      | some u =>
        rw [hLi] at hk hk'
        obtain rfl : cdS (sm σ u) = k := by simpa using hk
        obtain rfl : x u.1 = k' := by simpa using hk'
        rw [hE _ (qd _ (Lh u (List.mem_of_getElem? hLi)))]
        exact (cd_spec _ _).1
  · change g.trajectory (b : ℝ) ∈ _
    rw [← hx0']; exact inA x0 hx0A
  · -- before
    have e1 : P579.candidateSides a z j false = ((List.range (b + 1)).map
        fun u : ℕ => decide (g.trajectory u ∈ (g.candidates j).side)).destutter (· ≠ ·) := by
      simp only [P579.candidateSides, Bool.false_eq_true, ↓reduceIte]
      exact congrArg _ (P580.cast_list _ fun u : ℝ => decide (g.trajectory u ∈ (g.candidates j).side))
    rw [e1]
    obtain ⟨B, hB⟩ : ∃ B, b = B + outerCut e r false := ⟨b - outerCut e r false, by omega⟩
    have h1 := early_list (f := fun u : ℕ => decide (g.trajectory u ∈ (g.candidates j).side))
      (g := fun i => decide (tipAt red y J (y.base - i) ∈ S)) (B := B) (o := outerCut e r false)
      (fun u hu => outF u (by omega) (.inl (by omega))) (fun i hi => ?_) (farS _ o4)
    · rw [hB]; exact h1
    · obtain ⟨t', ht1, ht2⟩ := c.old.before (outerCut e r false - i) (by omega)
      have h3 : completionBase a z - (outerCut e r false - i) = B + i := by omega
      rw [h3] at ht1
      change decide (g.trajectory ((B + i : ℕ) : ℝ) ∈ _) = _
      rw [ht1]; exact tipside _ _ ht2
  · -- after
    have e1 : P579.candidateSides a z j true = (((List.range (z.1.1.main.word.length + 1)).drop b).map
        fun u : ℕ => decide (g.trajectory u ∈ (g.candidates j).side)).destutter (· ≠ ·) := by
      simp only [P579.candidateSides, ↓reduceIte]
      exact congrArg _ (P580.cast_list _ fun u : ℝ => decide (g.trajectory u ∈ (g.candidates j).side))
    rw [e1]
    refine late_list (g := fun i => decide (tipAt red y J (y.base + i) ∈ S)) hroom.2
      (fun u hu hu' => outF u hu (.inr hu')) (fun i hi => ?_)
    obtain ⟨t', ht1, ht2⟩ := c.old.after i hi
    rw [ht1]; exact tipside _ _ ht2
  · -- no omitted visit
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨hu1, hu2, s, hs, hvis⟩ := Finset.mem_filter.1 hu
    have hu1 := Finset.mem_range.1 hu1
    have key : g.trajectory s ∈ z.joined.place '' (N ∪ F) := by
      by_cases hc : u < b - outerCut e r false ∨ b + outerCut e r true ≤ u
      · exact image_mono subset_union_right (c.old.outer u hu1 hc s hs)
      · refine image_mono subset_union_left (c.old.gap s ⟨?_, ?_⟩)
        · exact (by exact_mod_cast (by omega : b - innerCut e r ≤ u) : ((b - innerCut e r : ℕ) : ℝ) ≤ u).trans hs.1
        · exact hs.2.trans (by exact_mod_cast (by omega : u + 1 ≤ b + innerCut e r))
    obtain ⟨w, hw, he⟩ := key
    have hvis : g.trajectory s ∈ range (g.candidates j).boundary := hvis
    rw [f3, ← he] at hvis
    obtain ⟨w', hw', he'⟩ := hvis
    refine offC w (hw.imp (fun h => .inl h) fun h => .inl h) (place_inj _ he' ▸ hw')

end Cert
end CriticalFK.P1494
