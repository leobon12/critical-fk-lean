import CriticalFK.P2008Rest
import CriticalFK.P2043Labels

/-! P2008, part 3: **the rims of one pair** (`rims_pair`): `P1553.Rims` for two explorations, from arrivals, jumps and readouts (`Arrivals`, `Jumps`, `Readouts`) and `Spots`, `Typ` for the single
explorations. A target i on the rim of the branch (n,j) at the time u: its own branch (n,i) arrives in the other exploration too (`arrive`), with the same sides and the same remaining cell; so there it
belongs to the same caller and time (`branch_one`), and the signed distance, a difference of two sides, is the same. Deterministic; it gives `P1553.Gap3` and the first half of `P1993.Gap8`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2008
open CriticalFK.I01
open P1552 P1553
open P2043 (InP Rel Even)

section Two
variable {W P O : Window} {w w' : Full} {V V' : Visits}

/-- From the time u on the branch (n,j) of the one is the branch (m,k) of the other from the time v on. -/
structure Arrive (w : Full) (n j : ℕ) (u : ℝ≥0) (w' : Full) (V' : Visits) (m k : ℕ) (v H : ℝ≥0) : Prop where
  pos : 0 < H
  right : Visited V' m
  aim : aim w.2 n j = P1553.aim w'.2 m k
  life : life w.2 n j = ((u + H : ℝ≥0) : ℝ≥0∞)
  alive : (v : ℝ≥0∞) < P1552.life w'.2 m k
  track : ∀ x < H, P1552.track w'.2 m k (v + x) = track w.2 n j (u + x)
  sides : ∀ σ, side w.2 n j σ u = side w'.2 m k σ v
  same : remnant w.2 n j u = remnant w'.2 m k v

/-- The first part is that of `P2043.follow`. -/
theorem arrive (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') (hA : Arrivals P O w V w' V') (hJ : Jumps W P O w V w' V')
    (hR : Readouts W P O w V w' V') (hPO : onSphere P ⊆ onSphere O) (hPW : onSphere P ⊆ onSphere W) {n j : ℕ} {u₀ : ℝ≥0} (hv : Visited V n)
    (hu : (u₀ : ℝ≥0∞) < life w.2 n j) (hrem : remnant w.2 n j u₀ ⊆ onSphere P) : ∃ m k γ₀ H, Arrive w n j u₀ w' V' m k γ₀ H := by
  obtain ⟨m,k,haim,-,hmate⟩ := hA n hv j u₀ hu hrem
  have hP : ∀ x, u₀ ≤ x → (x : ℝ≥0∞) < life w.2 n j → track w.2 n j x ∈ onSphere P := fun x h1 h2 => hrem (hF.around n hv j u₀ x h1 h2)
  obtain ⟨L,hL⟩ : ∃ L : ℝ≥0, life w.2 n j = L := ⟨_,(ENNReal.coe_toNNReal (hF.finite n hv j).ne).symm⟩
  have huL : u₀ < L := by rw [hL] at hu; exact_mod_cast hu
  obtain ⟨H,rfl⟩ := exists_add_of_le huL.le
  have hH : 0 < H := pos_of_lt_add_right huL
  have hlt : ∀ x : ℝ≥0, ((u₀ + x : ℝ≥0) : ℝ≥0∞) < life w.2 n j ↔ x < H := fun x => time_iff hL x
  have between : ∀ x < H, ∃ r : ℝ≥0, u₀ + x < r ∧ (r : ℝ≥0∞) < life w.2 n j := fun x hx => by
    obtain ⟨y,h1,h2⟩ := exists_between hx
    exact ⟨u₀ + y,(add_lt_add_iff_left _).2 h1,(hlt y).2 h2⟩
  obtain ⟨r₁,hr₁,hr₁'⟩ := between 0 hH
  rw [add_zero] at hr₁
  obtain ⟨ρ₁,M₁⟩ := hmate r₁ hr₁.le hr₁'
  have hm : Visited V' m := M₁.right
  have hi' := h'.level.inj m hm k
  have inP : ∀ r : ℝ≥0, (r : ℝ≥0∞) < life w.2 n j → ∀ x ∈ Icc u₀ r, track w.2 n j x ∈ onSphere P := fun r hr x hx =>
    hP x hx.1 (lt_of_le_of_lt (by exact_mod_cast hx.2) hr)
  obtain ⟨γ₀,hγ₁⟩ := together h.level h'.level hR hPO M₁ hr₁ (inP r₁ hr₁')
  obtain ⟨g₁,e₁⟩ := hγ₁ 0 (by rwa [add_zero])
  rw [add_zero, add_zero] at e₁
  rw [add_zero] at g₁
  have g₁' : (γ₀ : ℝ≥0∞) < life w'.2 m k := lt_trans (by exact_mod_cast g₁) M₁.alive'
  have key : ∀ r : ℝ≥0, u₀ < r → (r : ℝ≥0∞) < life w.2 n j → ∃ ρ, Mates O w.2 V n j r w'.2 V' m k ρ ∧
      ∀ x : ℝ≥0, u₀ + x < r → γ₀ + x < ρ ∧ track w'.2 m k (γ₀ + x) = track w.2 n j (u₀ + x) := fun r hr hr' => by
    obtain ⟨ρ,M⟩ := hmate r hr.le hr'
    obtain ⟨γ,hγ⟩ := together h.level h'.level hR hPO M hr (inP r hr')
    obtain ⟨g,e⟩ := hγ 0 (by rwa [add_zero])
    rw [add_zero, add_zero] at e
    rw [add_zero] at g
    obtain rfl := hi' (lt_trans (by exact_mod_cast g) M.alive') g₁' (e.trans e₁.symm)
    exact ⟨ρ,M,hγ⟩
  have run : ∀ x < H, ((γ₀ + x : ℝ≥0) : ℝ≥0∞) < life w'.2 m k ∧ track w'.2 m k (γ₀ + x) = track w.2 n j (u₀ + x) := fun x hx => by
    obtain ⟨r,h1,h2⟩ := between x hx
    obtain ⟨ρ,M,hγ⟩ := key r (lt_of_le_of_lt le_self_add h1) h2
    exact ⟨lt_trans (by exact_mod_cast (hγ x h1).1) M.alive',(hγ x h1).2⟩
  have meet : ∀ x < H, ∃ r ρ, Meet P O w.2 V n j (u₀ + x) r w'.2 V' m k (γ₀ + x) ρ := fun x hx => by
    obtain ⟨r,h1,h2⟩ := between x hx
    obtain ⟨ρ,M,hγ⟩ := key r (lt_of_le_of_lt le_self_add h1) h2
    exact ⟨r,ρ,M,h1,(hγ x h1).1,(hγ x h1).2.symm,hP _ le_self_add ((hlt x).2 hx)⟩
  have hinc : ∀ σ, ∀ x < H, side w.2 n j σ (u₀ + x) - side w.2 n j σ u₀ = side w'.2 m k σ (γ₀ + x) - side w'.2 m k σ γ₀ := fun σ x hx => by
    obtain ⟨r,h1,h2⟩ := between x hx
    obtain ⟨ρ,M,hγ⟩ := key r (lt_of_le_of_lt le_self_add h1) h2
    exact (hR n j r m k ρ M u₀ x γ₀ x h1 (hγ x h1).1 e₁.symm (hγ x h1).2.symm fun z hz => inP r h2 z ⟨hz.1,hz.2.trans h1.le⟩).2 σ
      fun z hz hzj => (piece_in hz.1 (lt_of_le_of_lt (by exact_mod_cast hz.2) ((hlt x).2 hx)) hzj).trans (hrem.trans hPW)
  -- both end at the same time
  have harr := hF.arrives n hv j
  rw [hL, ENNReal.toNNReal_coe, haim] at harr
  obtain ⟨hL',-⟩ := ends_there h'.level hF' (κ := k) hm hH (harr.comp (shift_tendsto u₀ H)) run
  have hlt' : ∀ x : ℝ≥0, ((γ₀ + x : ℝ≥0) : ℝ≥0∞) < life w'.2 m k ↔ x < H := fun x => time_iff hL' x
  refine ⟨m,k,γ₀,H,hH,hm,haim,hL,g₁',fun x hx => (run x hx).2,fun σ => ?_,?_⟩
  · -- both sides go to 0
    have hne : (𝓝[<] H).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hH⟩
    have z1 := hF.zero n hv j σ
    rw [hL, ENNReal.toNNReal_coe] at z1
    have z2 := hF'.zero m hm k σ
    rw [hL', ENNReal.toNNReal_coe] at z2
    have z3 := (z1.comp (shift_tendsto u₀ H)).sub (z2.comp (shift_tendsto γ₀ H))
    have z4 : Tendsto (fun _ : ℝ≥0 => side w.2 n j σ u₀ - side w'.2 m k σ γ₀) (𝓝[<] H) (𝓝 (0 - 0)) :=
      z3.congr' (eventually_nhdsWithin_of_forall fun x hx => by have := hinc σ x hx; simp only [Function.comp_apply]; linarith)
    have := tendsto_nhds_unique (tendsto_const_nhds (f := 𝓝[<] H)) z4
    linarith
  · -- the pieces are the same
    have pc : ∀ x < H, 0 < x → ∀ σ, (jump w.2 n j σ (u₀ + x) ≠ 0 ↔ jump w'.2 m k σ (γ₀ + x) ≠ 0) ∧
        (jump w.2 n j σ (u₀ + x) ≠ 0 → closure (piece w.2 n j σ (u₀ + x)) = closure (piece w'.2 m k σ (γ₀ + x))) := fun x hx h0 σ => by
      obtain ⟨r,ρ,M⟩ := meet x hx
      obtain ⟨h1,h2,h3,h4⟩ := hJ _ _ _ _ _ _ _ _ M (add_pos_of_nonneg_of_pos zero_le h0) (add_pos_of_nonneg_of_pos zero_le h0) σ
      refine ⟨by rw [ne_iff_lt_or_gt, ne_iff_lt_or_gt, h1, h2],fun hj => ?_⟩
      have h5 := (piece_in (lt_add_of_pos_right _ h0) ((hlt x).2 hx) hj).trans (hrem.trans hPW)
      rwa [inter_eq_left.2 h5, inter_eq_left.2 (h3.1 h5)] at h4
    refine subset_antisymm (closure_minimal (iUnion₂_subset ?_) isClosed_closure) (closure_minimal (iUnion₂_subset ?_) isClosed_closure)
    · rintro ⟨x,σ⟩ ⟨h1,h2,h3⟩
      obtain ⟨y,rfl⟩ := exists_add_of_le h1.le
      have h0 : 0 < y := pos_of_lt_add_right h1
      have hy := (hlt y).1 h2
      obtain ⟨p1,p2⟩ := pc y hy h0 σ
      exact subset_closure.trans ((p2 h3).subset.trans (piece_in (lt_add_of_pos_right _ h0) ((hlt' y).2 hy) (p1.1 h3)))
    · rintro ⟨x,σ⟩ ⟨h1,h2,h3⟩
      obtain ⟨y,rfl⟩ := exists_add_of_le h1.le
      have h0 : 0 < y := pos_of_lt_add_right h1
      have hy := (hlt' y).1 h2
      obtain ⟨p1,p2⟩ := pc y hy h0 σ
      exact subset_closure.trans ((p2 (p1.2 h3)).superset.trans (piece_in (lt_add_of_pos_right _ h0) ((hlt y).2 hy) (p1.2 h3)))

/-- The goal of a branch lies on what is left. -/
theorem aim_left (hF : Finish w V) {n : ℕ} (hn : Visited V n) (j : ℕ) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life w.2 n j) : aim w.2 n j ∈ remnant w.2 n j u := by
  have hl : ((life w.2 n j).toNNReal : ℝ≥0∞) = life w.2 n j := ENNReal.coe_toNNReal (hF.finite n hn j).ne
  have hu' : u < (life w.2 n j).toNNReal := by rw [← ENNReal.coe_lt_coe, hl]; exact hu
  have hne : (𝓝[<] (life w.2 n j).toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨u,hu'⟩
  refine isClosed_closure.mem_of_tendsto (hF.arrives n hn j) ?_
  filter_upwards [Ioo_mem_nhdsLT hu'] with x hx
  exact hF.around n hn j u x hx.1.le (by rw [← hl]; exact_mod_cast hx.2)

/-- The branch to a target on the rim arrives at the same caller and time as the branch to the goal. -/
theorem one (h' : Good w' V') (hF' : Finish w' V') (S : ∀ n, Visited V n → Spots w.2 n) (T : Typ w' V') {n j m k i m₁ l : ℕ} {u γ v H : ℝ≥0}
    (B : Together P O w.2 V n j u w'.2 V' m k γ) (hi : rimSpot w.2 n j u i ≠ none) (A : Arrive w n i u w' V' m₁ l v H) : m = m₁ ∧ γ = v := by
  have s := S n B.left
  obtain ⟨K,hK,hn⟩ := s.near j i u B.alive hi
  obtain ⟨y,hy,hy'⟩ : ∃ y : ℝ≥0, 0 < y ∧ ((u + y : ℝ≥0) : ℝ≥0∞) < life w.2 n j := by
    obtain ⟨z,h1,h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 B.alive
    obtain ⟨y,rfl⟩ := exists_add_of_le (ENNReal.coe_lt_coe.1 h1).le
    exact ⟨y,pos_of_lt_add_right (ENNReal.coe_lt_coe.1 h1),h2⟩
  obtain ⟨c1,c2,-⟩ := branch_one h' hF' T B.right A.right B.alive' A.alive (B.same.symm.trans ((s.rest j i u B.alive hi).symm.trans A.same)) (lt_min hy (lt_min hK A.pos)) fun x hx => by
    obtain ⟨h0,h1,h2⟩ := (lt_min_iff.trans (and_congr_right' lt_min_iff)).1 hx
    rw [A.track x h2, ← hn x h1, B.track x (lt_trans (by exact_mod_cast (add_lt_add_iff_left u).2 h0) hy')]
  exact ⟨c1,c2⟩

/-- `nth` in words of ranks. -/
theorem nth_eq {f : ℕ → Option ℝ} {S : ℕ → Prop} (hS : ∀ i, f i ≠ none ↔ S i) (k : ℕ) (x : ℝ) : nth f k = some x ↔ ∃ i, S i ∧ Nat.count S i = k ∧ f i = some x := by
  have hs : ∀ i, (f i).isSome = true ↔ S i := fun i => by rw [Option.isSome_iff_ne_none, hS]
  have hc : ∀ i, ((List.range i).filter fun l => (f l).isSome).length = Nat.count S i := fun i => by rw [P2043.range_count]; simp only [hs]
  unfold nth
  simp only [hs, hc]
  split_ifs with h
  · obtain ⟨h1,h2⟩ := h.choose_spec
    constructor
    · intro e; exact ⟨_,h1,h2,e⟩
    · rintro ⟨i,k1,k2,k3⟩
      rwa [P2043.rank_inj h1 k1 (h2.trans k2.symm)]
  · exact ⟨fun e => (by cases e),fun ⟨i,k1,k2,_⟩ => absurd ⟨i,k1,k2⟩ h⟩

/-- **The rims of one pair.** -/
theorem rims_pair (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') (hA : Arrivals P O w V w' V') (hJ : Jumps W P O w V w' V')
    (hR : Readouts W P O w V w' V') (hPO : onSphere P ⊆ onSphere O) (hPW : onSphere P ⊆ onSphere W) (S : ∀ n, Visited V n → Spots w.2 n) (T : Typ w' V') :
    Rims P O w V w' V' := by
  intro n j u m k γ B
  have s := S n B.left
  have s' := T.spots m B.right
  obtain ⟨hE,hL⟩ := P2043.lists B.targets
  -- being on the rim is being on what is left
  have on : ∀ i, rimSpot w.2 n j u i ≠ none ↔ aim w.2 n i ∈ remnant w.2 n j u := fun i =>
    ⟨fun hi => by rw [← s.rest j i u B.alive hi]; exact aim_left hF B.left i (s.life j i u B.alive hi),s.conv j i u B.alive⟩
  have on' : ∀ i, rimSpot w'.2 m k γ i ≠ none ↔ aim w'.2 m i ∈ remnant w'.2 m k γ := fun i =>
    ⟨fun hi => by rw [← s'.rest k i γ B.alive' hi]; exact aim_left hF' B.right i (s'.life k i γ B.alive' hi),s'.conv k i γ B.alive'⟩
  have inR : ∀ i, aim w.2 n i ∈ remnant w.2 n j u → InP P w n i := fun i hi => B.inside hi
  have inR' : ∀ i, aim w'.2 m i ∈ remnant w'.2 m k γ → InP P w' m i := fun i hi => B.inside (B.same.symm ▸ hi)
  have hS : ∀ i i', Rel (InP P w n) (InP P w' m) i i' → (aim w.2 n i ∈ remnant w.2 n j u ↔ aim w'.2 m i' ∈ remnant w'.2 m k γ) := fun i i' hr => by
    rw [hL i i' hr, B.same]
  -- the signed distances
  have val : ∀ i i', Rel (InP P w n) (InP P w' m) i i' → aim w.2 n i ∈ remnant w.2 n j u → rimSpot w.2 n j u i = rimSpot w'.2 m k γ i' := fun i i' hr hi => by
    have a1 := (on i).2 hi
    have a2 := (on' i').2 ((hS i i' hr).1 hi)
    have a3 := s.life j i u B.alive a1
    have a4 := s.rest j i u B.alive a1
    obtain ⟨m₁,l,v,H,A⟩ := arrive h h' hF hF' hA hJ hR hPO hPW B.left a3 (a4 ▸ B.inside)
    -- the branch to the target i' and the one which arrives have one remaining cell and one goal
    obtain ⟨g1,g2,g3⟩ : m = m₁ ∧ γ = v ∧ aim w'.2 m₁ l = aim w'.2 m i' := by
      obtain ⟨c1,c2⟩ := one h' hF' S T B a1 A
      exact ⟨c1,c2,by rw [← A.aim]; exact hL i i' hr⟩
    subst g1 g2
    obtain rfl := s'.inj _ _ g3
    rw [s.spot j i u B.alive a1, s'.spot k l γ B.alive' a2, A.sides .right]
    have b := B.sides .right 0 (by rw [add_zero]; exact B.alive)
    rw [add_zero, add_zero] at b
    rw [b]
  intro q
  refine Option.ext fun x => ?_
  rw [nth_eq on q x, nth_eq on' q x]
  constructor
  · rintro ⟨i,hi,hc,hx⟩
    obtain ⟨i',hr⟩ := hE.right (inR i hi)
    have hr' := hr.sub hE inR inR' hS hi
    exact ⟨i',hr'.2.1,hr'.2.2.symm.trans hc,(val i i' hr hi).symm.trans hx⟩
  · rintro ⟨i',hi',hc,hx⟩
    obtain ⟨i,hr⟩ := hE.left (inR' i' hi')
    have hi := (hS i i' hr).2 hi'
    have hr' := hr.sub hE inR inR' hS hi
    exact ⟨i,hi,hr'.2.2.trans hc,(val i i' hr hi).trans hx⟩

end Two
end CriticalFK.P2008
#print axioms CriticalFK.P2008.rims_pair
