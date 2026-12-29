import CriticalFK.P2189Inv

/-! P2189, part 3: at one tree caller the limits have finitely many values (`vals_finite`), and small moves of the cuts move them little (`vals_near`); outside of finitely many callers the cuts do not enter (`off`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2189
open I01 P2069 P1995 P598 P2067 P1645 P2114
open P1153 (path)

variable {v : SurfaceInput} {q : MosaicRequests} {u : MosaicMarks}

theorem frac_near {x y : ℝ} {t : MosaicTime} {c c' : ℝ} (h : FracOf x t c) (h' : FracOf y t c') : |c - c'| ≤ |x - y| := by
  cases t with
  | start => rw [show c = 0 from h, show c' = 0 from h']; simp
  | stop => rw [show c = 1 from h, show c' = 1 from h']; simp
  | mark => rw [h.1, h'.1]
  | beforeJump => exact h.elim
  | afterJump => exact h.elim

/-- The spots which are ends of slices. -/
def CutSpot (q : MosaicRequests) : Spot → Prop
  | .slice i _ | .blue i _ | .red i _ | .inside i _ => i < q.length
  | _ => False

theorem cutSpot_finite : {f | CutSpot q f}.Finite := by
  have h : ∀ g : ℕ → Bool → Spot, ((fun p : ℕ × Bool => g p.1 p.2) '' (Iio q.length ×ˢ univ)).Finite := fun g => ((finite_Iio q.length).prod finite_univ).image _
  refine (((h .slice).union (h .blue)).union ((h .red).union (h .inside))).subset ?_
  rintro f hf
  cases f <;> first | exact hf.elim | skip
  · exact .inl (.inl ⟨(_,_),⟨hf,trivial⟩,rfl⟩)
  · exact .inl (.inr ⟨(_,_),⟨hf,trivial⟩,rfl⟩)
  · exact .inr (.inl ⟨(_,_),⟨hf,trivial⟩,rfl⟩)
  · exact .inr (.inr ⟨(_,_),⟨hf,trivial⟩,rfl⟩)

theorem lt_len {i : ℕ} {r : MosaicRequest} (h : q[i]? = some r) : i < q.length := (List.getElem?_eq_some_iff.1 h).1

variable (T : Typ v q u)
include T

/-- An end of a slice depends linearly on its cut. -/
theorem lip (b : S12.Address) {f : Spot} (hf : CutSpot q f) : ∃ K, ∃ i e, 0 ≤ K ∧ ∀ A C l l' V W, LReads v q u A f b l V → LReads v q u C f b l' W → |V - W| ≤ K * |A i e - C i e| := by
  obtain ⟨p₀,hp₀,-,hpos⟩ := T.fine.live b
  cases f <;> first | exact hf.elim | skip
  · rename_i i e
    by_cases h : ∃ r n s τ L, Picked v q u i r b n s τ ∧ Kid v b n s τ true L
    · obtain ⟨r,n,s,τ,L,h1,h2⟩ := h
      refine ⟨|L|,i,e,abs_nonneg _,fun A C l l' V W a a' => ?_⟩
      obtain ⟨r₁,p₁,n₁,s₁,τ₁,L₁,c₁,-,a1,a2,a3,a4,rfl⟩ := inv a
      obtain ⟨r₂,p₂,n₂,s₂,τ₂,L₂,c₂,-,b1,b2,b3,b4,rfl⟩ := inv a'
      obtain ⟨rfl,-,rfl,rfl,rfl⟩ := picked_one T h1 a2
      obtain ⟨rfl,-,rfl,rfl,rfl⟩ := picked_one T h1 b2
      obtain rfl := kid_len h2 a3
      obtain rfl := kid_len h2 b3
      obtain rfl := node_one a1 b1
      rw [show sideVal (path p₁) s τ - c₁ * L - (sideVal (path p₁) s τ - c₂ * L) = L * (c₂ - c₁) by ring, abs_mul, abs_sub_comm c₂]
      exact mul_le_mul_of_nonneg_left (frac_near a4 b4) (abs_nonneg _)
    · refine ⟨0,i,e,le_rfl,fun A C l l' V W a a' => ?_⟩
      obtain ⟨r₁,p₁,n₁,s₁,τ₁,L₁,c₁,-,a1,a2,a3,a4,rfl⟩ := inv a
      exact absurd ⟨_,_,_,_,_,a2,a3⟩ h
  · rename_i i e
    refine ⟨perimOf p₀,i,e,hpos.le,fun A C l l' V W a a' => ?_⟩
    obtain ⟨-,-,t,t',c,p,a1,a2,a3,rfl⟩ := inv a
    obtain ⟨-,-,t₁,t₁',c₁,p₁,b1,b2,b3,rfl⟩ := inv a'
    cases a1.symm.trans b1
    obtain rfl := node_one hp₀ a2
    obtain rfl := node_one hp₀ b2
    rw [← sub_mul, abs_mul, abs_of_pos hpos, mul_comm]
    exact mul_le_mul_of_nonneg_left (frac_near a3 b3) hpos.le
  · rename_i i e
    refine ⟨perimOf p₀,i,e,hpos.le,fun A C l l' V W a a' => ?_⟩
    obtain ⟨-,-,t,t',c,p,a1,a2,a3,rfl⟩ := inv a
    obtain ⟨-,-,t₁,t₁',c₁,p₁,b1,b2,b3,rfl⟩ := inv a'
    cases a1.symm.trans b1
    obtain rfl := node_one hp₀ a2
    obtain rfl := node_one hp₀ b2
    rw [show (1 - c) * perimOf p₀ - (1 - c₁) * perimOf p₀ = perimOf p₀ * (c₁ - c) by ring, abs_mul, abs_of_pos hpos, abs_sub_comm c₁]
    exact mul_le_mul_of_nonneg_left (frac_near a3 b3) hpos.le
  · rename_i i e
    refine ⟨perimOf p₀,i,e,hpos.le,fun A C l l' V W a a' => ?_⟩
    obtain ⟨-,r,b₁,n,s,τ,L,c,rfl,a1,a2,a3,rfl⟩ := inv a
    obtain ⟨-,r₁,b₂,n₁,s₁,τ₁,L₁,c₁,e1,b1,b2,b3,rfl⟩ := inv a'
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := picked_one T a1 b1
    obtain rfl := kid_len a2 b2
    obtain ⟨-,c₀,g1,-,rfl⟩ := a2
    obtain rfl := node_one hp₀ g1
    have key : |onRing s (perimOf p₀) c - onRing s (perimOf p₀) c₁| = perimOf p₀ * |c - c₁| := by
      cases s
      · show |(1 - c) * perimOf p₀ - (1 - c₁) * perimOf p₀| = _
        rw [show (1 - c) * perimOf p₀ - (1 - c₁) * perimOf p₀ = perimOf p₀ * (c₁ - c) by ring, abs_mul, abs_of_pos hpos, abs_sub_comm c₁]
      · show |c * perimOf p₀ - c₁ * perimOf p₀| = _
        rw [← sub_mul, abs_mul, abs_of_pos hpos, mul_comm]
    rw [key]
    exact mul_le_mul_of_nonneg_left (frac_near a3 b3) hpos.le

/-- All ends of slices at b move little. -/
theorem slices_near (b : S12.Address) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ C in nb (cutsOf q u), ∀ f, CutSpot q f → ∀ l l' V W, LReads v q u (cutsOf q u) f b l V → LReads v q u C f b l' W → |V - W| ≤ ε := by
  refine (eventually_all_finite cutSpot_finite).2 fun f hf => ?_
  obtain ⟨K,i,e,h1,h2⟩ := lip T b hf
  filter_upwards [nb_near _ (show 0 < ε / (K + 1) by positivity)] with C hC l l' V W a a'
  refine (h2 _ _ _ _ _ _ a a').trans ?_
  rw [abs_sub_comm]
  calc K * |C i e - cutsOf q u i e| ≤ (K + 1) * (ε / (K + 1)) := mul_le_mul (by linarith) (hC i e) (abs_nonneg _) (by linarith)
    _ = ε := by field_simp

/-- The values of the ends of slices. -/
theorem slices_finite (b : S12.Address) : {V | ∃ f l, CutSpot q f ∧ LReads v q u (cutsOf q u) f b l V}.Finite := by
  refine ((cutSpot_finite (q := q)).biUnion (t := fun f => {V | ∃ l, CutSpot q f ∧ LReads v q u (cutsOf q u) f b l V}) fun f hf => Set.Subsingleton.finite ?_).subset ?_
  · rintro V ⟨l,-,h⟩ W ⟨l',-,h'⟩
    obtain ⟨K,i,e,-,h2⟩ := lip T b hf
    have := h2 _ _ _ _ _ _ h h'
    rw [sub_self, abs_zero, mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  · rintro V ⟨f,l,h1,h2⟩
    exact mem_biUnion (x := f) h1 ⟨l,h1,h2⟩

/-- Values on the rim, and on the sides. -/
def RV (v : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) (b : S12.Address) : Set ℝ := {V | ∃ f, LReads v q u (cutsOf q u) f b .rim V}
def SV (v : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) (b : S12.Address) : Set ℝ := {V | ∃ f s t, LReads v q u (cutsOf q u) f b (.side s t) V}

theorem cuts_finite (b : S12.Address) : {c | ∃ t, TickIs v q u (cutsOf q u) b t c}.Finite := by
  refine ((named_finite (v := v) (q := q) b).biUnion (t := fun t => {c | TickIs v q u (cutsOf q u) b t c}) fun t _ => Set.Subsingleton.finite fun c h c' h' => tick_one T h h').subset ?_
  rintro c ⟨t,h⟩
  exact mem_biUnion (x := t) (tick_named h) h

omit T in
theorem both (S : F14.Side → Set ℝ) (h : ∀ s, (S s).Finite) : (⋃ s, S s).Finite := by
  refine ((h .left).union (h .right)).subset (iUnion_subset fun s => ?_)
  cases s
  exacts [subset_union_left,subset_union_right]

theorem side_finite {b : S12.Address} (h : (RV v q u b).Finite) : (SV v q u b).Finite := by
  obtain ⟨p,hp,-⟩ := T.fine.live b
  have h1 : (⋃ s, (fun c : Cut × Cut => lowLim (path p) s c.1 c.2) '' ({c | ∃ t, TickIs v q u (cutsOf q u) b t c} ×ˢ {c | ∃ t, TickIs v q u (cutsOf q u) b t c})).Finite := both _ fun s => ((cuts_finite T b).prod (cuts_finite T b)).image _
  have h2 : (⋃ s, fall s (perimOf p) (aimOf p) '' RV v q u b).Finite := both _ fun s => h.image _
  refine (((slices_finite T b).union h1).union (h2.union (finite_singleton (perimOf p)))).subset ?_
  rintro V ⟨f,s,t,hV⟩
  induction f generalizing s t V with
  | low s' t₁ t₂ t₃ =>
    obtain ⟨-,p',c₁,c₂,a1,a2,a3,a4,rfl⟩ := inv hV
    obtain rfl := node_one hp a1
    exact .inl (.inr (mem_iUnion.2 ⟨s',(c₁,c₂),⟨⟨_,a2⟩,⟨_,a3⟩⟩,rfl⟩))
  | slice i e =>
    obtain ⟨r,p',n,s,τ,L,c,-,-,a2,-⟩ := inv hV
    exact .inl (.inl ⟨.slice i e,_,lt_len a2.1,hV⟩)
  | fall s' f _ =>
    obtain ⟨-,p',a1,⟨y,a2,-,rfl⟩ | ⟨-,rfl⟩⟩ := inv hV
    · obtain rfl := node_one hp a1
      exact .inr (.inl (mem_iUnion.2 ⟨s',y,⟨f,a2⟩,rfl⟩))
    · obtain rfl := node_one hp a1
      exact .inr (.inr rfl)
  | stay t' f ih =>
    obtain ⟨s₁,t₁,-,a1⟩ := inv hV
    exact ih _ _ a1
  | _ => cases (inv hV).1

theorem rim_finite {b : S12.Address} (h : ∀ d n, b = kid d n → (SV v q u d).Finite) : (RV v q u b).Finite := by
  obtain ⟨p,hp,-⟩ := T.fine.live b
  have h1 : {V | ∃ i f, LReads v q u (cutsOf q u) (.born i f) b .rim V}.Finite := by
    by_cases hb : ∃ d n, b = kid d n
    · obtain ⟨d,n,rfl⟩ := hb
      refine ((finite_Iio q.length).biUnion (t := fun i => {V | ∃ f, LReads v q u (cutsOf q u) (.born i f) (kid d n) .rim V}) fun i _ => ?_).subset ?_
      · by_cases hi : ∃ r s τ, Picked v q u i r d n s τ
        · obtain ⟨r,s,τ,hi⟩ := hi
          obtain ⟨p',hp',-⟩ := T.fine.live d
          refine ((h d n rfl).image (onKid s (valAt (path p') s (τ,false)) (sideVal (path p') s τ))).subset ?_
          rintro V ⟨f,hV⟩
          obtain ⟨-,r₁,d₁,p₁,n₁,s₁,τ₁,L,y,a0,a1,a2,a3,a4,rfl⟩ := inv hV
          obtain ⟨rfl,rfl⟩ := P2147.kid_inj a0
          obtain ⟨-,-,-,rfl,rfl⟩ := picked_one T hi a2
          obtain rfl := node_one hp' a1
          exact ⟨y,⟨_,_,_,a4⟩,rfl⟩
        · refine finite_empty.subset ?_
          rintro V ⟨f,hV⟩
          obtain ⟨-,r₁,d₁,p₁,n₁,s₁,τ₁,L,y,a0,a1,a2,a3,a4,rfl⟩ := inv hV
          obtain ⟨rfl,rfl⟩ := P2147.kid_inj a0
          exact hi ⟨_,_,_,a2⟩
      · rintro V ⟨i,f,hV⟩
        obtain ⟨-,r₁,d₁,p₁,n₁,s₁,τ₁,L,y,a0,a1,a2,-⟩ := inv hV
        exact mem_biUnion (x := i) (lt_len a2.1) ⟨f,hV⟩
    · refine finite_empty.subset ?_
      rintro V ⟨i,f,hV⟩
      obtain ⟨-,r₁,d₁,p₁,n₁,s₁,τ₁,L,y,a0,-⟩ := inv hV
      exact hb ⟨_,_,a0⟩
  have h2 : ({0,perimOf p,srcOf p,aimOf p} : Set ℝ).Finite := by simp
  refine (((slices_finite T b).union h1).union h2).subset ?_
  rintro V ⟨f,hV⟩
  cases f with
  | root => exact .inr (by rw [(inv hV).2]; simp)
  | full => obtain ⟨-,p',a1,rfl⟩ := inv hV; obtain rfl := node_one hp a1; exact .inr (by simp)
  | source => obtain ⟨-,p',a1,rfl⟩ := inv hV; obtain rfl := node_one hp a1; exact .inr (by simp)
  | target => obtain ⟨-,p',a1,rfl⟩ := inv hV; obtain rfl := node_one hp a1; exact .inr (by simp)
  | loose => obtain ⟨-,p',a1,rfl⟩ := inv hV; obtain rfl := node_one hp a1; exact .inr (by simp)
  | low => cases (inv hV).1
  | slice => obtain ⟨_,_,_,_,_,_,_,h,-⟩ := inv hV; cases h
  | fall => cases (inv hV).1
  | stay => obtain ⟨_,_,h,-⟩ := inv hV; cases h
  | blue i e => obtain ⟨-,-,_,_,_,_,a,-⟩ := inv hV; exact .inl (.inl ⟨.blue i e,_,lt_len a,hV⟩)
  | red i e => obtain ⟨-,-,_,_,_,_,a,-⟩ := inv hV; exact .inl (.inl ⟨.red i e,_,lt_len a,hV⟩)
  | inside i e => obtain ⟨-,_,_,_,_,_,_,_,-,a,-⟩ := inv hV; exact .inl (.inl ⟨.inside i e,_,lt_len a.1,hV⟩)
  | born i f => exact .inl (.inr ⟨i,f,hV⟩)

omit T in
theorem kid_short (d : S12.Address) (n : ℕ) : d.length < (kid d n).length := by
  unfold kid below'; split_ifs with h
  · subst h; simp
  · simp

/-- **Finitely many values at one caller.** -/
theorem vals_finite (b : S12.Address) : (RV v q u b).Finite := by
  induction hk : b.length using Nat.strong_induction_on generalizing b with
  | _ k ih => exact rim_finite T fun d n e => side_finite T (ih _ (by rw [← hk, e]; exact kid_short d n) d rfl)

end CriticalFK.P2189
