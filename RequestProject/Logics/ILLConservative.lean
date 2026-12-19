module

public import RequestProject.Semantics.GirardQuantale
public import RequestProject.Logics.Diagram

/-!
# ILC (`ι = false`) is a conservative extension of LLJ

This file proves `ILL.ilcConservative_false : ILL.ILCConservative (α := α) false`
without syntactic cut-elimination, using `ILLe.ILC.sound_girardQuantale` on two Girard
quantales:

1. A 4-element Girard quantale `Q4` showing that every provable `ILL`-sequent in `ILC false`
   has `Γ.card = 1` (hence `Γ.card ≤ 1`, and an empty succedent `none` is impossible).
2. Okada's phase-space Girard quantale `PhaseLLJ α` built from `LLJ`-provability, giving
   `ILC false (Δ.map embed) {embed B} → LLJ Δ (some B)`.

As an immediate corollary, Girard's translation `IL.LJ.toLLJ` holds unconditionally.
-/

@[expose] public noncomputable section

universe u

variable {α : Type u}

namespace ILL

open ILLe GirardQuantale GirardQuantale.Exponential

/-! ## Step 1: 4-element Girard quantale `Q4` (`Γ.card = 1`) -/

private structure Q4 where
  val : Bool × Bool
  deriving DecidableEq

private namespace Q4

@[ext] lemma ext {a b : Q4} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

def botQ : Q4 := ⟨(false, false)⟩
def oneQ : Q4 := ⟨(true, false)⟩
def dualQ : Q4 := ⟨(false, true)⟩
def topQ : Q4 := ⟨(true, true)⟩

def qmul (a b : Q4) : Q4 :=
  match a.val, b.val with
  | (false, false), _ => botQ
  | _, (false, false) => botQ
  | (true, false), x => ⟨x⟩
  | x, (true, false) => ⟨x⟩
  | _, _ => topQ

instance : CompleteLattice Q4 where
  le a b := a.val ≤ b.val
  sup a b := ⟨a.val ⊔ b.val⟩
  inf a b := ⟨a.val ⊓ b.val⟩
  top := topQ
  bot := botQ
  sSup S := ⟨(∃ a ∈ S, a.val.1 = true, ∃ a ∈ S, a.val.2 = true)⟩
  sInf S := ⟨(∀ a ∈ S, a.val.1 = true, ∀ a ∈ S, a.val.2 = true)⟩
  le_refl a := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := ext (Prod.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2))
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩
  inf_le_left _ _ := ⟨inf_le_left, inf_le_left⟩
  inf_le_right _ _ := ⟨inf_le_right, inf_le_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_inf h₁.1 h₂.1, le_inf h₁.2 h₂.2⟩
  le_top a := by rcases a with ⟨⟨a₁, a₂⟩⟩; cases a₁ <;> cases a₂ <;> exact ⟨by decide, by decide⟩
  bot_le a := by rcases a with ⟨⟨a₁, a₂⟩⟩; cases a₁ <;> cases a₂ <;> exact ⟨by decide, by decide⟩
  le_sSup S a ha := ⟨fun h => ⟨a, ha, h⟩, fun h => ⟨a, ha, h⟩⟩
  sSup_le S a ha := ⟨fun ⟨b, hb, h1⟩ => h1 ▸ (ha b hb).1, fun ⟨b, hb, h2⟩ => h2 ▸ (ha b hb).2⟩
  sInf_le S a ha := by
    constructor
    · intro h; cases h1 : a.val.1
      · simp_all
      · exact le_rfl
    · intro h; cases h2 : a.val.2
      · simp_all
      · exact le_rfl
  le_sInf S a ha := by
    constructor
    · intro h b hb; have := (ha b hb).1; cases h1 : a.val.1 <;> simp_all
    · intro h b hb; have := (ha b hb).2; cases h2 : a.val.2 <;> simp_all

instance : CommMonoid Q4 where
  mul := qmul
  one := oneQ
  mul_assoc := by
    rintro ⟨⟨a₁, a₂⟩⟩ ⟨⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl
  one_mul := by rintro ⟨⟨a₁, a₂⟩⟩; cases a₁ <;> cases a₂ <;> rfl
  mul_one := by rintro ⟨⟨a₁, a₂⟩⟩; cases a₁ <;> cases a₂ <;> rfl
  mul_comm := by
    rintro ⟨⟨a₁, a₂⟩⟩ ⟨⟨b₁, b₂⟩⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl

private lemma qmul_mono_right {a b : Q4} (x : Q4) (h : a ≤ b) : x * a ≤ x * b := by
  rcases x with ⟨⟨x₁, x₂⟩⟩; rcases a with ⟨⟨a₁, a₂⟩⟩; rcases b with ⟨⟨b₁, b₂⟩⟩
  cases x₁ <;> cases x₂ <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp_all [LE.le, HMul.hMul, Mul.mul, qmul]

instance : CommQuantale Q4 where
  mul_sSup_distrib x s := by
    apply le_antisymm
    · rcases x with ⟨⟨x₁, x₂⟩⟩
      cases x₁ <;> cases x₂
      · exact bot_le
      · refine sSup_le fun y hy => le_iSup₂_of_le y hy ?_
        rcases y with ⟨⟨y₁, y₂⟩⟩; cases y₁ <;> cases y₂ <;> exact le_rfl
      · by_cases h2 : ∃ y ∈ s, y.val.2 = true
        · obtain ⟨y, hy, hy2⟩ := h2
          refine le_trans le_top (le_iSup₂_of_le y hy ?_)
          rcases y with ⟨⟨y₁, y₂⟩⟩; cases y₁ <;> cases y₂ <;> simp_all [HMul.hMul, Mul.mul, qmul, topQ]
        · by_cases h1 : ∃ y ∈ s, y.val.1 = true
          · obtain ⟨y, hy, hy1⟩ := h1
            have hy2 : y.val.2 = false := by cases h : y.val.2 <;> simp_all
            have hs : sSup s = oneQ := ext (Prod.ext (by simp [sSup, h1]) (by simp [sSup, h2]))
            have hy_eq : y = oneQ := ext (Prod.ext hy1 hy2)
            rw [hs]; refine le_iSup₂_of_le y hy ?_; rw [hy_eq]
          · have hs : sSup s = botQ := ext (Prod.ext (by simp [sSup, h1]) (by simp [sSup, h2]))
            rw [hs]; exact bot_le
      · by_cases h2 : ∃ y ∈ s, y.val.2 = true
        · obtain ⟨y, hy, hy2⟩ := h2
          refine le_trans le_top (le_iSup₂_of_le y hy ?_)
          rcases y with ⟨⟨y₁, y₂⟩⟩; cases y₁ <;> cases y₂ <;> simp_all [HMul.hMul, Mul.mul, qmul, topQ]
        · by_cases h1 : ∃ y ∈ s, y.val.1 = true
          · obtain ⟨y, hy, hy1⟩ := h1
            have hy2 : y.val.2 = false := by cases h : y.val.2 <;> simp_all
            have hs : sSup s = oneQ := ext (Prod.ext (by simp [sSup, h1]) (by simp [sSup, h2]))
            have hy_eq : y = oneQ := ext (Prod.ext hy1 hy2)
            rw [hs]; refine le_iSup₂_of_le y hy ?_; rw [hy_eq]
          · have hs : sSup s = botQ := ext (Prod.ext (by simp [sSup, h1]) (by simp [sSup, h2]))
            rw [hs]; exact bot_le
    · exact iSup₂_le fun y hy => qmul_mono_right x (le_sSup hy)

private lemma limp_dualQ (a : Q4) : CommQuantale.limp a dualQ = ⟨(a.val.2, a.val.1)⟩ := by
  apply le_antisymm
  · apply sSup_le
    rintro ⟨⟨z₁, z₂⟩⟩ hz
    rcases a with ⟨⟨a₁, a₂⟩⟩
    cases a₁ <;> cases a₂ <;> cases z₁ <;> cases z₂ <;>
      simp_all [Set.mem_setOf_eq, LE.le, HMul.hMul, Mul.mul, qmul, dualQ, topQ, botQ]
  · refine le_sSup ?_
    rcases a with ⟨⟨a₁, a₂⟩⟩
    cases a₁ <;> cases a₂ <;> simp [Set.mem_setOf_eq, LE.le, HMul.hMul, Mul.mul, qmul, dualQ, topQ, botQ]

instance : GirardQuantale Q4 where
  dualizing := dualQ
  lneg_lneg' a := by
    rw [limp_dualQ, limp_dualQ]
    exact ext (Prod.ext rfl rfl)

instance : Exponential Q4 where
  bang a := if a.val.1 then oneQ else botQ
  bang_mono := by
    rintro ⟨⟨a₁, a₂⟩⟩ ⟨⟨b₁, b₂⟩⟩ h
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [LE.le, oneQ, botQ]
  bang_le := by
    rintro ⟨⟨a₁, a₂⟩⟩
    cases a₁ <;> cases a₂ <;> simp [LE.le, oneQ, botQ]
  bang_le_bang_bang := by
    rintro ⟨⟨a₁, a₂⟩⟩
    cases a₁ <;> cases a₂ <;> simp [LE.le, oneQ, botQ]
  bang_inf := by
    rintro ⟨⟨a₁, a₂⟩⟩ ⟨⟨b₁, b₂⟩⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl
  bang_top := rfl

private lemma qeval_embed_eq_one (A : ILL.Formula α) :
    (embed A).qeval (fun _ => (1 : Q4)) = 1 := by
  induction A with
  | var x => rfl
  | top => rfl
  | tensor A B ihA ihB => simp [embed, Formula.qeval, ihA, ihB]
  | «with» A B ihA ihB => simp [embed, Formula.qeval, ihA, ihB]
  | plus A B ihA ihB => simp [embed, Formula.qeval, ihA, ihB]
  | limp A B ihA ihB =>
    simp only [embed, ILLe.Formula.limp, Formula.qeval, ihA, ihB]
    change lneg (lneg (lneg oneQ) * lneg oneQ) = oneQ
    simp [lneg, limp_dualQ, oneQ, dualQ, HMul.hMul, Mul.mul, qmul]
  | bang A ih =>
    simp only [embed, Formula.qeval, ih]
    rfl

private lemma lhs_prod_eq_one (Δ : Multiset (ILL.Formula α)) :
    ((Δ.map embed).map (Formula.qeval (fun _ => (1 : Q4)))).prod = 1 := by
  induction Δ using Multiset.induction_on with
  | empty => simp
  | cons a Δ ih => simp [qeval_embed_eq_one, ih]

private lemma rhs_prod_eq (Γ : Multiset (ILL.Formula α)) :
    ((Γ.map embed).map (fun B => lneg (B.qeval (fun _ => (1 : Q4))))).prod =
      if Γ.card = 0 then 1 else if Γ.card = 1 then dualQ else topQ := by
  induction Γ using Multiset.induction_on with
  | empty => simp
  | cons a Γ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, qeval_embed_eq_one, ih, Multiset.card_cons]
    have hl : lneg (1 : Q4) = dualQ := by simp [lneg, limp_dualQ]; rfl
    rw [hl]
    rcases Nat.eq_zero_or_pos Γ.card with h0 | hpos
    · simp [h0]
    · rcases eq_or_ne Γ.card 1 with h1 | hne
      · simp [h1]; rfl
      · have h2 : Γ.card + 1 ≠ 0 := by omega
        have h3 : Γ.card + 1 ≠ 1 := by omega
        simp [h0.ne', hne, h2, h3]; rfl

end Q4

/-- Every provable `ILL`-sequent in `ILC false` has exactly one formula on the right. -/
theorem ILC_false_card_eq_one {Δ Γ : Multiset (ILL.Formula α)}
    (h : ILC false (Δ.map embed) (Γ.map embed)) : Γ.card = 1 := by
  have hs := ILC.sound_girardQuantale (Q := Q4) (fun _ => (1 : Q4)) h
  unfold QValid at hs
  rw [Q4.lhs_prod_eq_one, Q4.rhs_prod_eq, one_mul] at hs
  by_contra hne
  rcases eq_or_ne Γ.card 0 with h0 | h0
  · simp [h0] at hs
    exact absurd hs (by decide)
  · simp [h0, hne] at hs
    exact absurd hs (by decide)

/-! ## Step 2: Okada's phase-space Girard quantale `PhaseLLJ` (`ILC false → LLJ`) -/

private abbrev PhaseM (α : Type u) := Multiset (ILL.Formula α) × Multiset (ILL.Formula α)

private def pole (α : Type u) : Set (PhaseM α) :=
  { p | ∃ C, p.2 = {C} ∧ LLJ p.1 (some C) }

private def perp {α : Type u} (X : Set (PhaseM α)) : Set (PhaseM α) :=
  { m | ∀ x ∈ X, m + x ∈ pole α }

private def setAdd {α : Type u} (S T : Set (PhaseM α)) : Set (PhaseM α) :=
  { z | ∃ x ∈ S, ∃ y ∈ T, z = x + y }

private lemma subset_perp_perp {X : Set (PhaseM α)} : X ⊆ perp (perp X) :=
  fun x hx m hm => by rw [add_comm]; exact hm x hx

private lemma perp_anti {X Y : Set (PhaseM α)} (h : X ⊆ Y) : perp Y ⊆ perp X :=
  fun m hm x hx => hm x (h hx)

private lemma perp_perp_mono {X Y : Set (PhaseM α)} (h : X ⊆ Y) :
    perp (perp X) ⊆ perp (perp Y) :=
  perp_anti (perp_anti h)

private lemma perp_perp_perp (X : Set (PhaseM α)) : perp (perp (perp X)) = perp X :=
  Set.Subset.antisymm (perp_anti subset_perp_perp) subset_perp_perp

private lemma pole_eq_perp_zero (α : Type u) : pole α = perp {(0 : PhaseM α)} := by
  ext m
  simp [perp]

private lemma perp_setAdd_right (S T : Set (PhaseM α)) :
    perp (setAdd S (perp (perp T))) = perp (setAdd S T) := by
  apply Set.Subset.antisymm
  · exact perp_anti (fun z ⟨x, hx, y, hy, hz⟩ => ⟨x, hx, y, subset_perp_perp hy, hz⟩)
  · intro m hm z ⟨x, hx, y, hy, hz⟩
    rw [hz, ← add_assoc]
    have hx' : m + x ∈ perp T := fun t ht => by
      rw [add_assoc]; exact hm _ ⟨x, hx, t, ht, rfl⟩
    rw [← perp_perp_perp T] at hx'
    exact hx' y hy

private lemma perp_setAdd_left (S T : Set (PhaseM α)) :
    perp (setAdd (perp (perp S)) T) = perp (setAdd S T) := by
  have comm : ∀ A B : Set (PhaseM α), setAdd A B = setAdd B A := fun A B => by
    ext z; constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;> exact ⟨y, hy, x, hx, add_comm _ _⟩
  rw [comm, perp_setAdd_right, comm]

private lemma perp_univ_eq_empty (α : Type u) : perp (Set.univ : Set (PhaseM α)) = ∅ := by
  ext m
  simp only [Set.mem_empty_iff_false, iff_false, perp, Set.mem_setOf_eq, not_forall]
  refine ⟨(0, {Formula.top, Formula.top}), trivial, ?_⟩
  rintro ⟨C, hC, _⟩
  have := congrArg Multiset.card hC
  simp at this

private structure PhaseLLJ (α : Type u) where
  val : Set (PhaseM α)
  closed : perp (perp val) ⊆ val

private namespace PhaseLLJ

@[ext] lemma ext {a b : PhaseLLJ α} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

instance : CompleteLattice (PhaseLLJ α) where
  le a b := a.val ⊆ b.val
  sup a b := ⟨perp (perp (a.val ∪ b.val)), (perp_perp_perp _).subset⟩
  inf a b := ⟨a.val ∩ b.val, fun _ h =>
    ⟨a.closed (perp_perp_mono Set.inter_subset_left h),
     b.closed (perp_perp_mono Set.inter_subset_right h)⟩⟩
  top := ⟨Set.univ, Set.subset_univ _⟩
  bot := ⟨∅, by
    rw [show perp (∅ : Set (PhaseM α)) = Set.univ from by ext; simp [perp], perp_univ_eq_empty]⟩
  sSup S := ⟨perp (perp (⋃ X ∈ S, X.val)), (perp_perp_perp _).subset⟩
  sInf S := ⟨⋂ X ∈ S, X.val, fun _ h =>
    Set.mem_iInter₂.2 fun X hX => X.closed (perp_perp_mono (Set.biInter_subset_of_mem hX) h)⟩
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := ext (Set.Subset.antisymm h₁ h₂)
  le_sup_left _ _ := Set.subset_union_left.trans subset_perp_perp
  le_sup_right _ _ := Set.subset_union_right.trans subset_perp_perp
  sup_le _ _ c h₁ h₂ := (perp_perp_mono (Set.union_subset h₁ h₂)).trans c.closed
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _
  le_sSup _ X hX := (Set.subset_biUnion_of_mem hX).trans subset_perp_perp
  sSup_le S c hc := (perp_perp_mono (Set.iUnion₂_subset hc)).trans c.closed
  sInf_le _ X hX := Set.biInter_subset_of_mem hX
  le_sInf _ _ hc := Set.subset_iInter₂ hc

instance : CommMonoid (PhaseLLJ α) where
  mul a b := ⟨perp (perp (setAdd a.val b.val)), (perp_perp_perp _).subset⟩
  one := ⟨perp (perp {(0 : PhaseM α)}), (perp_perp_perp _).subset⟩
  mul_assoc a b c := by
    apply ext
    change perp (perp (setAdd (perp (perp (setAdd a.val b.val))) c.val)) =
      perp (perp (setAdd a.val (perp (perp (setAdd b.val c.val)))))
    rw [congrArg perp (perp_setAdd_left _ _), congrArg perp (perp_setAdd_right _ _)]
    congr 2
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩
      exact ⟨x, hx, y + w, ⟨y, hy, w, hw, rfl⟩, add_assoc x y w⟩
    · rintro ⟨x, hx, _, ⟨y, hy, w, hw, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, w, hw, (add_assoc x y w).symm⟩
  one_mul a := by
    apply ext
    change perp (perp (setAdd (perp (perp {0})) a.val)) = a.val
    rw [congrArg perp (perp_setAdd_left _ _)]
    have h0 : setAdd {(0 : PhaseM α)} a.val = a.val := by
      ext z; simp [setAdd]
    rw [h0]
    exact Set.Subset.antisymm a.closed subset_perp_perp
  mul_one a := by
    apply ext
    change perp (perp (setAdd a.val (perp (perp {0})))) = a.val
    rw [congrArg perp (perp_setAdd_right _ _)]
    have h0 : setAdd a.val {(0 : PhaseM α)} = a.val := by
      ext z; simp [setAdd]
    rw [h0]
    exact Set.Subset.antisymm a.closed subset_perp_perp
  mul_comm a b := by
    apply ext
    change perp (perp (setAdd a.val b.val)) = perp (perp (setAdd b.val a.val))
    congr 2
    ext z
    constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;> exact ⟨y, hy, x, hx, add_comm _ _⟩

private lemma mul_mono_right {a b : PhaseLLJ α} (x : PhaseLLJ α) (h : a ≤ b) : x * a ≤ x * b :=
  perp_perp_mono fun _ ⟨u, hu, v, hv, hz⟩ => ⟨u, hu, v, h hv, hz⟩

instance : CommQuantale (PhaseLLJ α) where
  mul_sSup_distrib x S := by
    apply le_antisymm
    · change perp (perp (setAdd x.val (perp (perp (⋃ Y ∈ S, Y.val))))) ≤ _
      rw [congrArg perp (perp_setAdd_right _ _)]
      have hsub : setAdd x.val (⋃ Y ∈ S, Y.val) ⊆ ⋃ Y ∈ S, (x * Y).val := by
        rintro z ⟨u, hu, v, hv, rfl⟩
        simp only [Set.mem_iUnion, exists_prop] at hv ⊢
        obtain ⟨Y, hY, hvY⟩ := hv
        exact ⟨Y, hY, subset_perp_perp ⟨u, hu, v, hvY, rfl⟩⟩
      exact (perp_perp_mono hsub).trans (sSup_le _ _ fun Y hY => le_iSup₂_of_le Y hY le_rfl)
    · exact iSup₂_le fun Y hY => mul_mono_right x (le_sSup hY)

private def dualP (α : Type u) : PhaseLLJ α :=
  ⟨pole α, by rw [pole_eq_perp_zero, perp_perp_perp]⟩

private lemma limp_dualP (a : PhaseLLJ α) :
    CommQuantale.limp a (dualP α) = ⟨perp a.val, (perp_perp_perp _).subset⟩ := by
  apply le_antisymm
  · apply sSup_le
    intro z hz m hm
    exact subset_perp_perp ⟨z.1, z.2, m, hm, rfl⟩ |> (fun h => hz h)
  · refine le_sSup ?_
    intro w hw
    have hsub : setAdd (perp a.val) a.val ⊆ pole α := by
      rintro _ ⟨x, hx, y, hy, rfl⟩; exact hx y hy
    exact (perp_perp_mono hsub).trans (by rw [pole_eq_perp_zero, perp_perp_perp])

instance : GirardQuantale (PhaseLLJ α) where
  dualizing := dualP α
  lneg_lneg' a := by
    rw [limp_dualP, limp_dualP]
    exact ext (Set.Subset.antisymm a.closed subset_perp_perp)

private lemma LLJ.bangW_add (Δ : Multiset (ILL.Formula α)) {Θ : Multiset (ILL.Formula α)}
    {C : Option (ILL.Formula α)} (h : LLJ Θ C) : LLJ (Δ.map .bang + Θ) C := by
  induction Δ using Multiset.induction_on with
  | empty => simpa using h
  | cons a Δ ih =>
    rw [Multiset.map_cons, Multiset.cons_add]
    exact LLJ.bangW a ih

private lemma LLJ.bangC_add (Δ : Multiset (ILL.Formula α)) :
    ∀ {Θ : Multiset (ILL.Formula α)} {C : Option (ILL.Formula α)},
      LLJ (Δ.map .bang + Δ.map .bang + Θ) C → LLJ (Δ.map .bang + Θ) C := by
  induction Δ using Multiset.induction_on with
  | empty => intro Θ C h; simpa using h
  | cons a Δ ih =>
    intro Θ C h
    have h' : LLJ (.bang a ::ₘ .bang a ::ₘ (Δ.map .bang + Δ.map .bang + Θ)) C := by
      have e : Δ.map .bang + Δ.map .bang + Θ =
          (a ::ₘ Δ).map .bang + (a ::ₘ Δ).map .bang + Θ := by
        simp [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons]
      simpa only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons] using h
    have h1 := LLJ.bangC h'
    have h2 : LLJ (Δ.map .bang + Δ.map .bang + (.bang a ::ₘ Θ)) C := by
      simpa only [Multiset.add_cons] using h1
    have h3 := ih h2
    simpa only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons] using h3

private def ISet (α : Type u) : Set (PhaseM α) :=
  { p | ∃ Δ : Multiset (ILL.Formula α), p = (Δ.map .bang, 0) }

private lemma bang_mem_add {X : PhaseLLJ α} {m : PhaseM α} (hm : m ∈ X.val)
    (Δ : Multiset (ILL.Formula α)) : m + (Δ.map .bang, 0) ∈ X.val := by
  apply X.closed
  intro z hz
  have := hz m hm
  rcases this with ⟨C, hC, hLLJ⟩
  refine ⟨C, by simpa using hC, ?_⟩
  simpa [add_assoc, add_left_comm] using LLJ.bangW_add Δ hLLJ

instance : Exponential (PhaseLLJ α) where
  bang X := ⟨perp (perp (X.val ∩ ISet α)), (perp_perp_perp _).subset⟩
  bang_mono _ _ h := perp_perp_mono (Set.inter_subset_inter_left _ h)
  bang_le X := Set.Subset.trans (perp_perp_mono Set.inter_subset_left) X.closed
  bang_le_bang_bang X :=
    perp_perp_mono fun _ hm => ⟨subset_perp_perp hm, hm.2⟩
  bang_inf X Y := by
    apply ext
    change perp (perp ((X.val ∩ Y.val) ∩ ISet α)) =
      perp (perp (setAdd (perp (perp (X.val ∩ ISet α))) (perp (perp (Y.val ∩ ISet α)))))
    rw [congrArg perp (perp_setAdd_left _ _), congrArg perp (perp_setAdd_right _ _)]
    apply Set.Subset.antisymm
    · refine perp_perp_mono ?_
      rintro m ⟨⟨hmX, hmY⟩, Δ, rfl⟩ z hz
      have h2 := hz _ ⟨(Δ.map .bang, 0), ⟨hmX, Δ, rfl⟩, (Δ.map .bang, 0), ⟨hmY, Δ, rfl⟩, rfl⟩
      rcases h2 with ⟨C, hC, hLLJ⟩
      refine ⟨C, by simpa using hC, ?_⟩
      have hC' : LLJ (Δ.map .bang + Δ.map .bang + z.1) (some C) := by
        simpa [add_assoc, add_left_comm, add_comm] using hLLJ
      simpa [add_comm] using LLJ.bangC_add Δ hC'
    · refine perp_perp_mono ?_
      rintro _ ⟨_, ⟨hmX, Δ₁, rfl⟩, _, ⟨hmY, Δ₂, rfl⟩, rfl⟩
      refine ⟨⟨bang_mem_add hmX Δ₂, ?_⟩, Δ₁ + Δ₂, by simp [Multiset.map_add]⟩
      simpa [add_comm] using bang_mem_add hmY Δ₁
  bang_top := by
    apply ext
    change perp (perp (Set.univ ∩ ISet α)) = perp (perp {(0 : PhaseM α)})
    rw [Set.univ_inter]
    apply Set.Subset.antisymm
    · apply perp_perp_mono
      rintro _ ⟨Δ, rfl⟩ z hz
      have h0 := hz (0 : PhaseM α) (Set.mem_singleton _)
      rcases h0 with ⟨C, hC, hLLJ⟩
      refine ⟨C, by simpa using hC, ?_⟩
      simpa [add_comm] using LLJ.bangW_add Δ hLLJ
    · exact perp_perp_mono (Set.singleton_subset_iff.2 ⟨0, by simp⟩)

/-! ## Step 3: Okada's lemma for `ILL.Formula` in `PhaseLLJ` -/

private def okV (x : α) : PhaseLLJ α :=
  ⟨perp {(0, {ILL.Formula.var x})}, (perp_perp_perp _).subset⟩

private lemma mem_perp_singleton_iff (m : PhaseM α) (A : ILL.Formula α) :
    m ∈ perp {(0, {A})} ↔ m.2 = 0 ∧ LLJ m.1 (some A) := by
  simp only [perp, Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq, pole, Prod.snd_add,
    Prod.fst_add, add_zero]
  constructor
  · rintro ⟨C, hC, hLLJ⟩
    have hcard := congrArg Multiset.card hC
    simp only [Multiset.card_add, Multiset.card_singleton] at hcard
    have hm2 : m.2 = 0 := Multiset.card_eq_zero.1 (by omega)
    rw [hm2, zero_add, Multiset.singleton_inj] at hC
    subst hC
    exact ⟨hm2, hLLJ⟩
  · rintro ⟨hm2, hLLJ⟩
    exact ⟨A, by simp [hm2], hLLJ⟩

private lemma okada_ill (A : ILL.Formula α) :
    (({A}, 0) ∈ ((embed A).qeval (okV (α := α))).val) ∧
      (((embed A).qeval (okV (α := α))).val ⊆ perp {(0, {A})}) := by
  induction A with
  | var x =>
    refine ⟨?_, Set.Subset.rfl⟩
    rw [embed, Formula.qeval, okV, mem_perp_singleton_iff]
    exact ⟨rfl, LLJ.id _⟩
  | top =>
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases hz (0 : PhaseM α) (Set.mem_singleton _) with ⟨C, hC, hLLJ⟩
      refine ⟨C, by simpa using hC, ?_⟩
      simpa [add_comm] using LLJ.topL hLLJ
    · intro m hm
      apply hm (0, {Formula.top})
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact ⟨Formula.top, by simp, LLJ.topR⟩
  | tensor A₁ A₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · exact subset_perp_perp ⟨({A₁}, 0), ih₁.1, ({A₂}, 0), ih₂.1, by simp⟩
    · intro m hm
      apply hm (0, {Formula.tensor A₁ A₂})
      rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨hx2, hxLLJ⟩ := (mem_perp_singleton_iff x A₁).1 (ih₁.2 hx)
      obtain ⟨hy2, hyLLJ⟩ := (mem_perp_singleton_iff y A₂).1 (ih₂.2 hy)
      exact ⟨Formula.tensor A₁ A₂, by simp [hx2, hy2], LLJ.tensorR hxLLJ hyLLJ⟩
  | «with» A₁ A₂ ih₁ ih₂ =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply ((embed A₁).qeval okV).closed
      intro z hz
      rcases hz ({A₁}, 0) ih₁.1 with ⟨C, hC, hLLJ⟩
      refine ⟨C, by simpa using hC, ?_⟩
      simpa [add_comm] using LLJ.withL₁ A₂ (by simpa using hLLJ)
    · apply ((embed A₂).qeval okV).closed
      intro z hz
      rcases hz ({A₂}, 0) ih₂.1 with ⟨C, hC, hLLJ⟩
      refine ⟨C, by simpa using hC, ?_⟩
      simpa [add_comm] using LLJ.withL₂ A₁ (by simpa using hLLJ)
    · intro m ⟨hm₁, hm₂⟩
      rw [mem_perp_singleton_iff]
      obtain ⟨hm2, h1⟩ := (mem_perp_singleton_iff m A₁).1 (ih₁.2 hm₁)
      obtain ⟨_, h2⟩ := (mem_perp_singleton_iff m A₂).1 (ih₂.2 hm₂)
      exact ⟨hm2, LLJ.withR h1 h2⟩
  | plus A₁ A₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · intro z hz
      have h1 := hz ({A₁}, 0) (Or.inl ih₁.1)
      have h2 := hz ({A₂}, 0) (Or.inr ih₂.1)
      rcases h1 with ⟨C₁, hC₁, hLLJ₁⟩
      rcases h2 with ⟨C₂, hC₂, hLLJ₂⟩
      have hCeq : C₁ = C₂ := by
        have := hC₁.symm.trans hC₂
        simpa [add_zero] using this
      subst hCeq
      refine ⟨C₁, by simpa using hC₁, ?_⟩
      simpa [add_comm] using LLJ.plusL (by simpa [add_comm] using hLLJ₁)
        (by simpa [add_comm] using hLLJ₂)
    · intro m hm
      apply hm (0, {Formula.plus A₁ A₂})
      rintro z (hz | hz)
      · obtain ⟨hz2, hzLLJ⟩ := (mem_perp_singleton_iff z A₁).1 (ih₁.2 hz)
        exact ⟨Formula.plus A₁ A₂, by simp [hz2], LLJ.plusR₁ A₂ hzLLJ⟩
      · obtain ⟨hz2, hzLLJ⟩ := (mem_perp_singleton_iff z A₂).1 (ih₂.2 hz)
        exact ⟨Formula.plus A₁ A₂, by simp [hz2], LLJ.plusR₂ A₁ hzLLJ⟩
  | limp A B ihA ihB =>
    simp only [embed, ILLe.Formula.limp, Formula.qeval]
    change ({Formula.limp A B}, 0) ∈ (lneg (lneg (lneg ((embed A).qeval okV)) *
        lneg ((embed B).qeval okV))).val ∧
      (lneg (lneg (lneg ((embed A).qeval okV)) * lneg ((embed B).qeval okV))).val ⊆
        perp {(0, {Formula.limp A B})}
    rw [lneg_lneg]
    have hL : ∀ (X : PhaseLLJ α), (lneg X).val = perp X.val := fun X => by
      change (CommQuantale.limp X (dualP α)).val = perp X.val
      rw [PhaseLLJ.limp_dualP]
    rw [hL, hL]
    refine ⟨?_, ?_⟩
    · change ({Formula.limp A B}, 0) ∈ perp (perp (perp (setAdd ((embed A).qeval okV).val
        (perp ((embed B).qeval okV).val))))
      rw [perp_perp_perp]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨hx2, hxLLJ⟩ := (mem_perp_singleton_iff x A).1 (ihA.2 hx)
      obtain ⟨C, hC, hyLLJ⟩ := hy ({B}, 0) ihB.1
      have hC' : y.2 = {C} := by simpa using hC
      refine ⟨C, by simp [hx2, hC'], ?_⟩
      have hLimp := LLJ.limpL hxLLJ (by simpa [add_comm] using hyLLJ)
      simpa [add_assoc, add_left_comm, add_comm] using hLimp
    · intro m hm
      rw [mem_perp_singleton_iff]
      have hxy : (({A}, 0) + (0, {B}) : PhaseM α) ∈
          perp (perp (setAdd ((embed A).qeval okV).val (perp ((embed B).qeval okV).val))) :=
        subset_perp_perp ⟨({A}, 0), ihA.1, (0, {B}), fun x hx => by
          rw [add_comm]; exact ihB.2 hx (0, {B}) rfl, rfl⟩
      obtain ⟨C, hC, hLLJ⟩ := hm _ hxy
      have hm2_card := congrArg Multiset.card hC
      simp only [Prod.snd_add, add_zero, Multiset.card_add, Multiset.card_singleton] at hm2_card
      have hm2 : m.2 = 0 := Multiset.card_eq_zero.1 (by omega)
      rw [Prod.snd_add, hm2, zero_add, add_zero, Multiset.singleton_inj] at hC
      subst hC
      exact ⟨hm2, LLJ.limpR (by simpa [add_comm] using hLLJ)⟩
  | bang A ih =>
    refine ⟨?_, ?_⟩
    · apply subset_perp_perp
      refine ⟨?_, {A}, by simp⟩
      apply ((embed A).qeval okV).closed
      intro z hz
      rcases hz ({A}, 0) ih.1 with ⟨C, hC, hLLJ⟩
      refine ⟨C, by simpa using hC, ?_⟩
      simpa [add_comm] using LLJ.bangD (by simpa using hLLJ)
    · intro m hm
      apply hm (0, {Formula.bang A})
      rintro _ ⟨hmA, Δ, rfl⟩
      obtain ⟨_, hLLJ⟩ := (mem_perp_singleton_iff (Δ.map .bang, 0) A).1 (ih.2 hmA)
      exact ⟨Formula.bang A, by simp, LLJ.bangR hLLJ⟩

private lemma prod_mem_okada (Δ : Multiset (ILL.Formula α)) :
    (Δ, 0) ∈ (((Δ.map embed).map (Formula.qeval (okV (α := α)))).prod).val := by
  induction Δ using Multiset.induction_on with
  | empty => exact subset_perp_perp (Set.mem_singleton _)
  | cons a Δ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact subset_perp_perp ⟨({a}, 0), (okada_ill a).1, (Δ, 0), ih, by simp⟩

/-- **Conservativity of `ILC` (`ι = false`) over `LLJ`**:
if `ILC false (Δ.map embed) (optMs (C.map embed))` is provable, then `LLJ Δ C` is provable. -/
theorem ILC_false_to_LLJ {Δ : Multiset (ILL.Formula α)} {C : Option (ILL.Formula α)}
    (h : ILC false (Δ.map embed) (optMs (C.map embed))) : LLJ Δ C := by
  have hcard : (optMs C).card = 1 := by
    have h' : ILC false (Δ.map embed) ((optMs C).map embed) := by
      simpa [optMs_map] using h
    exact ILC_false_card_eq_one h'
  rcases C with _ | B
  · simp at hcard
  · have hs := ILC.sound_girardQuantale (Q := PhaseLLJ α) (okV (α := α)) h
    unfold QValid at hs
    simp only [optMs_some, Option.map_some, Multiset.map_singleton, Multiset.prod_singleton] at hs
    have hB : (0, {B}) ∈ (lneg ((embed B).qeval (okV (α := α)))).val := by
      change (0, {B}) ∈ (CommQuantale.limp ((embed B).qeval okV) (dualP α)).val
      rw [PhaseLLJ.limp_dualP]
      intro x hx
      rw [add_comm]
      exact (okada_ill B).2 hx (0, {B}) rfl
    have hprod : ((Δ, 0) + (0, {B}) : PhaseM α) ∈
        (((Δ.map embed).map (Formula.qeval (okV (α := α)))).prod *
          lneg ((embed B).qeval (okV (α := α)))).val :=
      subset_perp_perp ⟨(Δ, 0), prod_mem_okada Δ, (0, {B}), hB, rfl⟩
    obtain ⟨C', hC', hLLJ⟩ := hs hprod
    have hBeq : B = C' := by simpa using hC'
    subst hBeq
    simpa using hLLJ

/-- **`ILC` (`ι = false`) is a conservative extension of `LLJ`** (without cut-elimination). -/
theorem ilcConservative_false : ILCConservative (α := α) false :=
  ⟨fun Δ C => ⟨LLJ.toILC false, ILC_false_to_LLJ⟩, fun _ _ h => (ILC_false_card_eq_one h).le⟩

end ILL

namespace IL

/-- **Unconditional Girard translation of `LJ` into `LLJ`** (for `ff`-free formulas). -/
theorem LJ.toLLJ {Δ : Multiset (IL.Formula α)} {C : Option (IL.Formula α)} (h : LJ Δ C)
    {Δ' : Multiset (ILL.Formula α)} {C' : Option (ILL.Formula α)}
    (hΔ : Multiset.Rel (fun A B => girard A = some B) Δ Δ')
    (hC : Option.Rel (fun A B => girard A = some B) C C') :
    ILL.LLJ (Δ'.map .bang) C' :=
  LJ.toLLJ_of_conservative false ILL.ilcConservative_false h hΔ hC

/-- **Unconditional Girard translation of minimal `LJm` into `LLJ`** (for `ff`-free formulas). -/
theorem LJm.toLLJ {Δ : Multiset (IL.Formula α)} {C : Option (IL.Formula α)} (h : LJm Δ C)
    {Δ' : Multiset (ILL.Formula α)} {C' : Option (ILL.Formula α)}
    (hΔ : Multiset.Rel (fun A B => girard A = some B) Δ Δ')
    (hC : Option.Rel (fun A B => girard A = some B) C C') :
    ILL.LLJ (Δ'.map .bang) C' :=
  LJm.toLLJ_of_conservative false ILL.ilcConservative_false h hΔ hC

end IL

/-! ## Counterexample: `ILC false` is NOT conservative for `ILe.INC` (`¬ UnlinConservative false`) -/

namespace ILe

open ILLe GirardQuantale

private def pole3 : Set (Fin 3) := {1}

private def perp3 (X : Set (Fin 3)) : Set (Fin 3) := { m | ∀ x ∈ X, m + x = 1 }

private def setAdd3 (S T : Set (Fin 3)) : Set (Fin 3) := { z | ∃ x ∈ S, ∃ y ∈ T, z = x + y }

private lemma subset_perp3_perp3 {X : Set (Fin 3)} : X ⊆ perp3 (perp3 X) :=
  fun x hx m hm => by rw [add_comm]; exact hm x hx

private lemma perp3_anti {X Y : Set (Fin 3)} (h : X ⊆ Y) : perp3 Y ⊆ perp3 X :=
  fun m hm x hx => hm x (h hx)

private lemma perp3_perp3_mono {X Y : Set (Fin 3)} (h : X ⊆ Y) :
    perp3 (perp3 X) ⊆ perp3 (perp3 Y) :=
  perp3_anti (perp3_anti h)

private lemma perp3_perp3_perp3 (X : Set (Fin 3)) : perp3 (perp3 (perp3 X)) = perp3 X :=
  Set.Subset.antisymm (perp3_anti subset_perp3_perp3) subset_perp3_perp3

private lemma perp3_setAdd_right (S T : Set (Fin 3)) :
    perp3 (setAdd3 S (perp3 (perp3 T))) = perp3 (setAdd3 S T) := by
  apply Set.Subset.antisymm
  · exact perp3_anti (fun z ⟨x, hx, y, hy, hz⟩ => ⟨x, hx, y, subset_perp3_perp3 hy, hz⟩)
  · intro m hm z ⟨x, hx, y, hy, hz⟩
    rw [hz, ← add_assoc]
    have hx' : m + x ∈ perp3 T := fun t ht => by
      rw [add_assoc]; exact hm _ ⟨x, hx, t, ht, rfl⟩
    rw [← perp3_perp3_perp3 T] at hx'
    exact hx' y hy

private lemma perp3_setAdd_left (S T : Set (Fin 3)) :
    perp3 (setAdd3 (perp3 (perp3 S)) T) = perp3 (setAdd3 S T) := by
  have comm : ∀ A B : Set (Fin 3), setAdd3 A B = setAdd3 B A := fun A B => by
    ext z; constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;> exact ⟨y, hy, x, hx, add_comm _ _⟩
  rw [comm, perp3_setAdd_right, comm]

private structure Phase3 where
  val : Set (Fin 3)
  closed : perp3 (perp3 val) ⊆ val

private namespace Phase3

@[ext] lemma ext {a b : Phase3} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

instance : CompleteLattice Phase3 where
  le a b := a.val ⊆ b.val
  sup a b := ⟨perp3 (perp3 (a.val ∪ b.val)), (perp3_perp3_perp3 _).subset⟩
  inf a b := ⟨a.val ∩ b.val, fun _ h =>
    ⟨a.closed (perp3_perp3_mono Set.inter_subset_left h),
     b.closed (perp3_perp3_mono Set.inter_subset_right h)⟩⟩
  top := ⟨Set.univ, Set.subset_univ _⟩
  bot := ⟨∅, by
    rw [show perp3 (∅ : Set (Fin 3)) = Set.univ from by ext; simp [perp3]]
    intro m hm
    have := hm (-m) trivial
    simp at this⟩
  sSup S := ⟨perp3 (perp3 (⋃ X ∈ S, X.val)), (perp3_perp3_perp3 _).subset⟩
  sInf S := ⟨⋂ X ∈ S, X.val, fun _ h =>
    Set.mem_iInter₂.2 fun X hX => X.closed (perp3_perp3_mono (Set.biInter_subset_of_mem hX) h)⟩
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := ext (Set.Subset.antisymm h₁ h₂)
  le_sup_left _ _ := Set.subset_union_left.trans subset_perp3_perp3
  le_sup_right _ _ := Set.subset_union_right.trans subset_perp3_perp3
  sup_le _ _ c h₁ h₂ := (perp3_perp3_mono (Set.union_subset h₁ h₂)).trans c.closed
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _
  le_sSup _ X hX := (Set.subset_biUnion_of_mem hX).trans subset_perp3_perp3
  sSup_le S c hc := (perp3_perp3_mono (Set.iUnion₂_subset hc)).trans c.closed
  sInf_le _ X hX := Set.biInter_subset_of_mem hX
  le_sInf _ _ hc := Set.subset_iInter₂ hc

instance : CommMonoid Phase3 where
  mul a b := ⟨perp3 (perp3 (setAdd3 a.val b.val)), (perp3_perp3_perp3 _).subset⟩
  one := ⟨{0}, by
    have h1 : perp3 ({0} : Set (Fin 3)) = {1} := by ext m; simp [perp3]
    have h2 : perp3 ({1} : Set (Fin 3)) = {0} := by
      ext m; simp only [perp3, Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]
      decide +revert
    rw [h1, h2]⟩
  mul_assoc a b c := by
    apply ext
    change perp3 (perp3 (setAdd3 (perp3 (perp3 (setAdd3 a.val b.val))) c.val)) =
      perp3 (perp3 (setAdd3 a.val (perp3 (perp3 (setAdd3 b.val c.val)))))
    rw [congrArg perp3 (perp3_setAdd_left _ _), congrArg perp3 (perp3_setAdd_right _ _)]
    congr 2
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩
      exact ⟨x, hx, y + w, ⟨y, hy, w, hw, rfl⟩, add_assoc x y w⟩
    · rintro ⟨x, hx, _, ⟨y, hy, w, hw, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, w, hw, (add_assoc x y w).symm⟩
  one_mul a := by
    apply ext
    have h0 : setAdd3 ({0} : Set (Fin 3)) a.val = a.val := by ext z; simp [setAdd3]
    change perp3 (perp3 (setAdd3 {0} a.val)) = a.val
    rw [h0]
    exact Set.Subset.antisymm a.closed subset_perp3_perp3
  mul_one a := by
    apply ext
    have h0 : setAdd3 a.val ({0} : Set (Fin 3)) = a.val := by ext z; simp [setAdd3]
    change perp3 (perp3 (setAdd3 a.val {0})) = a.val
    rw [h0]
    exact Set.Subset.antisymm a.closed subset_perp3_perp3
  mul_comm a b := by
    apply ext
    change perp3 (perp3 (setAdd3 a.val b.val)) = perp3 (perp3 (setAdd3 b.val a.val))
    congr 2
    ext z
    constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;> exact ⟨y, hy, x, hx, add_comm _ _⟩

private lemma mul_mono_right {a b : Phase3} (x : Phase3) (h : a ≤ b) : x * a ≤ x * b :=
  perp3_perp3_mono fun _ ⟨u, hu, v, hv, hz⟩ => ⟨u, hu, v, h hv, hz⟩

instance : CommQuantale Phase3 where
  mul_sSup_distrib x S := by
    apply le_antisymm
    · change perp3 (perp3 (setAdd3 x.val (perp3 (perp3 (⋃ Y ∈ S, Y.val))))) ≤ _
      rw [congrArg perp3 (perp3_setAdd_right _ _)]
      have hsub : setAdd3 x.val (⋃ Y ∈ S, Y.val) ⊆ ⋃ Y ∈ S, (x * Y).val := by
        rintro z ⟨u, hu, v, hv, rfl⟩
        simp only [Set.mem_iUnion, exists_prop] at hv ⊢
        obtain ⟨Y, hY, hvY⟩ := hv
        exact ⟨Y, hY, subset_perp3_perp3 ⟨u, hu, v, hvY, rfl⟩⟩
      exact (perp3_perp3_mono hsub).trans (sSup_le _ _ fun Y hY => le_iSup₂_of_le Y hY le_rfl)
    · exact iSup₂_le fun Y hY => mul_mono_right x (le_sSup hY)

private def dual3 : Phase3 := ⟨{1}, by
  have h1 : perp3 ({1} : Set (Fin 3)) = {0} := by
    ext m; simp only [perp3, Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]; decide +revert
  have h2 : perp3 ({0} : Set (Fin 3)) = {1} := by ext m; simp [perp3]
  rw [h1, h2]⟩

private lemma limp_dual3 (a : Phase3) :
    CommQuantale.limp a dual3 = ⟨perp3 a.val, (perp3_perp3_perp3 _).subset⟩ := by
  apply le_antisymm
  · apply sSup_le
    intro z hz m hm
    exact hz (subset_perp3_perp3 ⟨m, hm, m, hm, rfl⟩) |> fun _ => by
      have : z.val ⊆ perp3 a.val := fun u hu v hv => hz (subset_perp3_perp3 ⟨u, hu, v, hv, rfl⟩)
      exact this hm
  · refine le_sSup ?_
    have hsub : setAdd3 (perp3 a.val) a.val ⊆ {1} := by
      rintro _ ⟨x, hx, y, hy, rfl⟩; exact hx y hy
    exact (perp3_perp3_mono hsub).trans dual3.closed

instance : GirardQuantale Phase3 where
  dualizing := dual3
  lneg_lneg' a := by
    rw [limp_dual3, limp_dual3]
    exact ext (Set.Subset.antisymm a.closed subset_perp3_perp3)

instance : Exponential Phase3 where
  bang X := if (0 : Fin 3) ∈ X.val then 1 else ⊥
  bang_mono a b h := by
    split_ifs with ha hb
    · exact le_rfl
    · exact absurd (h ha) hb
    · exact bot_le
    · exact bot_le
  bang_le X := by
    split_ifs with hX
    · exact Set.singleton_subset_iff.2 hX
    · exact bot_le
  bang_le_bang_bang X := by
    split_ifs with hX
    · have h0 : (0 : Fin 3) ∈ (1 : Phase3).val := rfl
      simp [h0]
    · exact bot_le
  bang_inf X Y := by
    by_cases hX : (0 : Fin 3) ∈ X.val <;> by_cases hY : (0 : Fin 3) ∈ Y.val
    · have hXY : (0 : Fin 3) ∈ (X ⊓ Y).val := ⟨hX, hY⟩
      simp [hX, hY, hXY]
    · have hXY : (0 : Fin 3) ∉ (X ⊓ Y).val := fun h => hY h.2
      simp [hX, hY, hXY, CommQuantale.mul_bot]
    · have hXY : (0 : Fin 3) ∉ (X ⊓ Y).val := fun h => hX h.1
      simp [hX, hY, hXY, CommQuantale.bot_mul]
    · have hXY : (0 : Fin 3) ∉ (X ⊓ Y).val := fun h => hX h.1
      simp [hX, hY, hXY, CommQuantale.bot_mul]
  bang_top := by
    have h0 : (0 : Fin 3) ∈ (⊤ : Phase3).val := trivial
    simp [h0]

private def p3Two : Phase3 := ⟨{2}, by
  have h : perp3 ({2} : Set (Fin 3)) = {2} := by
    ext m; simp only [perp3, Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]; decide +revert
  rw [h, h]⟩

end Phase3

/-- **`ILC false` does NOT characterize `ILe.INC` under unlinearisation**:
`?X, ?Y ⊢ ?(X & Y)` is provable in `INC`, but its translation `!(?X), !(?Y) ⊢ ?(X & Y)` is
not provable in `ILC false`. (Witnesses why `!?L^{!?}` of `ILC_ι` / `ILC_ρ` is needed.) -/
theorem not_unlinConservative_false {x y : α} (hxy : x ≠ y) :
    ¬ UnlinConservative (α := α) false := by
  classical
  intro hcons
  have hINC : INC {.wn (.var x), .wn (.var y)} {.wn (.with (.var x) (.var y))} := by
    have h1 : INC {.var y, .var x} {.var x} := INC.weakL (.var y) (INC.id (.var x))
    have h2 : INC {.var x, .var y} {.var y} := INC.weakL (.var x) (INC.id (.var y))
    have h3 : INC {.var x, .var y} {.with (.var x) (.var y)} :=
      INC.withR (Γ := 0) (h1.cast' (Multiset.cons_swap _ _ _) rfl) h2
    have h4 : INC {.var x, .var y} {.wn (.with (.var x) (.var y))} :=
      INC.wnD (Γ := 0) h3
    have h5 : INC {.wn (.var x), .var y} {.wn (.with (.var x) (.var y))} :=
      INC.wnL (Γ := {.with (.var x) (.var y)}) h4
    exact INC.wnL (Γ := {.with (.var x) (.var y)}) (h5.cast' (Multiset.cons_swap _ _ _) rfl)
  have hILC := (hcons _ _).1 hINC
  unfold Unlinearisation at hILC
  let v : α → Phase3 := fun z => if z = x then 1 else Phase3.p3Two
  have hs := ILC.sound_girardQuantale v hILC
  unfold QValid at hs
  have hperp1 : (perp3 ({1} : Set (Fin 3))) = {0} := by
    ext m; simp only [perp3, Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]; decide +revert
  have hperp0 : (perp3 ({0} : Set (Fin 3))) = {1} := by ext m; simp [perp3]
  have hperp2 : (perp3 ({2} : Set (Fin 3))) = {2} := by
    ext m; simp only [perp3, Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]; decide +revert
  have hperpE : (perp3 (∅ : Set (Fin 3))) = Set.univ := by ext; simp [perp3]
  have hx : ((T (.wn (.var x))).bang.qeval v) = 1 := by
    simp only [T, ILLe.Formula.qeval, v, ↓reduceIte, lneg, Phase3.limp_dual3]
    apply Phase3.ext
    change (if (0 : Fin 3) ∈ perp3 (if (0 : Fin 3) ∈ perp3 ({0} : Set (Fin 3)) then ({0} : Set (Fin 3)) else ∅) then ({0} : Set (Fin 3)) else ∅) = {0}
    rw [hperp0]
    have h01 : (0 : Fin 3) ∉ ({1} : Set (Fin 3)) := by decide
    simp [h01, hperpE]
  have hy : ((T (.wn (.var y))).bang.qeval v) = 1 := by
    simp only [T, ILLe.Formula.qeval, v, hxy.symm, ↓reduceIte, lneg, Phase3.limp_dual3]
    apply Phase3.ext
    change (if (0 : Fin 3) ∈ perp3 (if (0 : Fin 3) ∈ perp3 ({2} : Set (Fin 3)) then ({0} : Set (Fin 3)) else ∅) then ({0} : Set (Fin 3)) else ∅) = {0}
    rw [hperp2]
    have h02 : (0 : Fin 3) ∉ ({2} : Set (Fin 3)) := by decide
    simp [h02, hperpE]
  have hxy_eval : lneg ((T (.wn (.with (.var x) (.var y)))).qeval v) = 1 := by
    simp only [T, ILLe.Formula.qeval, v, ↓reduceIte, hxy.symm, lneg, lneg_lneg]
    apply Phase3.ext
    change (if (0 : Fin 3) ∈ perp3 (({0} : Set (Fin 3)) ∩ {2}) then ({0} : Set (Fin 3)) else ∅) = {0}
    have hinter : ({0} : Set (Fin 3)) ∩ {2} = ∅ := by ext z; simp; rintro rfl; decide
    rw [hinter, hperpE]
    simp
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero,
    mul_one, T] at hs
  rw [hx, hy, hxy_eval] at hs
  have h0_mem : (0 : Fin 3) ∈ (1 * 1 * 1 : Phase3).val := by simp; rfl
  have hbad := hs h0_mem
  change (0 : Fin 3) ∈ ({1} : Set (Fin 3)) at hbad
  exact absurd hbad (by decide)

end ILe

end
