import Mathlib

/-!
Klanderman, Lewis, Monson, Shibata and Van Niel, arXiv:2511.13439v2,
Conjecture 4.2, p. 15. The definitions follow §§2.1 and 2.3.
Adapted from TrureTuring at 60e05b8f00446405fcf3d4251896a4c004852ef7.
-/

universe u

/-- Definition 2.1 on the subgroup lattice of G. -/
structure Klanderman42.TransferSystem (G : Type u) [Group G] where
  rel : Subgroup G → Subgroup G → Prop
  refines : ∀ {K H}, rel K H → K ≤ H
  refl : ∀ H, rel H H
  trans : ∀ {K H L}, rel K H → rel H L → rel K L
  restrict : ∀ {K H L}, rel K H → L ≤ H → rel (K ⊓ L) L
  conjugate : ∀ (g : G) {K H}, rel K H →
    rel (K.map (MulAut.conj g).toMonoidHom) (H.map (MulAut.conj g).toMonoidHom)

variable {G : Type u} [Group G]

/-- Inclusion of the arrow relations. -/
def Klanderman42.Extends (T U : Klanderman42.TransferSystem G) : Prop :=
  ∀ K H, T.rel K H → U.rel K H

/-- Definition 2.14 for the ordered pair (T, U). -/
def Klanderman42.Compatible (T U : Klanderman42.TransferSystem G) : Prop :=
  Klanderman42.Extends T U ∧ ∀ A B C : Subgroup G, B ≤ A → C ≤ A →
    T.rel B A → U.rel (B ⊓ C) B → U.rel C A

/-- Definition 2.15. -/
def Klanderman42.Saturated (T : Klanderman42.TransferSystem G) : Prop :=
  ∀ L K H : Subgroup G, L ≤ K → K ≤ H → T.rel L H → T.rel K H

/-- The arrow relation of the least saturated extension in Definition 2.16. -/
def Klanderman42.hull (T : Klanderman42.TransferSystem G) (K H : Subgroup G) : Prop :=
  ∀ U : Klanderman42.TransferSystem G,
    Klanderman42.Saturated U → Klanderman42.Extends T U → U.rel K H

/-- Definition 2.17 with equality of arrow relations. -/
def Klanderman42.LesserSimplyPaired (T : Klanderman42.TransferSystem G) : Prop :=
  ∀ U : Klanderman42.TransferSystem G, Klanderman42.Compatible T U →
    (∀ K H, U.rel K H ↔ Klanderman42.hull T K H) ∨ (∀ K H, U.rel K H ↔ K ≤ H)

/-- The underlying undirected graph of the transfer arrows between distinct subgroups. -/
def Klanderman42.arrowGraph (T : Klanderman42.TransferSystem G) : SimpleGraph (Subgroup G) where
  Adj K H := K ≠ H ∧ (T.rel K H ∨ T.rel H K)
  symm := ⟨by
    intro K H h
    exact ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨by intro K h; exact h.1 rfl⟩

/-- Exactly two connected components, represented by the trivial and whole subgroups. -/
def Klanderman42.TwoComponents (T : Klanderman42.TransferSystem G) : Prop :=
  (Klanderman42.arrowGraph T).connectedComponentMk ⊥ ≠
      (Klanderman42.arrowGraph T).connectedComponentMk ⊤ ∧
  ∀ c : (Klanderman42.arrowGraph T).ConnectedComponent,
    c = (Klanderman42.arrowGraph T).connectedComponentMk ⊥ ∨
    c = (Klanderman42.arrowGraph T).connectedComponentMk ⊤

/-- The only arrow incident to the whole subgroup is its identity arrow. -/
def Klanderman42.TopIsolated (T : Klanderman42.TransferSystem G) : Prop :=
  ∀ H, T.rel H ⊤ ∨ T.rel ⊤ H → H = ⊤

private def Klanderman42.completeSystem (G : Type u) [Group G] :
    Klanderman42.TransferSystem G where
  rel := (· ≤ ·)
  refines := by intro K H h; exact h
  refl _ := le_rfl
  trans := le_trans
  restrict _ _ := inf_le_right
  conjugate := by intro g K H h; exact Subgroup.map_mono h

/-- The intersection of all transfer systems containing T and the arrow from bottom to top. -/
def Klanderman42.generated (T : Klanderman42.TransferSystem G) : Klanderman42.TransferSystem G where
  rel K H := ∀ U : Klanderman42.TransferSystem G,
    Klanderman42.Extends T U → U.rel ⊥ ⊤ → U.rel K H
  refines := by
    intro K H h
    exact h (Klanderman42.completeSystem G) (fun _ _ h => T.refines h) bot_le
  refl H U _ _ := U.refl H
  trans h₁ h₂ U hT he := U.trans (h₁ U hT he) (h₂ U hT he)
  restrict h hL U hT he := U.restrict (h U hT he) hL
  conjugate := by
    intro g K H h U hT he
    exact U.conjugate g (h U hT he)

/-- Conjecture 4.2 with both conclusions. -/
def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (T : Klanderman42.TransferSystem G),
    Klanderman42.TwoComponents T → Klanderman42.TopIsolated T →
      ¬ Klanderman42.LesserSimplyPaired T ∧ Klanderman42.Compatible T (Klanderman42.generated T)
