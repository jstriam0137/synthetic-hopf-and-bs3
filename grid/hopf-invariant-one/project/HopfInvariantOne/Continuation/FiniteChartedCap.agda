{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.FiniteChartedCap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Continuation.BinaryDualTranspose as Transpose using (Dual)

-- A cochain map to a shifted dual complex determines a chain cap when
-- the left chain rows have finite binary coordinates.
module At (S T P Q : ℕ → AbGroup ℓ-zero) (I : ℕ → Type₀) (finite : ∀ p → isFinSet (I p))
  (points : ∀ p → AbGroupEquiv (T p) (ΠAbGroup {X = I p} (λ _ → Scalars)))
  (A : ∀ p → AbGroupEquiv (P p) (Dual (T p))) (B : ∀ p → AbGroupEquiv (Q p) (Dual (S p)))
  (cup : ∀ p → AbGroupHom (P p) (Q p)) where
  private
    module Row (p : ℕ) where
      dual : AbGroupHom (Dual (T p)) (Dual (S p))
      dual = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (A p)))
        (compGroupHom (cup p) (GroupEquiv→GroupHom (B p)))
      module V = Transpose.At.Along (I p) (finite p) (T p) (points p) (S p) dual using (cap; paired)
  abstract
    reduced : ∀ p → AbGroupHom (S p) (T p)
    reduced p = Row.V.cap p
    paired : (p : ℕ) (u : P p .fst) (z : S p .fst) → A p .fst .fst u .fst (reduced p .fst z)
      ≡ B p .fst .fst (cup p .fst u) .fst z
    paired p u z = Row.V.paired p z (A p .fst .fst u)
      ∙ cong (λ a → B p .fst .fst (cup p .fst a) .fst z) (retEq (A p .fst) u)
  full : ∀ p → AbGroupHom (dirProdAb (S p) (S (suc p))) (dirProdAb (T p) (T (suc p)))
  full p .fst (x , y) = reduced p .fst x , reduced (suc p) .fst y
  full p .snd = makeIsGroupHom λ x y t → IsGroupHom.pres· (reduced p .snd) (x .fst) (y .fst) t ,
    IsGroupHom.pres· (reduced (suc p) .snd) (x .snd) (y .snd) t
  module Cycle
    (ds : ∀ p → AbGroupHom (S (suc p)) (S p)) (dt : ∀ p → AbGroupHom (T (suc p)) (T p))
    (dp : ∀ p → AbGroupHom (P p) (P (suc p))) (dq : ∀ p → AbGroupHom (Q p) (Q (suc p)))
    (adjp : ∀ p u → A (suc p) .fst .fst (dp p .fst u) ≡ compGroupHom (dt p) (A p .fst .fst u))
    (adjq : ∀ p u → B (suc p) .fst .fst (dq p .fst u) ≡ compGroupHom (ds p) (B p .fst .fst u))
    (commute : ∀ p u → dq p .fst (cup p .fst u) ≡ cup (suc p) .fst (dp p .fst u))
    (separate : ∀ p (x y : T p .fst) → ((f : Dual (T p) .fst) → f .fst x ≡ f .fst y) → x ≡ y) where
    abstract
      chain : (p : ℕ) (z : S (suc p) .fst) → dt p .fst (reduced (suc p) .fst z) ≡ reduced p .fst (ds p .fst z)
      chain p z = separate p x y λ f → let eq = secEq (A p .fst) f in
        cong (λ h → h .fst x) (sym eq) ∙ test (invEq (A p .fst) f) ∙ cong (λ h → h .fst y) eq
        where
        x y : T p .fst
        x = dt p .fst (reduced (suc p) .fst z)
        y = reduced p .fst (ds p .fst z)
        test : (u : P p .fst) → A p .fst .fst u .fst x ≡ A p .fst .fst u .fst y
        test u = cong (λ h → h .fst (reduced (suc p) .fst z)) (sym (adjp p u))
          ∙ paired (suc p) (dp p .fst u) z
          ∙ cong (λ a → B (suc p) .fst .fst a .fst z) (sym (commute p u))
          ∙ cong (λ h → h .fst z) (adjq p (cup p .fst u))
          ∙ sym (paired p u (ds p .fst z))
      second : (p : ℕ) (x : S (suc p) .fst) (y : S (suc (suc p)) .fst) →
        AbGroupStr._+_ (T (suc p) .snd) (reduced (suc p) .fst x) (dt (suc p) .fst (reduced (suc (suc p)) .fst y))
        ≡ reduced (suc p) .fst (AbGroupStr._+_ (S (suc p) .snd) x (ds (suc p) .fst y))
      second p x y = cong (AbGroupStr._+_ (T (suc p) .snd) (reduced (suc p) .fst x)) (chain (suc p) y)
        ∙ sym (IsGroupHom.pres· (reduced (suc p) .snd) x (ds (suc p) .fst y))
