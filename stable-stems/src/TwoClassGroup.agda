{-# OPTIONS --safe --cubical --guardedness #-}
module TwoClassGroup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection
  using (isSurjection; isEmbedding×isSurjection→isEquiv)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupEquiv; GroupIso→GroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤGroup/2≅Bool)

-- Coverage is enough for the exponent bound, even if a is the unit.
-- The nonzero hypothesis enters only when constructing the isomorphism.
module Covered (G : Group₀) (a : fst G)
  (choose : (x : fst G) → PT.∥ (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ a) ∥₁) where
  open GroupStr (snd G)

  abstract
    square : a · a ≡ 1g
    square = PT.rec (is-set _ _)
      (λ { (inl p) → p
         ; (inr p) → p ∙ GroupTheory.·CancelL G a (p ∙ sym (·IdR a)) })
      (choose (a · a))

    -- This right-associated product computes as the second power.
    exponent-two : (x : fst G) → x · (x · 1g) ≡ 1g
    exponent-two x = cong (x ·_) (·IdR x) ∙ PT.rec (is-set _ _)
      (λ { (inl p) → cong (λ z → z · z) p ∙ ·IdR 1g
         ; (inr p) → cong (λ z → z · z) p ∙ square }) (choose x)

    -- A new choice of representative may be specified on the target.
    image : {H : Group₀} (e : GroupEquiv G H) (b : fst H) → fst (fst e) a ≡ b →
      (y : fst H) → PT.∥ (y ≡ GroupStr.1g (snd H)) ⊎ (y ≡ b) ∥₁
    image e b mark y =
      let f = fst (fst e)
          back = sym (secEq (fst e) y)
      in PT.map (λ
      { (inl p) → inl (back ∙ cong f p ∙ IsGroupHom.pres1 (snd e))
      ; (inr p) → inr (back ∙ cong f p ∙ mark) }) (choose (invEq (fst e) y))

module At (G : Group₀) (a : fst G) (nonzero : a ≡ GroupStr.1g (snd G) → ⊥)
  (choose : (x : fst G) → PT.∥ (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ a) ∥₁) where

  private
    module P = GroupStr (snd G)
    open Covered G a choose using (square)

    read : Bool → fst G
    read true = P.1g
    read false = a

    inj : {x y : Bool} → read x ≡ read y → x ≡ y
    inj {false} {false} _ = refl
    inj {false} {true} p = Empty.rec (nonzero p)
    inj {true} {false} p = Empty.rec (nonzero (sym p))
    inj {true} {true} _ = refl

    onto : isSurjection read
    onto x = PT.map (λ { (inl p) → true , sym p ; (inr p) → false , sym p }) (choose x)

    fromBool : GroupEquiv BoolGroup G
    fst fromBool = read , isEmbedding×isSurjection→isEquiv (injEmbedding P.is-set inj , onto)
    snd fromBool = makeIsGroupHom λ
      { false false → sym square
      ; false true → sym (P.·IdR a)
      ; true y → sym (P.·IdL (read y)) }

  equivalence : GroupEquiv (ℤGroup/ 2) G
  equivalence = compGroupEquiv (GroupIso→GroupEquiv ℤGroup/2≅Bool) fromBool

  at-one : fst (fst equivalence) (1 , tt) ≡ a
  at-one = refl
