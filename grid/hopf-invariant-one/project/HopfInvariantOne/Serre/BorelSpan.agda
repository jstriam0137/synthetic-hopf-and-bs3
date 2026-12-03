{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelSpan where

-- The span of the actual basis words at a specified bidegree, defined
-- inside the ambient additive group. No word decompositions are chosen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Subgroup using (isSubgroup; Subgroup; Subgroup→Group)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

module At (A : AbGroup ℓ-zero) (I : Type₀) (value : I → A .fst) (good : I → Type₀) where
  private module G = AbGroupStr (A .snd)
  data Generated : A .fst → Type₀ where
    zero-term : Generated G.0g
    atom : ∀ i → good i → Generated (value i)
    add : ∀ {x y} → Generated x → Generated y → Generated (G._+_ x y)
  Supports : A .fst → Type₀
  Supports x = PT.∥ Generated x ∥₁
  zero-term' : Supports G.0g
  zero-term' = PT.∣ zero-term ∣₁
  one : ∀ i → good i → Supports (value i)
  one i p = PT.∣ atom i p ∣₁
  join : ∀ {x y} → Supports x → Supports y → Supports (G._+_ x y)
  join = PT.map2 add

  module Slice (twice : ∀ x → G._+_ x x ≡ G.0g) where
    private module GT = GroupTheory (AbGroup→Group A)
    sub : Subgroup (AbGroup→Group A)
    sub .fst x = Supports x , PT.squash₁
    sub .snd .isSubgroup.id-closed = zero-term'
    sub .snd .isSubgroup.op-closed = join
    sub .snd .isSubgroup.inv-closed {x} = subst Supports (GT.invUniqueR (twice x))
    group : AbGroup ℓ-zero
    group = Group→AbGroup (Subgroup→Group (AbGroup→Group A) sub)
      (λ x y → Σ≡Prop (λ _ → PT.squash₁) (G.+Comm (x .fst) (y .fst)))
    include : AbGroupHom group A
    include = fst , makeIsGroupHom λ _ _ → refl

module Map {A B : AbGroup ℓ-zero} {I J : Type₀} (a : I → A .fst) (b : J → B .fst)
  (good : I → Type₀) (valid : J → Type₀) (f : AbGroupHom A B) where
  module S = At A I a good
  module T = At B J b valid
  private module G = AbGroupStr (B .snd)
  extend-span : (∀ i → good i → T.Supports (f .fst (a i))) → ∀ {x} → S.Supports x → T.Supports (f .fst x)
  extend-span basis-proof = PT.rec PT.squash₁ generate
    where
    generate : ∀ {x} → S.Generated x → T.Supports (f .fst x)
    generate S.zero-term = subst T.Supports (sym (IsGroupHom.pres1 (f .snd))) T.zero-term'
    generate (S.atom i ok) = basis-proof i ok
    generate (S.add {x} {y} hx hy) = subst T.Supports (sym (IsGroupHom.pres· (f .snd) x y))
      (T.join (generate hx) (generate hy))
