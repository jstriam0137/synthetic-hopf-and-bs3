{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OctonionicSquares where

-- A square is a pointed homotopy b ∘ Eh ≡ u ∘ d with a signed top
-- degree prime to p. Its target is a representative of the sixfold
-- suspension of the Moore composite (p = 3) or CP⁴ obstruction (p = 5).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Client using (K; AtOne; necessary; unique)
open import StemSeven.ProjectiveFour using (Result)
import StemSeven.FixedThird as F
import StemSeven.OddTorsionBounds as Eight
open import BS3Seventh using (projection; spherical; σ; module Calculation)
open import OddTargets using (U; V₅; module On)

module O = On projection spherical

Survives : ℕ → Type₀
Survives k = ¬ pos k ℤ[ K ]· σ ≡ GroupStr.1g (snd K)

MooreSquare = Σ[ r ∈ F.Pair ] O.P.Square 3 (U r)
ProjectiveSquare = Σ[ v ∈ Result ] O.P.Square 5 (V₅ v)

abstract
  -- The prescribed degrees are 80 and 80i (i = 1,2), or
  -- 48 and 48j (j = 1,2,3,4). The indices do not depend on r or v.
  normalize-three : Survives 80 → (r : F.Pair) → T.∥ O.Moore.Normal r ∥₁
  normalize-three survives r = O.Moore.construct r (λ p → survives (O.preserve 80 p))

  normalize-five : Survives 48 → (v : Result) → T.∥ O.Projective.Normal v ∥₁
  normalize-five survives v = O.Projective.construct v (λ p → survives (O.preserve 48 p))

  at-three : Survives 80 ≃ T.∥ MooreSquare ∥₁
  at-three = propBiimpl→Equiv (isProp¬ _) T.squash₁
    (λ s → T.rec T.squash₁ (λ r → T.map (λ a → r , fst a) (normalize-three s r)) F.exists)
    (T.rec (isProp¬ _) (λ { (r , a) p → O.Moore.detects r a (O.reflect 80 p) }))

  at-five : Survives 48 ≃ T.∥ ProjectiveSquare ∥₁
  at-five = propBiimpl→Equiv (isProp¬ _) T.squash₁
    (λ s → T.rec T.squash₁ (λ v → T.map (λ a → v , fst a) (normalize-five s v)) Eight.Five.build)
    (T.rec (isProp¬ _) (λ { (v , a) p → O.Projective.detects v a (O.reflect 48 p) }))

  -- Any one marked pair of squares suffices, without choosing representatives
  -- globally or imposing a degree on either bottom map.
  generator : MooreSquare → ProjectiveSquare → AtOne K σ
  generator (r , a) (v , b) = Calculation.at-projection
    ((λ p → O.Moore.detects r a (O.reflect 80 p)) ,
     (λ p → O.Projective.detects v b (O.reflect 48 p)))

  generator-criterion : AtOne K σ ≃ (T.∥ MooreSquare ∥₁ × T.∥ ProjectiveSquare ∥₁)
  generator-criterion = propBiimpl→Equiv (unique K σ) (isProp× T.squash₁ T.squash₁)
    (λ x → let p , q = necessary K σ x in fst at-three p , fst at-five q)
    (λ { (u , v) → T.rec (unique K σ) (λ a → T.rec (unique K σ) (generator a) v) u })
