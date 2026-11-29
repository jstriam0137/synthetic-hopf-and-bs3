{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.SigmaConstructions where

-- Dependent sums distribute over fibrewise joins and sequential colimits.
-- Both equivalences retain their literal point and path constructors.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Sequence.Base
open import Cubical.Data.Sigma
import Cubical.HITs.Join.Base as J
import Cubical.HITs.Pushout.Base as P
import Cubical.HITs.SequentialColimit.Base as S

private
  variable
    ℓ ℓ' ℓ'' : Level

module SigmaJoin {B : Type ℓ} (F : B → Type ℓ') (G : B → Type ℓ'') where

  pairs : Type (ℓ-max ℓ (ℓ-max ℓ' ℓ''))
  pairs = Σ[ b ∈ B ] F b × G b

  left : pairs → Σ B F
  left (b , x , y) = b , x

  right : pairs → Σ B G
  right (b , x , y) = b , y

  private
    to-pushout : Σ B (λ b → J.join (F b) (G b)) → P.Pushout left right
    to-pushout (b , J.inl x) = P.inl (b , x)
    to-pushout (b , J.inr y) = P.inr (b , y)
    to-pushout (b , J.push x y i) = P.push (b , x , y) i

    from-pushout : P.Pushout left right → Σ B (λ b → J.join (F b) (G b))
    from-pushout (P.inl (b , x)) = b , J.inl x
    from-pushout (P.inr (b , y)) = b , J.inr y
    from-pushout (P.push (b , x , y) i) = b , J.push x y i

    to-from : (z : P.Pushout left right) → to-pushout (from-pushout z) ≡ z
    to-from (P.inl _) = refl
    to-from (P.inr _) = refl
    to-from (P.push _ _) = refl

    from-to : (z : Σ B (λ b → J.join (F b) (G b)))
      → from-pushout (to-pushout z) ≡ z
    from-to (b , J.inl x) = refl
    from-to (b , J.inr y) = refl
    from-to (b , J.push x y i) = refl

  sigma-join-pushout : Σ B (λ b → J.join (F b) (G b)) ≃ P.Pushout left right
  sigma-join-pushout = isoToEquiv (iso to-pushout from-pushout to-from from-to)

module SigmaSequence {B : Type ℓ} (X : B → Sequence ℓ') where

  TotalSequence : Sequence (ℓ-max ℓ ℓ')
  Sequence.obj TotalSequence n = Σ[ b ∈ B ] Sequence.obj (X b) n
  Sequence.map TotalSequence {n = n} (b , x) = b , Sequence.map (X b) {n = n} x

  private
    to-sigma : S.SeqColim TotalSequence → Σ[ b ∈ B ] S.SeqColim (X b)
    to-sigma (S.incl {n = n} (b , x)) = b , S.incl {n = n} x
    to-sigma (S.push {n = n} (b , x) i) = b , S.push {n = n} x i

    from-sigma : (Σ[ b ∈ B ] S.SeqColim (X b)) → S.SeqColim TotalSequence
    from-sigma (b , S.incl {n = n} x) = S.incl {n = n} (b , x)
    from-sigma (b , S.push {n = n} x i) = S.push {n = n} (b , x) i

    to-from : (z : Σ[ b ∈ B ] S.SeqColim (X b)) → to-sigma (from-sigma z) ≡ z
    to-from (b , S.incl x) = refl
    to-from (b , S.push x i) = refl

    from-to : (z : S.SeqColim TotalSequence) → from-sigma (to-sigma z) ≡ z
    from-to (S.incl x) = refl
    from-to (S.push x i) = refl

  colimit-sigma : S.SeqColim TotalSequence ≃ (Σ[ b ∈ B ] S.SeqColim (X b))
  colimit-sigma = isoToEquiv (iso to-sigma from-sigma to-from from-to)
