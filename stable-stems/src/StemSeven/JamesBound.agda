{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesBound where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedFun≤; isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMapπ'Hom; isConnectedSuspMap; isSurjectiveSuspMap)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import StemSeven.JamesStage using (module At)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.BoundTransfers using (group-surjection-bound)
open import StemThree.SmallSphereBounds using (five-four-bound; five-three-bound)

-- Exactness for Sᵈ → J₂(Sᵈ) reduces the size of a family to two
-- independent bounds. We need only the image of the bottom sphere
-- under suspension, and the image of the connecting homomorphism.
module Reduction (r n : ℕ) where
  module M = At r
  module R = M.InDegree (suc n)
  boundary = M.Q.B→fib n
  bottom = M.Q.A→B (suc n)
  suspension = suspMapπ'Hom {A = M.X} (suc n)

  abstract
    from-images : {a b : ℕ} → suc (suc n) + 1 ≤ 3 · M.d
      → ImageBound a (fst boundary)
      → ImageBound b (fst suspension)
      → Bound (a · b) (π' (suc (suc (suc n))) M.Y)
    from-images read-conn upper lower =
      image-surjection (fst R.realize) (R.onto read-conn)
        (extension-from-lift R.realize boundary (fst bottom)
          upper (M.Q.Ker-B→fib⊂Im-A→B n)
          (image-via (fst R.realize ∘ fst bottom) (fst suspension)
            (λ x → PT.∣ x , sym (R.realize-bottom x) ∣₁) lower))

    from-rim : {a b : ℕ} → suc (suc n) + 1 ≤ 3 · M.d
      → suc n + 1 ≤ M.t
      → Bound a (π' (suc n) (S₊∙ M.s))
      → ImageBound b (fst suspension)
      → Bound (a · b) (π' (suc (suc (suc n))) M.Y)
    from-rim {a} read-conn rim-conn upper =
      from-images read-conn (λ l f → fibre-bound l (fst boundary ∘ f))
      where
      fibre-bound : Bound a (π' (suc n) M.Q.fib)
      fibre-bound = group-surjection-bound (π'∘∙Hom n M.rim)
        (post-surjective n M.rim (isConnectedFun≤ _ _ _ rim-conn M.rim-connected)) upper

private
  raise-eta : (k : ℕ) → Bound 2 (π' (3 + k) (S₊∙ (2 + k)))
      → Bound 2 (π' (4 + k) (S₊∙ (3 + k)))
  raise-eta k = group-surjection-bound (suspMapπ'Hom {A = S₊∙ (2 + k)} (2 + k))
    (isSurjectiveSuspMap k)

  raise-eta-square : (k : ℕ) → 1 ≤ ((2 + k) + (3 + k) ∸ (4 + k))
      → Bound 2 (π' (5 + k) (S₊∙ (3 + k)))
      → Bound 2 (π' (6 + k) (S₊∙ (4 + k)))
  raise-eta-square k conn = group-surjection-bound
    (suspMapπ'Hom {A = S₊∙ (3 + k)} (4 + k))
    (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
      PT.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
        (isConnectedSuc→isSurjection {n = 0}
          (isConnectedFun≤ 1 _ _ conn (isConnectedSuspMap (4 + k) (2 + k))) f))

abstract
  twelve-eleven : Bound 2 (π' 12 (S₊∙ 11))
  twelve-eleven = raise-eta 8 (raise-eta 7 (raise-eta 6 (raise-eta 5
    (raise-eta 4 (raise-eta 3 (raise-eta 2 five-four-bound))))))

  eleven-nine : Bound 2 (π' 11 (S₊∙ 9))
  eleven-nine = raise-eta-square 5 (5 , refl)
    (raise-eta-square 4 (4 , refl) (raise-eta-square 3 (3 , refl)
      (raise-eta-square 2 (2 , refl) (raise-eta-square 1 (1 , refl)
        (raise-eta-square 0 (0 , refl) five-three-bound)))))

module Six = Reduction 4 11
module Five = Reduction 3 10
module Four = Reduction 2 9

abstract
  -- π₁₃(S⁶) → π₁₄(S⁷) with relative term covered by π₁₂(S¹¹).
  bound : Bound 60 (π' 13 (S₊∙ 6)) → Bound 120 (π' 14 (S₊∙ 7))
  bound input = Six.from-rim (4 , refl) (3 , refl) twelve-eleven
    (source-bound (fst Six.suspension) input)

  -- π₁₂(S⁵) → π₁₃(S⁶) with relative term covered by π₁₁(S⁹).
  thirteen-six : Bound 30 (π' 12 (S₊∙ 5)) → Bound 60 (π' 13 (S₊∙ 6))
  thirteen-six input = Five.from-rim (2 , refl) (1 , refl) eleven-nine
    (source-bound (fst Five.suspension) input)

  bound-from-five : Bound 30 (π' 12 (S₊∙ 5)) → Bound 120 (π' 14 (S₊∙ 7))
  bound-from-five = bound ∘ thirteen-six

