{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddJamesPrimary where

-- Write d = 3 + 2r and m = 1 + 2i. For every t ≥ 0 this gives
-- π_{d+t+2}(S^{d+1})[m^∞] ≃ π_{d+t+1}(S^d)[m^∞] × π_{d+t+2}(S^{2d+1})[m^∞].
-- The same maps give all finite layers. The first map is suspension,
-- the second is postcomposition with the Whitehead square.

private module OddJamesComponents where
  -- For d = 3 + 2r and every positive stem t+1, the odd James map
  -- splits π(d+t+2, S^(d+1)) into the two odd-sphere contributions.
  -- Here only the boundedness of odd sphere groups above the degree
  -- line is used, with the two axes given by E and the Whitehead square.
  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _^_)
  open import Cubical.Data.Nat.Order using (_<_; _≟_; lt; eq; gt)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Tactics.NatSolver using (solveℕ!)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import HopfStable.Connectivity using (connected-pi'-contractible)
  open import StemSeven.TorsionTransfer using (Inverse)
  open import ThreeByThree using (Reflects)
  open import PrimaryVanishing using (Free)
  open import PrimaryProductComparison using (Bounded)
  import PrimaryProductComparison
  import SphereLoopGenerator
  import OddJamesSuspension
  import OddJamesWhitehead
  open IsGroupHom

  OddBound = (r t : ℕ) → Bounded (π'Gr (3 + (t + r · 2)) (S₊∙ (3 + r · 2)))

  module At (odd : OddBound) (r q : ℕ) (u : Inverse (suc q) 2) (t : ℕ) where
    p = suc q
    k = 2 + r · 2
    d = suc k
    module J = OddJamesSuspension.At r p u t
    open J public using (Low; High; Target; E)
    open OddJamesWhitehead.At r p u t public using (pair; square; kill; next) renaming (attach to axis)

    private
      abstract
        left : Bounded Low
        left = subst (λ n → Bounded (π'Gr n (S₊∙ d))) solveℕ! (odd r t)

        lower : t < k → Free p High
        lower (a , h) x _ = isContr→isProp (connected-pi'-contractible
          {A = S₊∙ (suc (d + d))} (suc (d + t)) (isConnectedSubtr (2 + (d + t) + 2) a
            (subst (λ j → isConnected j (S₊ (suc (d + d))))
              (sym height) (sphereConnected (suc (d + d)))))) _ _
          where
          height : a + (2 + (d + t) + 2) ≡ 2 + (d + d)
          height = solveℕ! ∙ cong (λ j → 2 + (d + suc j)) h

        diagonal : t ≡ k → Free p High
        diagonal h = subst (λ n → Free p (π'Gr n (S₊∙ (suc (d + d)))))
          (solveℕ! ∙ cong (λ j → suc (d + j)) (sym h))
          (SphereLoopGenerator.free (d + d) q)

        higher : k < t → Bounded High
        higher (w , e) = subst2 (λ i j → Bounded (π'Gr i (S₊∙ j)))
          (solveℕ! ∙ cong (λ z → suc (d + z)) e) solveℕ! (odd k w)

        right : Bounded High ⊎ Free p High
        right with t ≟ k
        ... | lt h = inr (lower h)
        ... | eq h = inr (diagonal h)
        ... | gt h = inl (higher h)

    abstract
      test : Reflects p pair
      test = PrimaryProductComparison.BoundedPair.test p J.comm E axis square J.divide left right

    module Marked = PrimaryProductComparison.At p J.low-comm J.high-comm J.comm E axis square test
    open Marked public using (chart; layer; first; second) renaming (module Target to Primary)
    module X = Marked.Left.X
    module Y = Marked.Left.Y

    private module U = GroupStr (snd (π'Gr (2 + (d + t)) (S₊∙ (2 + d))))
    abstract
      project : (x : fst X.group) (y : fst Y.group) →
        fst next (fst (fst (fst chart) (x , y))) ≡ fst next (fst E (fst x))
      project x y = pres· (snd next) (fst E (fst x)) (fst axis (fst y))
        ∙ cong (fst next (fst E (fst x)) U.·_) (kill (fst y))
        ∙ U.·IdR _

open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import StemSeven.TorsionTransfer using (Inverse; two)

import OddSphereFiniteness

module At (r q : ℕ) (u : Inverse (suc q) 2) (t : ℕ) =
  OddJamesComponents.At OddSphereFiniteness.Odd.bounded r q u t

module Odd (r i t : ℕ) = At r (2 · i) (two i) t
