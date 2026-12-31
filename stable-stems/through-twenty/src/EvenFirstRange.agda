{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EvenFirstRange where

-- For S^(d+1), the other James factor reads the sphere S^(2d+1).
-- In the range t ≤ (d−1) + cutoff it is either below the diagonal,
-- on the degree line, or in a strictly smaller positive stem.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; ≤SumRight; ≤-+-cancelˡ; zero-<suc; _≟_; lt; eq; gt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import MultipleLift using (Divides)
open import PrimaryVanishing using (Free)
open import FirstWordRange using (Units)
open import FirstOccurrence using (OddGroup)
import FirstOccurrence
import SphereLoopGenerator
import OddJamesSuspension

module With (q : ℕ) (u : Units q) (r : ℕ) where
  private
    module F = FirstOccurrence.With q u using (module Below; cutoff; p)
    open F using (p; cutoff)
    k = 2 + r · 2
    d = suc k
    module J = OddJamesSuspension.At r p (u 0 zero-<suc) using (High; divide)

    abstract
      lower : (t : ℕ) → t < k → Free p (J.High t)
      lower t (a , h) x _ = isContr→isProp (connected-pi'-contractible
        {A = S₊∙ (suc (d + d))} (suc (d + t)) (isConnectedSubtr (2 + (d + t) + 2) a
          (subst (λ j → isConnected j (Cubical.HITs.Sn.S₊ (suc (d + d))))
            (sym height) (sphereConnected (suc (d + d)))))) _ _
        where
        height : a + (2 + (d + t) + 2) ≡ 2 + (d + d)
        height = solveℕ! ∙ cong (λ j → 2 + (d + suc j)) h

      diagonal : (t : ℕ) → t ≡ k → Free p (J.High t)
      diagonal t h = subst (λ j → Free p (π'Gr j (S₊∙ (suc (d + d)))))
        (solveℕ! ∙ cong (λ j → suc (d + j)) (sym h))
        (SphereLoopGenerator.free (d + d) (2 + q))

      higher : (t : ℕ) → t ≤ k + cutoff → k < t → Free p (J.High t)
      higher t h (w , e) = subst2 (λ j m → Free p (π'Gr j (S₊∙ m)))
        (solveℕ! ∙ cong (λ z → suc (d + z)) e) solveℕ!
        (F.Below.odd w small k)
        where
        small : w < cutoff
        small = ≤-+-cancelˡ {k = k} {m = suc w} {n = cutoff}
          (subst (_≤ (k + cutoff)) (sym e ∙ solveℕ!) h)

      other : (t : ℕ) → t ≤ k + cutoff → Free p (J.High t)
      other t h with t ≟ k
      ... | lt a = lower t a
      ... | eq a = diagonal t a
      ... | gt a = higher t h a

    Transfer : ℕ → ℕ → Type₀
    Transfer j m = Divides p (suspMapπ'Hom {A = S₊∙ m} j)

  E = λ (t : ℕ) → suspMapπ'Hom {A = S₊∙ (suc (r · 2 + 2))} (suc (r · 2 + (2 + t)))

  abstract
    extend : (t : ℕ) → t ≤ k + cutoff → Divides p (E t)
    extend t h = subst2 {x = d + t} {y = suc (r · 2 + (2 + t))}
      {z = d} {w = suc (r · 2 + 2)} Transfer solveℕ! solveℕ! (J.divide t (other t h))

    divide : (t : ℕ) → t ≤ cutoff → Divides p (E t)
    divide t h = extend t (≤-trans h (k , refl))
