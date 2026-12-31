{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreBottomRange where

-- For the degree d Moore space on S^(5+n), the bottom group is
-- cyclic on the bottom inclusion, and the next group is killed by 2.
-- The two bounds apply uniformly in d, without a primality assumption.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _·_; _∸_; +-comm; +-suc)
open import Cubical.Data.Nat.Order using (_≤_; <→0<∸)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import LoopDetection using (Killed)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.ClassicalLow using (first)
import MooreBottomChart

private
  module Range (m : ℕ) where
    abstract
      r : 2 + m + 1 ≤ (3 + m + (2 + m))
      r = 2 + m , solveℕ!
      s : 3 + m + 1 ≤ (3 + m + (2 + m))
      s = 1 + m , solveℕ!
      u : 1 ≤ ((1 + m + (2 + m)) ∸ m)
      u = <→0<∸ _ m (2 + m , solveℕ!)
      v : 1 ≤ ((1 + m + (2 + m)) ∸ suc m)
      v = <→0<∸ _ (suc m) (1 + m , solveℕ!)

      eta : Killed 2 (π'Gr (3 + m) (S₊∙ (3 + m)))
      eta = subst2 (λ k d → Killed 2 (π'Gr k (S₊∙ d)))
        (cong suc (+-comm m 2)) (cong (2 +_) (+-comm m 1)) (Chart.period 1 _ (first m))

module At (n k : ℕ) where
  private
    m = 2 + n
    d = 2 + k
    module R = Range m
    module C = MooreBottomChart.At m k R.r R.s R.u R.v
  open C public using (chart; marked; period; module A)
  open A using (Y)
  private module B = A.L.First R.s R.v

  abstract
    connected : isConnected (6 + n) (typ Y)
    connected = isConnectedCofib (4 + n) {f = fst A.g}
      (isConnectedFunCancel' (fst A.g) (λ _ → tt) (5 + n)
        (isConnected→isConnectedFun (6 + n) (sphereConnected (5 + n)))
        (isConnected→isConnectedFun (5 + n) (isConnectedSubtr (5 + n) 1 (sphereConnected (5 + n)))))

    support : isConnected 5 (typ Y)
    support = isConnectedSubtr' (suc n) 5 connected

    below : (j : ℕ) → j ≤ n → isContr (fst (π'Gr (3 + j) Y))
    below j (l , e) = connected-pi'-contractible {A = Y} (3 + j)
      (isConnectedSubtr (4 + j + 2) l
        (subst (λ z → isConnected z (typ Y)) (sym (solveℕ! ∙ cong (6 +_) e)) connected))

    lower-period : (j : ℕ) → j ≤ n → Killed d (π'Gr (4 + j) Y)
    lower-period j (zero , e) = subst (λ z → Killed d (π'Gr (4 + z) Y)) (sym e) period
    lower-period j (suc l , e) x = isContr→isProp (below (suc j) (l , +-suc l j ∙ e)) _ _

    next : Killed 2 (π'Gr (5 + n) Y)
    next = B.first (suc k) A.mark R.eta

    high : Killed (d · 2) (π'Gr (5 + n) Y)
    high x = multiply (π'Gr (5 + n) Y) x d 2 ∙ cong (pos d ℤ[ π'Gr (5 + n) Y ]·_) (next x)
      ∙ rUnitℤ· _ (pos d)
