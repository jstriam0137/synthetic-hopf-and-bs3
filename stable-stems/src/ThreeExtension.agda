{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeExtension where

-- Discharge the even and odd cell tests in the comparison theorem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Nat.Order using (_≤_; ¬-<-zero; pred-≤-pred)
open import Cubical.Data.Int using (abs)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊; ptSn)
open import Cubical.HITs.Sn.Degree using (degree)
open import Cubical.HITs.Susp using (congSuspEquiv)
open import CrossPower using (power)
open import FreeDesuspension using () renaming (D to Dim)
open import PowerExtension using (T; o; b; module CP; Hit; module Along; dimension; sphere)
import PowerTarget
import SyntheticGeometry.Cellular.HomotopyDimension as H
import TransferFrame

C L : T → Type₀
C = CP.coordinates 2
L = CP.coordinates 0
module R (x : T) = TransferFrame.On (C x) (L x)
module A = R.At o (congSuspEquiv (congSuspEquiv (congSuspEquiv (sphere 2)))) (sphere 0)
D U B : T → Type₀
D x = R.D x
B x = R.B x
U x = R.U x
P : ℕ → (x : T) → U x → U x
P k x f = power k ∘ f
module Y = PowerTarget.On D (λ x → R.d x) A.right

private
  dim : (n : ℕ) → n ≤ 3 → Dim 7 (S₊ (dimension n))
  dim 0 _ = H.weaken (H.weaken (H.weaken (H.weaken (H.weaken (H.weaken (H.sphere 1))))))
  dim 1 _ = H.weaken (H.weaken (H.weaken (H.weaken (H.sphere 3))))
  dim 2 _ = H.weaken (H.weaken (H.sphere 5))
  dim 3 _ = H.sphere 7
  dim (suc (suc (suc (suc n)))) d =
    Empty.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred d))))

Family = (z : CP.HP 4) → D (fst z) → B (fst z)
All : ℕ → Type₀
All k = (u : U o) → Hit U 4 (P k o (P k o (P k o (P k o u))))

abstract
  extend : (k : ℕ) (θ : Family) (r : S₊ 11 → D o) →
    abs (degree 11 (fst A.left ∘ θ (b 4) ∘ r)) ≡ k → All (k · 8)
  extend k θ r e = E.extend (Y.hit ∘ E.base) Y.even
    (λ n d → A.Check.reflect (θ (b 4)) r (dim n d) (ptSn (dimension n)) k e)
    where
    module E = Along U Y.V (P (k · 8)) Y.Q (λ z → R.M (fst z) (θ z))
