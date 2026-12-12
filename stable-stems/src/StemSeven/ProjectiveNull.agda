{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveNull where

-- Extend a nullhomotopy across one projective stage. All that
-- matters is its restriction to the principal fibre at the base.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.HITs.Join as Join
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
import SyntheticGeometry.PathProjective as PP
open import StemSeven.CoefficientSphere using (Constant)

module On (B : Pointed₀) {Y : Type₀} (f : typ B → Y) (c : Y) where
  module P = PP.Projective (typ B) (pt B)
  At : ℕ → Type₀
  At n = (u : P.HP n) → f (fst u) ≡ c

  obstruction : (n : ℕ) → At n → P.coordinates n (pt B) → f (pt B) ≡ c
  obstruction n h u = h (pt B , u)

  begin : f (pt B) ≡ c → At 0
  begin p (x , q) = sym (cong f q) ∙ p

  abstract
    extend : (n : ℕ) (h : At n) → Constant (obstruction n h) → At (suc n)
    extend n h base = next
      where
      along : (x : typ B) → pt B ≡ x → Constant (λ u → h (x , u))
      along x p = J (λ t _ → Constant (λ u → h (t , u))) base p

      next : At (suc n)
      next (x , Join.inl t) = h (x , t)
      next (x , Join.inr p) = fst (along x p)
      next (x , Join.push t p i) = snd (along x p) t i

    finish : (n k : ℕ) → isConnected k (P.coordinates n (pt B)) → isConnected 2 (typ B)
      → isOfHLevel k (f (pt B) ≡ c) → At n → (x : typ B) → f x ≡ c
    finish n k conn cb l h x = Tr.rec lev (λ u → h (x , u)) (fst at)
      where
      point : Tr.∥ pt B ≡ x ∥ 1
      point = fst (isConnectedPath 1 cb (pt B) x)
      lev : isOfHLevel k (f x ≡ c)
      lev = Tr.rec (isPropIsOfHLevel _) (λ p → subst (λ t → isOfHLevel k (f t ≡ c)) p l) point
      at : isConnected k (P.coordinates n x)
      at = Tr.rec isPropIsContr (λ p → subst (λ t → isConnected k (P.coordinates n t)) p conn) point
