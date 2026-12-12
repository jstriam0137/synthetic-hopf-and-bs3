{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeComparison where

-- From the line-versus-four-lines comparison to the missing
-- three-line section. No global trivialization of those lines occurs.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (Susp)
open import Cubical.HITs.Join using (join; joinAssocDirect)
open import PowerExtension using (T; o; b; module CP)
open import CrossPower using (Loops; induced)
open import StemSeven.JamesJoin using (Suspⁿ; left)
open import JoinPower using (weight; up-equiv)
open import SyntheticGeometry.BS3.Polar.JoinMaps using (map-equiv)
open import ThreeExtension using (C; L; D; B; All; extend; module A)
import TransferDegree

X Z : T → Type₀
X x = join (S₊ 3) (join (S₊ 1) (L x))
Z = CP.coordinates 3

private
  start : (x : T) → D x ≃ Suspⁿ 4 (X x)
  start x = compEquiv (left 9 (L x))
    (invEquiv (up-equiv 4 (compEquiv (left 3 _) (up-equiv 4 (left 1 (L x))))))

  end : (x : T) → Suspⁿ 4 (Z x) ≃ B x
  end x = compEquiv (invEquiv (left 3 (Z x)))
    (compEquiv (invEquiv joinAssocDirect) (map-equiv (left 3 (C x)) (idEquiv _)))

Family = (z : CP.HP 4) → Susp (X (fst z)) → Loops (Z (fst z))

abstract
  compare : (n : ℕ) (g : Family) (f : X o → Z o) → g (b 4) ≡ induced n f →
    (p : S₊ 7 → X o) (q : Z o ≃ S₊ 7) → weight 7 (fst q ∘ f ∘ p) ≡ 2 →
    All ((2 · n) · 8)
  compare n g f law p q h = extend (2 · n)
    (λ z → fst (end (fst z)) ∘ TransferDegree.lift (g z) ∘ fst (start (fst z)))
    M.r (M.scale n f q h (g (b 4)) law A.left)
    where module M = TransferDegree.At (start o) (end o) p
