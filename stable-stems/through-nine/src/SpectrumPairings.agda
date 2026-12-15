{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SpectrumPairings where

-- Evaluate a product on two spectrum classes by reading the left map
-- on a sphere and the right map one suspension lower. This gives
-- additivity in both variables without choosing representatives.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom; isSetGroupHom)
open import StableStems.Range using (module Stem)
open import SphereSections using (πˢ; sphere≤; from-base)
import StemSeven.EtaPre as Pre

-- Compose S^(n+2) → S^(m+2) → B, suspending the inner map once.
module Pair (m n : ℕ) (B : Pointed₀) {F G H : Group₀}
  (left : GroupEquiv F (π'Gr (suc m) B))
  (right : GroupEquiv G (π'Gr n (S₊∙ (suc m))))
  (out : GroupEquiv (π'Gr (suc n) B) H) where
  private
    L = π'Gr (suc m) B
    R = π'Gr n (S₊∙ (suc m))
    K = π'Gr (suc n) B

    pre : fst R → GroupHom L K
    pre = ST.rec isSetGroupHom (λ g → Pre.With.At.by g B)

    post : fst L → GroupHom R K
    post = ST.rec isSetGroupHom λ f →
      compGroupHom (suspMapπ'Hom {A = S₊∙ (suc m)} n) (π'∘∙Hom (suc n) f)

    agree : (x : fst L) (y : fst R) → fst (pre y) x ≡ fst (post x) y
    agree = ST.elim2 (λ _ _ → ST.isSetPathImplicit) (λ f g → refl)

  by-right : fst G → GroupHom F H
  by-right y = compGroupHom (GroupEquiv→GroupHom left)
    (compGroupHom (pre (fst (fst right) y)) (GroupEquiv→GroupHom out))

  by-left : fst F → GroupHom G H
  by-left x = compGroupHom (GroupEquiv→GroupHom right)
    (compGroupHom (post (fst (fst left) x)) (GroupEquiv→GroupHom out))

  product : fst F → fst G → fst H
  product x y = fst (by-right y) x

  abstract
    agrees : (x : fst F) (y : fst G) → product x y ≡ fst (by-left x) y
    agrees x y = cong (fst (fst out)) (agree (fst (fst left) x) (fst (fst right) y))

    evaluate : (x : fst F) (y : fst G)
      (f : S₊∙ (2 + m) →∙ B) (g : S₊∙ (suc n) →∙ S₊∙ (suc m))
      → fst (fst left) x ≡ ∣ f ∣₂ → fst (fst right) y ≡ ∣ g ∣₂
      → product x y ≡ fst (fst out) ∣ f ∘∙ suspMap n g ∣₂
    evaluate x y f g p q = cong (fst (fst out)) (cong₂ (λ a b → fst (pre b) a) p q)

-- A class at cutoff s+k may be read at any stable sphere S^(s+2+d).
read : (s k d : ℕ) → GroupEquiv (πˢ s (sphere≤ (k + s))) (Stem.G s d)
read s k d = compGroupEquiv (invGroupEquiv (from-base s k)) (Stem.stabilize s d)

abstract
  read-class : (s k d : ℕ) (f : Stem.Representative s 0)
    → fst (fst (read s k d)) (fst (fst (from-base s k)) ∣ f ∣₂) ≡ ∣ Stem.suspend s f d ∣₂
  read-class s k d f = cong (fst (fst (Stem.stabilize s d))) (retEq (fst (from-base s k)) ∣ f ∣₂)
    ∙ Stem.on-representative s f d

-- The positive-degree products with both inputs nontrivial through stem 7.
-- All three arguments of each pairing live in the same section.
module ThroughSeven where
  module ηη   = Pair 3 4 (S₊∙ 4) (read 1 6 1) (read 1 6 1) (from-base 2 5)
  module ηη²  = Pair 4 6 (S₊∙ 5) (read 1 6 2) (read 2 5 1) (from-base 3 4)
  module η²η  = Pair 5 6 (S₊∙ 5) (read 2 5 1) (read 1 6 3) (from-base 3 4)
  module ην   = Pair 5 8 (S₊∙ 6) (read 1 6 3) (read 3 4 1) (from-base 4 3)
  module νη   = Pair 7 8 (S₊∙ 6) (read 3 4 1) (read 1 6 5) (from-base 4 3)
  module η²η² = Pair 6 8 (S₊∙ 6) (read 2 5 2) (read 2 5 3) (from-base 4 3)
  module η²ν  = Pair 7 10 (S₊∙ 7) (read 2 5 3) (read 3 4 3) (from-base 5 2)
  module νη²  = Pair 8 10 (S₊∙ 7) (read 3 4 2) (read 2 5 5) (from-base 5 2)
  module νν   = Pair 9 12 (S₊∙ 8) (read 3 4 3) (read 3 4 5) (from-base 6 1)
  module ην²  = Pair 8 14 (S₊∙ 9) (read 1 6 6) (read 6 1 1) (from-base 7 0)
  module ν²η  = Pair 13 14 (S₊∙ 9) (read 6 1 1) (read 1 6 11) (from-base 7 0)

module SigmaEta = Pair 15 16 (S₊∙ 10) (read 7 1 1) (read 1 7 13) (from-base 8 0)
module SigmaSquare = Pair 21 28 (S₊∙ 16) (read 7 7 7) (read 7 7 13) (from-base 14 0)
