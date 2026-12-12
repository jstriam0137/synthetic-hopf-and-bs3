{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.SixthRange where

-- At stage k the target sphere has dimension 8 + k.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import TwoClassGroup using (module Covered)
open import StableStems.Range using (module Stem)
import StableStems.Sixth as Base

module R = Stem 6

generator : (k : ℕ) → R.Representative k
generator = R.suspend Base.ν²

module At (k : ℕ) where
  open GroupStr (snd (R.G k))
  private module Bottom = Covered (R.G 0) ST.∣ Base.ν² ∣₂ Base.two-classes

  abstract
    two-classes : (x : fst (R.G k)) → T.∥ (x ≡ 1g) ⊎ (x ≡ ST.∣ generator k ∣₂) ∥₁
    two-classes = Bottom.image (R.stabilize k) _ (R.on-representative Base.ν² k)

    exponent-two : (x : fst (R.G k)) → pos 2 ℤ[ R.G k ]· x ≡ 1g
    exponent-two = Covered.exponent-two (R.G k) ST.∣ generator k ∣₂ two-classes

module WithDetector (survives : Base.Nonzero) where
  chart : (k : ℕ) → GroupEquiv (ℤGroup/ 2) (R.G k)
  chart k = compGroupEquiv {F = ℤGroup/ 2} {G = R.G 0} {H = R.G k}
    (Base.sixth-stem survives) (R.stabilize k)

  image-of-one : (k : ℕ) → fst (fst (chart k)) (1 , tt) ≡ ST.∣ generator k ∣₂
  image-of-one k = cong (fst (fst (R.stabilize k))) (Base.sixth-stem-at-one survives)
    ∙ R.on-representative Base.ν² k
