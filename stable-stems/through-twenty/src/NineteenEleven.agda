{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenEleven where

-- The first 11-primary stem is cyclic of order eleven. Each step
-- out of S³ identifies the primary subgroups by suspension itself.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StableStems.Range using (module Stem)
open import PrimeTransfer using (Reduced; module Along)
open import MultipleLift using (module By)
import NineteenThirdEleven as X
import NineteenOddRange

module R = Stem 19
module A = NineteenOddRange.At 11 (inverse 11 2 6 1 refl) (inverse 11 3 4 1 refl) (inverse 11 5 9 4 refl)
module D = A.D
C = ℤGroup/ 11

module On (r : ℕ) (u : D.Test r) where
  module P = D.AtStep r u X.reduced
  module Primary = Torsion (D.G r) (D.comm r) 11
  open P public using (equivalence; target; reduce)
  abstract
    chart : T.∥ GroupEquiv C Primary.group ∥₁
    chart = T.map (λ e → compGroupEquiv e equivalence) X.equivalence

module Five = On 1 A.five
module Seven = On 2 A.seven
module Nine = On 3 A.nine
module Eleven = On 4 A.eleven
module Thirteen = On 5 A.thirteen
module Fifteen = On 6 A.fifteen
module Seventeen = On 7 A.seventeen
module Nineteen = On 8 A.nineteen
module Stable = On 9 A.twenty-one

module Sphere (k : ℕ) where
  comm = π'-comm (k + 38) {A = S₊∙ (R.dimension k)}
  module Primary = Torsion (R.G k) comm 11
  module B = Along 11 (D.comm 9) comm (GroupEquiv→GroupHom (R.stabilize k))
    (By.equivalence 11 (R.stabilize k)) Stable.target
  open B public using (reduce)

  reduced : Reduced 11 (R.G k)
  reduced = B.target

  equivalence : GroupEquiv X.Primary.group Primary.group
  equivalence = compGroupEquiv Stable.equivalence B.equivalence

  abstract
    chart : T.∥ GroupEquiv C Primary.group ∥₁
    chart = T.map (λ e → compGroupEquiv e equivalence) X.equivalence
