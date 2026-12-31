{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenOddTernary where

-- The order-three group on every odd sphere from S³ onwards is
-- marked by the cubic James invariant at S³. Above the exceptional
-- comparison at S¹⁰ all remaining double suspensions see at most
-- the factor two in the word calculation.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StableStems.Range using (module Stem)
open import PrimeTransfer using (Reduced; module Along; module Powers)
open import MultipleLift using (module By)
open import ChosenCharts using (C)
import OddWordRange as W
import SuspensionDivision
import NineteenThirdTernary as Lower
import NineteenFifthTernary
import NineteenSeventhTernary
import NineteenNinthTernary
import NineteenTenTransfer as Transfer

module Three where
  open Lower public using (G; H; module Primary; chart; reduced; generator; orientation) renaming (c to comm)
  open Powers 3 G reduced public using (reduce)

  marked : fst (fst (fst chart) fone) ≡ generator
  marked = refl

module Five = NineteenFifthTernary
module Seven = NineteenSeventhTernary
module Nine = NineteenNinthTernary
private module D = SuspensionDivision.At 3 26 8
module R = Stem 19

private
  u = inverse 3 2 2 1 refl

abstract
  eleven : D.Test 1
  eleven = Transfer.square

  thirteen : D.Test 2
  thirteen = D.step 1 eleven (W.At.divides 18 8 3 tt (W.one u))

  fifteen : D.Test 3
  fifteen = D.step 2 thirteen (W.At.divides 18 10 3 tt (W.one u))

  seventeen : D.Test 4
  seventeen = D.step 3 fifteen (W.At.divides 18 12 3 tt (W.one u))

  nineteen : D.Test 5
  nineteen = D.step 4 seventeen (W.At.divides 18 14 3 tt (W.one u))

  twenty-one : D.Test 6
  twenty-one = D.step 5 nineteen (W.At.divides 18 16 3 tt (W.one u))

module On (r : ℕ) (t : D.Test r) where
  G = D.G r
  comm = D.comm r
  module A = D.AtStep r t Nine.reduced
  module Primary = Torsion G comm 3
  open A public using (equivalence; reduce) renaming (target to reduced)

  chart : GroupEquiv (C 3) Primary.group
  chart = compGroupEquiv Nine.chart equivalence

  generator = fst (D.E r) Nine.generator

  marked : fst (fst (fst chart) fone) ≡ generator
  marked = cong (fst (D.E r)) Nine.marked

module Eleven    = On 1 eleven
module Thirteen  = On 2 thirteen
module Fifteen   = On 3 fifteen
module Seventeen = On 4 seventeen
module Nineteen  = On 5 nineteen
module Stable    = On 6 twenty-one

module Sphere (k : ℕ) where
  G = R.G k
  comm = π'-comm (k + 38) {A = S₊∙ (R.dimension k)}
  module Primary = Torsion G comm 3
  module B = Along 3 Stable.comm comm (GroupEquiv→GroupHom (R.stabilize k))
    (By.equivalence 3 (R.stabilize k)) Stable.reduced
  open B public using (equivalence; reduce) renaming (target to reduced)

  chart : GroupEquiv (C 3) Primary.group
  chart = compGroupEquiv Stable.chart equivalence

  generator = fst (fst (R.stabilize k)) Stable.generator

  marked : fst (fst (fst chart) fone) ≡ generator
  marked = cong (fst (fst (R.stabilize k))) Stable.marked

stable : (k : ℕ) → GroupEquiv (C 3) (Sphere.Primary.group k)
stable = Sphere.chart
