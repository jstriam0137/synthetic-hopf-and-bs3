{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CheckFirstPrimeCharts where

-- Compatibility test for the existing nineteenth stem.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
import Cubical.HITs.PropositionalTruncation as T
open import FirstPrimeCharts
import NineteenEleven as Old
import NineteenThirdEleven as Third

check : (k : ℕ) → GroupEquiv (ℤGroup/ 11) (Old.Sphere.Primary.group k)
check = chart-eleven

bottom : GroupEquiv (ℤGroup/ 11) Third.Primary.group
bottom = Eleven.Odd.chart 0

odd : GroupEquiv (ℤGroup/ 11) Old.Stable.Primary.group
odd = Eleven.Odd.chart 9

agrees : (k : ℕ) → T.∣ chart-eleven k ∣₁ ≡ Old.Sphere.chart k
agrees k = T.squash₁ _ _

stable-13 = Thirteen.Stable.alive
odd-13 = Thirteen.Odd.alive
even-13 = Thirteen.Even.alive
two-13 = Thirteen.Two.alive
