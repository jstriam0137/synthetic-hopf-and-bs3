{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesBottomLift where

-- Use the point on S⁴ and the opposite orientation of S⁸ for
-- computations in the fibre of the top projection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (join→Sphere)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import HopfKernel.JamesStage using (module Cell)

module J₂ = Cell (S₊∙ 3)
stage : Pointed₀
stage = J₂.C , P.inr (ptSn 4)

collapse : stage →∙ S₊∙ 8
fst collapse (P.inl _) = south
fst collapse (P.inr x) = north
fst collapse (P.push j i) = merid (join→Sphere 3 3 j) (~ i)
snd collapse = refl

module Q = π'LES collapse

bottom : S₊∙ 4 →∙ Q.fib
fst bottom x = P.inr x , refl
snd bottom = refl
