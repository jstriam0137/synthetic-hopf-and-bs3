{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorWordPolynomialScalars where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Bool
import Cubical.Data.Vec as V
open import Cubical.Data.Vec.OperationsNat using (+n-vec-lid)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars

module At (p : ℕ) where
  R = Vars.R p
  constant : CommRingHom BoolCR R
  constant .fst b = DS.base (V.replicate 0) b
  constant .snd = makeIsCommRingHom refl (λ b c → sym (DS.base-add (V.replicate 0) b c))
    (λ b c → cong (λ v → DS.base v (b Cubical.Data.Bool.and c)) (sym (+n-vec-lid (V.replicate 0))))
