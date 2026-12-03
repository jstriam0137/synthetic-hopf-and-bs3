{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleCoproductMatrix where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (_and_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Vec.Base as V
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word; Strict)
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
open import HopfInvariantOne.Algebra.SquarefreeCoalgebraCoefficients using (equal; partition)
import HopfInvariantOne.Geometry.EMSquarefreeCoefficient as Matrix
import HopfInvariantOne.Geometry.EMAdmissiblePrimitive as Words

module At (n : ℕ) where
  module M = Matrix.At n
  module W = Words.At n
  module S = M.M.S
  module T = M.M.T
  Letter = Strict n × ℕ
  value : Letter → W.U.C.Class
  value (w , r) = W.M.power (twoPower r) (W.U.generator (w .fst))
  degrees : {l : ℕ} → V.Vec Letter l → V.Vec ℕ l
  degrees = V.map (λ j → value j .fst)
  classes : {l : ℕ} (letters : V.Vec Letter l) → S.family (degrees letters)
  classes V.[] = tt
  classes (z V.∷ zs) = value z .snd , classes zs
  primitives : {l : ℕ} (letters : V.Vec Letter l) → M.M.primitive-family (degrees letters) (classes letters)
  primitives V.[] = tt
  primitives ((w , r) V.∷ zs) = W.binary-power (w .fst) r , primitives zs
  matrix : {l : ℕ} (letters : V.Vec Letter l) (a b : Mask l) (ρ : (d : ℕ) → AbGroupHom (T.Gr d) Scalars)
    (reads : (x y : Mask l) → let z = M.Eᵢ.tensor (degrees letters) (classes letters) x y in
      ρ (z .fst) .fst (z .snd) ≡ equal l a x and equal l b y) (m : Mask l) →
    ρ (weight (degrees letters) m) .fst (coHomFun (weight (degrees letters) m) W.add (S.product (degrees letters) (classes letters) m))
    ≡ partition l a b m
  matrix letters = M.matrix (degrees letters) (classes letters) (primitives letters)
