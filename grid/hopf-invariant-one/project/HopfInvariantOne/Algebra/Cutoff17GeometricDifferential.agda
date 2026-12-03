{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.Cutoff17GeometricDifferential where

-- A detected base hit makes both comparison maps equivalences. Transport
-- the actual group homomorphism, retaining its comparison on every class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.Cutoff17ThirdLine as Line
import HopfInvariantOne.Algebra.MilnorFirstLinePower as Source
import HopfInvariantOne.Algebra.WangBigradedOperations as Ops

import HopfInvariantOne.Algebra.TwoElementDifferentialComparison as Compare

private module O = Ops.At 0
module At {S T : AbGroup ℓ-zero} (d : AbGroupHom S T)
  (s : AbGroupHom S O.Source) (t : AbGroupHom T O.Target)
  (si : isInjective s) (ti : isInjective t) where
  open Compare.At {A = O.Source} {B = O.Target} O.h O.expected (Source.Construction.equivalence 4)
    Line.equivalence (Source.Construction.generator 4) Line.generator
    {S = S} {T = T} d s t si ti public using (Hit; module With)
