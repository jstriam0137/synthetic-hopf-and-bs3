{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteSphere where

-- The same inductive tables serve finite generation and finiteness.
-- At the next group either an exponent or divisibility by d ≥ 2
-- lets the table grow before choosing any group coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr≅πGr)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import FiniteTowerSpaces using (module For; sphere)
open import FinitePostnikov using (Small; Below)
open import FiniteStableGroups using (diagonal; at-sphere)
open import FiniteHomotopy using (through; approximate)
open import RelativeMultiple using (Divisible)
open import GeneratedFrames using (Generated)
open import StableInduction using (V)
import FiniteStableGroups as Tables
import FiniteHomotopy as H
import StableInduction as Stable
import UnstableInduction as Unstable

private
  module Sphere (n r : ℕ) (b : Below n r (S₊∙ (2 + n))) where
    module A = Unstable.At n
    abstract
      criterion : H.For.Criterion (A.G r)
      criterion = subst H.For.Criterion (sym (fst (AbGroupPath _ _) (GroupIso→GroupEquiv
        (π'Gr≅πGr (suc (r + n)) (S₊∙ (2 + n)))))) (through r n A.S (sphereConnected (2 + n))
          (sphere (2 + n)) b)

module At (n r : ℕ) (a : Unstable.At.Inputs n r) where
  module A = Unstable.At n
  module B = H.For (A.G r)
  private
    e : (j : ℕ) → A.G j ≡ πAb (j + n) A.S
    e j = fst (AbGroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr (suc (j + n)) A.S))
    earlier : Below n r A.S
    earlier zero _ = diagonal n
    earlier (suc s) h = subst Small (e (suc s)) (For.em (A.G (suc s)) (a s h) 1)
  open Sphere n r earlier public using (criterion)
  abstract
    finite : (m : ℕ) → Divisible (2 + m) B.G → isFinSet (fst B.G)
    finite m = B.divisible m criterion (A.generated r a)

    next : isFinSet (fst B.G) → A.Inputs (suc r)
    next f = A.add r a (approximate f)

    generate : (m : ℕ) → Divisible (2 + m) B.G → Generated (A.G (suc r))
    generate m q = A.generated (suc r) (next (finite m q))

module Stem (r : ℕ) (a : Tables.Inputs r) where
  module B = H.For (V r)
  open Sphere r r (at-sphere r r (0 , refl) a) public using (criterion)
  abstract
    finite : (m : ℕ) → Divisible (2 + m) B.G → isFinSet (fst B.G)
    finite m = B.divisible m criterion (Stable.generate r a)

    next : isFinSet (fst B.G) → Tables.Inputs (suc r)
    next f = Stable.add r a (approximate f)

    generate : (m : ℕ) → Divisible (2 + m) B.G → Generated (V (suc r))
    generate m q = Stable.generate (suc r) (next (finite m q))
