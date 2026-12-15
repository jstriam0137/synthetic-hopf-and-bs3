{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ModTwoStem where

-- The remaining hypothesis is entirely a comparison of mapping types
-- on loop spheres. All passages to fibres and homotopy groups are internal.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StemEightBound using (Klein)
import CriticalSuspension as CS
import BouquetCohomology as BC
import JamesCoefficients as Coeff
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSusp)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import FibreCohomology using (fibre; pull)
open import LoopDetection using (Mod; Killed; First)
import LoopDetection
import FirstDetection
import JamesRestriction as R
import BottomConnectivity as B
import JamesConnectivity as C
import JamesTest
import JamesFibreComparison as J
import BoundaryHalves as D
import StemSeven.RimRunJames as Pairs

first : First 2
first = FirstDetection.On.detect-two

Comparison : JamesTest.James → Type₁
Comparison h = (A : AbGroup ℓ-zero) → Killed 2 (AbGroup→Group A) →
  isEmbedding (R.Extend.compare A 11 (fst h))

-- Only degrees 4, 6, 8 and 10 remain. The odd degrees and degrees
-- zero and two are automatic for all abelian coefficients.
Columns : JamesTest.James → Type₁
Columns h = (A : AbGroup ℓ-zero) → Killed 2 (AbGroup→Group A) → BC.On.Even (fst h) A

compare : (h : JamesTest.James) → Columns h → Comparison h
compare h c A two = BC.On.embedding (fst h) A (BC.On.assemble (fst h) A (c A two))

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module L = J.On h p
  module H = D.On h p
  module Coefficients = Coeff.On h p
  G = L.G.fib
  module Detection = LoopDetection.On G (C.On.connected-four h p)

  abstract
    acyclic : Comparison h → Mod 2 G 9
    acyclic test A two = fibre (fst L.j) (B.Fibre.connected h) A 9
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst L.j)
        (λ _ → refl) A 10 (test A two))) (pt L.C.F.fib)

    halves : Mod 2 G 9 → H.Halves
    halves ac y = Detection.L.halves (Detection.vanishing {2} first ac) (fst H.d y)

    criterion : Comparison h → H.Halves
    criterion test = halves (acyclic test)

    from-columns : Columns h → H.Halves
    from-columns c = criterion (compare h c)

Witness = Σ[ h ∈ JamesTest.James ] Σ[ p ∈ JamesTest.Agreement h ] Comparison h

boundary : T.∥ Witness ∥₁ → T.∥ D.Witness ∥₁
boundary = T.map (λ { (h , p , t) → h , p , On.criterion h p t })

complete : T.∥ Witness ∥₁ → GroupEquiv Klein CS.Square.GΣ
complete w = D.complete (boundary w)

uniform : ((h : JamesTest.James) → JamesTest.Agreement h → Comparison h) → GroupEquiv Klein CS.Square.GΣ
uniform test = complete (T.map (λ { (h , p) → h , p , test h p }) Pairs.extension)

finish : ((h : JamesTest.James) → JamesTest.Agreement h → Columns h) → GroupEquiv Klein CS.Square.GΣ
finish test = uniform (λ h p → compare h (test h p))
