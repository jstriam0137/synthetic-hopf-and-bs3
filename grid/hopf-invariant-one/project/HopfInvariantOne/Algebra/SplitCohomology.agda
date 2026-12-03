{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SplitCohomology where

-- Chain inclusion and projection which retract on middle cochains
-- retract also on the genuine cycle/boundary quotient.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as HC

module Construction {ℓ : Level} (S T : HC.ShortComplex ℓ)
  (include : HC.ChainMap S T) (project : HC.ChainMap T S)
  (retract : (x : HC.ShortComplex.Middle S .fst)
    → HC.ChainMap.onMiddle project .fst (HC.ChainMap.onMiddle include .fst x) ≡ x) where
  private
    module A = HC.Construction S
    module B = HC.Construction T
    module I = HC.Induced {source = S} {target = T} include
    module P = HC.Induced {source = T} {target = S} project

  abstract
    inclusion : AbGroupHom A.Homology B.Homology
    inclusion = I.onHomologyHom
    projection : AbGroupHom B.Homology A.Homology
    projection = P.onHomologyHom
    retract-class : (x : A.Homology .fst) → projection .fst (inclusion .fst x) ≡ x
    retract-class = SQ.elimProp (λ x → A.Hg.is-set _ _)
      (λ x → cong A.class (A.cycle≡ (retract (x .fst))))
    select-class : (x : B.Cycles .fst)
      → inclusion .fst (projection .fst (B.class x)) ≡ B.class (I.onCycles (P.onCycles x))
    select-class x = refl
    project-class : (x : B.Cycles .fst) → projection .fst (B.class x) ≡ A.class (P.onCycles x)
    project-class x = refl
    include-class : (x : A.Cycles .fst) → inclusion .fst (A.class x) ≡ B.class (I.onCycles x)
    include-class x = refl
