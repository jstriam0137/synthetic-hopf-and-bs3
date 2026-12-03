{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.InitialLiftUniqueness where

-- The first fiber projection is injective on the actual pointed
-- homotopy classes in all the attachment dimensions used for
-- positive squares; the next EM group vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInKer)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Group.Base using (πIso; π'Gr≅πGr; π'Gr; Ω^→≈post∘∙; IsoSphereMapΩ)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.InitialSphereKernel as First
import HopfInvariantOne.Geometry.EMHomotopySupport as Support
import HopfInvariantOne.Geometry.FiberKernelIso as Kernel

module At (k m : ℕ) (off : ¬ ((2 + k) ≡ (3 + m))) where
  module F = First.Construction k
  module I = F.I
  A = S₊∙ (2 + m)
  X = S₊∙ (2 + k)
  Y = I.S.next
  p = I.S.projection
  private
    vanishes : isContr (πAb (suc m) F.P .fst)
    vanishes = isOfHLevelRespectEquiv 0 (invEquiv (πIso F.singleton (2 + m) .fst))
      (Support.Support.off-degree-contractible ℤ/2 (suc m) (2 + k) off)
    module K = Kernel.Construction I.S.q m vanishes
    Fiso = π'Gr≅πGr (suc m) Y .fst
    Xiso = π'Gr≅πGr (suc m) X .fst
    cl : (A →∙ Y) → πAb m Y .fst
    cl u = Iso.fun Fiso ST.∣ u ∣₂

    project : (u : A →∙ Y) → Iso.inv Xiso (πAbMap m p .fst (cl u)) ≡ ST.∣ p ∘∙ u ∣₂
    project u = cong ST.∣_∣₂ (sym (funExt⁻ (cong fst (Ω^→≈post∘∙ (suc m) p)) _)
      ∙ cong (p ∘∙_) (Iso.ret (IsoSphereMapΩ (2 + m)) u))

  unique : (u v : A →∙ Y) → ST.∣ p ∘∙ u ∣₂ ≡ ST.∣ p ∘∙ v ∣₂ → ST.∣ u ∣₂ ≡ ST.∣ v ∣₂
  unique u v e = isoFunInjective Fiso _ _ (isoFunInjective (equivToIso (K.equivalence .fst)) _ _
    (Σ≡Prop (isPropIsInKer (K.E.forward m)) (K.projection (cl u)
      ∙ isoFunInjective (invIso Xiso) _ _ (project u ∙ e ∙ sym (project v))
      ∙ sym (K.projection (cl v)))))

  module Choices (f : A →∙ X) where
    LiftData = Σ[ u ∈ (A →∙ Y) ] (p ∘∙ u ≡ f)
    same-class : (u v : LiftData) → ST.∣ u .fst ∣₂ ≡ ST.∣ v .fst ∣₂
    same-class u v = unique (u .fst) (v .fst) (cong ST.∣_∣₂ (u .snd ∙ sym (v .snd)))
