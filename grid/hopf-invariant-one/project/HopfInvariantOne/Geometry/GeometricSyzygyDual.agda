{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricSyzygyDual where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInKer; isInIm; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupHom≡)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import HopfInvariantOne.Algebra.SurjectiveHomDescent as Descent
import HopfInvariantOne.Geometry.CohomologyLayerComplex as L
import HopfInvariantOne.Geometry.SteenrodIndecomposableDual as Op
import HopfInvariantOne.Geometry.OperationDualDifferential as D
import HopfInvariantOne.Comparison.Homology as H

-- In a positive internal degree the augmentation of the singly generated
-- sphere layer vanishes. Every first syzygy can therefore be read on a
-- class in the initial operation space. The displayed kernel specifies
-- exactly which positive-square composites these linear forms annihilate.
module At {W X Y Z : Pointed₀} (f : W →∙ X) (g : X →∙ Y) (h : Y →∙ Z) (N : ℕ) where
  private
    module K = L.Consecutive f g h ℤ/2 N using (module First; module Next; differential-square-zero)
    module B = Op.At (PointedArrow.Cofiber g) (suc N) using (H; Tests; G; equal)
    module C = Op.At (PointedArrow.Cofiber f) N using (equal; eval; G)
    module Z₂ = H.Construction (D.Three.complex f g h N) using (Cycles; cycle≡)
    module L₂ = AbGroupStr (ℤ/2 .snd)
  δ = K.Next.differential
  θ = K.First.differential
  private
    Ambient = HomAbGroup (coHomRedGr (2 + N) ℤ/2 (PointedArrow.Cofiber h)) ℤ/2
    tested : B.Tests → B.H .fst
    tested (d , i , p , x) = reduced-degree-map p (SqRed⁺ d (suc i) x)
  tests : AbGroupHom Ambient (ΠAbGroup {X = B.Tests} λ _ → ℤ/2)
  tests .fst v t = v .fst (δ .fst (tested t))
  tests .snd = makeIsGroupHom λ v w → refl
  Forms = Group→AbGroup (kerGroup tests) (λ x y → kerGroup≡ tests (AbGroupStr.+Comm (Ambient .snd) (x .fst) (y .fst)))
  cycle : AbGroupHom Forms Z₂.Cycles
  cycle .fst v .fst .fst = compGroupHom δ (v .fst)
  cycle .fst v .fst .snd = v .snd
  cycle .fst v .snd = C.equal _ _ (λ x → cong (v .fst .fst) (K.differential-square-zero x) ∙ IsGroupHom.pres1 (v .fst .snd))
  cycle .snd = makeIsGroupHom λ v w → Z₂.cycle≡
    (B.equal (cycle .fst (AbGroupStr._+_ (Forms .snd) v w) .fst)
      (AbGroupStr._+_ (B.G .snd) (cycle .fst v .fst) (cycle .fst w .fst)) λ _ → refl)
  module Exact (onto : isSurjective δ) (exact : (x : B.H .fst) → isInKer δ x → isInIm θ x) where
    module Read (z : Z₂.Cycles .fst) where
      private
        u = z .fst .fst
        kills : ∀ x → isInKer δ x → isInKer u x
        kills x e = PT.rec (L₂.is-set _ _) (λ { (y , p) → sym (cong (u .fst) p) ∙ cong (λ s → C.eval s y) (z .snd) }) (exact x e)
        module F = Descent.At δ onto u kills using (descend; computes)
      form : Forms .fst
      form .fst = F.descend
      form .snd = funExt λ t → F.computes (tested t) ∙ funExt⁻ (z .fst .snd) t
      computes = F.computes
    equivalence : AbGroupEquiv Forms Z₂.Cycles
    equivalence .fst = isoToEquiv (iso (cycle .fst) Read.form
      (λ z → Z₂.cycle≡ (B.equal _ _ (Read.computes z)))
      (λ v → kerGroup≡ tests (GroupHom≡ (funExt λ x → PT.rec (L₂.is-set _ _) (λ { (a , p) →
        sym (cong (Read.form (cycle .fst v) .fst .fst) p) ∙ Read.computes (cycle .fst v) a ∙ cong (v .fst .fst) p }) (onto x)))))
    equivalence .snd = cycle .snd
