{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveTripleCupGeometry where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis; isSetℕ)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.FinData.Properties as FP
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom; compGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; coHomGr; 0ₕ)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectiveExternalCupTensor as T
import HopfInvariantOne.Geometry.Degree32ProjectiveProductExpansion as V
open PlusBis

Pair = RP.X × RP.X
module Y = T.At RP.X using (H; cross; module C)
module X = T.At Pair using (H; cross; module C)

abstract
  move-left : ∀ {n m} (w : n ≡ m) (a : ℕ) (h : coHom n ℤ/2 Pair) →
    subst X.H (cong (_+ a) w) (X.cross n a h) ≡ X.cross m a (subst Y.H w h)
  move-left {n} = J (λ m w → (a : ℕ) (h : coHom n ℤ/2 Pair) →
    subst X.H (cong (_+ a) w) (X.cross n a h) ≡ X.cross m a (subst Y.H w h))
    (λ a h → transportRefl _ ∙ cong (X.cross n a) (sym (transportRefl h)))

  nested : (c b : ℕ) (z : coHom c ℤ/2 RP.X) (y : coHom b ℤ/2 RP.X) →
    X.C.cupH⁺ c b (coHomFun c (λ v → v .fst .fst) z) (coHomFun b (λ v → v .fst .snd) y)
      ≡ coHomFun (c + b) fst (Y.C.cupH⁺ c b (coHomFun c fst z) (coHomFun b snd y))
  nested c b = ST.elim2 (λ _ _ → ST.isSetPathImplicit) (λ _ _ → refl)

  triple : (a b c : ℕ) → V.P.realize (V.monomial (a , b , c))
    ≡ X.cross (c + b) a (Y.cross c b (RP.gen c))
  triple a b c = cong (λ h → X.C.cupH⁺ (c + b) a h (coHomFun a snd (RP.gen a)))
    (nested c b (RP.gen c) (RP.gen b))

