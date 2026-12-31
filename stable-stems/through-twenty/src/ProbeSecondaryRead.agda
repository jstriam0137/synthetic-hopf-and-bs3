{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeSecondaryRead where

-- Two integral lifts of the projective test classes evaluate the
-- universal secondary ambiguity trivially, by the gap in degree 54.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Homotopy.EilenbergMacLane.Base
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import ProbeSecondaryClass using (Z; module J₀; module I; q; p; Family)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom
open ST using (∣_∣₂)

module On {Y : Pointed₀} (v : fst (H Y 47))
  (a : Y →∙ I.Z) (b : Y →∙ J₀.Z)
  (first : ∣ I.s ∘∙ a ∣₂ ≡ v) (second : ∣ J₀.s ∘∙ b ∣₂ ≡ SqRed⁺ 47 4 v) where
  joint : Y →∙ Z
  joint = (λ y → fst b y , fst a y) , λ j → snd b j , snd a j

  abstract
    null : ∣ q ∘∙ joint ∣₂ ≡ 0ₕ∙ 51
    null = same ∙ cong₂ _+ₕ∙_ second (cong (SqRed⁺ 47 4) first) ∙ At.red-two Y 51 _
      where
      same : ∣ q ∘∙ joint ∣₂ ≡ ∣ J₀.s ∘∙ b ∣₂ +ₕ∙ SqRed⁺ 47 4 ∣ I.s ∘∙ a ∣₂
      same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)

    zero : (t : fst (H (Cubical.Homotopy.EilenbergMacLane.Base.EM∙ ℤ/2 51) 59)) →
      coHomFun∙ 59 joint (coHomFun∙ 59 q t) ≡ 0ₕ∙ 59
    zero t = T.rec (ST.squash₂ _ _) (λ e → Exact.Functor.compose ℤ/2 59 joint q t
      ∙ cong (λ z → coHomFun∙ 59 z t) e ∙ Exact.Functor.constant ℤ/2 59 Y _ t)
      (Iso.fun ST.PathIdTrunc₀Iso null)

    test : ((x : fst (H Y 54)) → x ≡ 0ₕ∙ 54) → (s : Family) →
      coHomFun∙ 59 joint (fst (snd s)) ≡ 0ₕ∙ 59
    test gap (x , t , r , h) = T.rec (ST.squash₂ _ _) read (Iso.fun ST.PathIdTrunc₀Iso null)
      where
      read : q ∘∙ joint ≡ const∙ _ _ → coHomFun∙ 59 joint t ≡ 0ₕ∙ 59
      read e = cong (λ z → coHomFun∙ 59 z t) (sym C.lift-square)
        ∙ sym (Exact.Functor.compose ℤ/2 59 C.pointed-lift p t)
        ∙ cong (coHomFun∙ 59 C.pointed-lift) h
        ∙ SqRed⁺-natural 54 5 C.pointed-lift (SqRed⁺ 53 1 x)
        ∙ cong (SqRed⁺ 54 5) (gap _) ∙ pres1 (snd (SqRed⁺Hom 54 5))
        where
        module C = PointedLift q joint e
