{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEtaBracket where

-- A sufficient comparison for the two S⁵ charts. Even one match
-- with the bracket suffices, with no choice of its defining nulls.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem)
open import LowProducts using (η; ν)
open import SuspensionComposition using (iterate; module Post)
open import MuClassification using (C₂; Candidate; exists; with-representative; module Charts)
open import NineGeometricKernel using (b)
open import NineQuotient using (at-eleven; survived)
open import NineClassification using (stable; module Shear)
open import SixClassification using (P)
open import UnstableClient using (thirteen-seven)
open import SplitKernel using (a₁; a₂)
open import MuProduct using (Nine; ν³; by-η²; cube-axis; module EtaSquaredPlane)
open import ElevenEtaShuffle using (module J; post; nonzero)
open import ElevenEtaResidue using (Live; sufficient)
open import ElevenToNine using (read)
open import EleventhDescent using (A)
import NineSplitting
import NineKernel
import HopfCoordinates
import FiveClassification as Five
import Cubical.Data.Empty
import BottomNine
import ElevenOrderEight
open IsGroupHom

private
  module X = GroupStr (snd (π'Gr 20 (S₊∙ 11)))
  module U = GroupStr (snd Five.A₄)
  h = compGroupHom (GroupEquiv→GroupHom (Stem.step 9 0)) post

  abstract
    cube : isInKer h ν³
    cube = sym (Post.natural 19 10 9 (η 7) 1 ν³) ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 10} 19)) gone ∙ pres1 (snd (suspMapπ'Hom {A = S₊∙ 10} 19))
      where
      gone : isInKer (π'∘∙Hom 19 (η 7)) ν³
      gone = cong ∣_∣₂ (sym (∘∙-assoc (η 7) (ν 6) (ν 9 ∘∙ ν 12)))
        ∙ cong (ST.map (_∘∙ (ν 9 ∘∙ ν 12)))
          (isContr→isProp (fourth-stem 4) ∣ η 7 ∘∙ ν 6 ∣₂ (1π' 14))
        ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

    bottom : isInKer h (fst (iterate 11 2 8) b)
    bottom = sym (Post.natural 11 2 1 HopfMap 9 b)
      ∙ cong (fst (iterate 18 8 2)) BottomNine.zero ∙ pres1 (snd (iterate 18 8 2))

  module At (c : Candidate) where
    t = fst (with-representative c)
    E₃ = suspMapπ'Hom {A = S₊∙ 3} 11
    f = compGroupHom (GroupEquiv→GroupHom (at-eleven c)) h

    abstract
      on-four : fst (fst (Five.at-four c)) a₂ ≡ fst E₃ b
      on-four = Charts.quaternionic t (0 , tt) ((1 , tt) , (0 , tt))
        ∙ UnstableClient.Q.formula 11 (fst (fst thirteen-seven) (0 , tt))
          (fst (fst (Charts.twelve-three t)) ((1 , tt) , (0 , tt)))
        ∙ cong₂ U._·_ (cong (fst (UnstableClient.Q.post 11))
          (pres1 (snd thirteen-seven)) ∙ pres1 (snd (UnstableClient.Q.post 11)))
          (cong (fst E₃) (Charts.mark t)) ∙ U.·IdL _

      one : isInKer f a₁
      one = cong (fst h) (cube-axis c) ∙ cube

      two : isInKer f a₂
      two = cong (fst h) (survived c a₂ ∙ cong (fst NineKernel.stable) (HopfCoordinates.from-six c a₂)
        ∙ cong (fst (iterate 12 3 7)) on-four) ∙ bottom

      plane : (v : fst P) → snd (snd v) ≡ (0 , tt) → isInKer f v
      plane (x , y , z) p = cong (λ j → fst f (x , y , j)) p ∙
        ℤ/2-elim {A = λ i → (j : fst C₂) → isInKer f (i , j , (0 , tt))}
          (ℤ/2-elim {A = λ j → isInKer f ((0 , tt) , j , (0 , tt))} (pres1 (snd f)) two)
          (ℤ/2-elim {A = λ j → isInKer f ((1 , tt) , j , (0 , tt))} one
            (pres· (snd f) a₁ a₂ ∙ cong₂ X._·_ one two ∙ X.·IdL _)) x y

      kernel : (x : fst Nine) → isInKer by-η² x → isInKer h x
      kernel x p = let e = fst (stable c) ; v = invEq e x in cong (fst h) (sym (secEq e x))
        ∙ plane (Shear.shear v) (transport (EtaSquaredPlane.kernel c ElevenOrderEight.nonzero v)
          (cong (fst by-η²) (secEq e x) ∙ p))

abstract
  kernel : (x : fst Nine) → isInKer by-η² x → isInKer h x
  kernel x p = T.rec (X.is-set _ _) (λ c → At.kernel c x p) exists

  detects : (x : fst Nine) → J.R.InBracket (fst (fst (Stem.step 9 0)) x) →
    isInKer by-η² x → Cubical.Data.Empty.⊥
  detects x m p = nonzero _ m (kernel x p)

Comparison = T.∥ Σ[ x ∈ fst A ] J.R.InBracket
  (fst (fst (Stem.step 9 0)) (fst (fst NineSplitting.stable) (fst read x))) ∥₁

live : Comparison → Live
live m = sufficient (T.map (λ { (x , t) → x , detects _ t }) m)
