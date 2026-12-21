{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthInvolutionChoice where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import LowProducts using (η)
open import SuspensionComposition using (iterate)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class; suspended-degree-class)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.EtaPre as Pre
open IsGroupHom

-- Varying the left nullhomotopy by ε₅ adds b to the detected
-- complement. Thus the two components give precisely the choices.
open import Cubical.Foundations.Equiv using (isEquiv; isPropIsEquiv; compEquiv; equivToIso)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; compIso; invIso)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import FifthInvolution using (degree₂; Rep; Null; first; u)
open import FifthInvolutionBracket using (module At; kills)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (module Post)
open import LowClassification using (thirteen-five)
open import NineDetector using (Choice; two)
open import NineGeometric using (A)
open import NineGeometricKernel using (b; survives)
open import NineProducts using (by-η; complex)
open import MuClassification using (Candidate; exists; with-representative; module Charts)
open import ComponentEvaluation using (doubleton)
open import MooreNull using (setChoice)
import NineSplitting as N
import NineQuotient as L
import NineKernel as K
import HopfCoordinates as H
import SixClassification as Six
import FiveClassification as F
import SevenFibre
import SevenLiftDeath
import PrimaryEpsilon as P
import PrimaryStable as R
import TodaIndeterminacy
import ComponentEvaluation
open IsGroupHom

private
  module X = GroupStr (snd A)
  module Y = GroupStr (snd F.A₅)
  module Z = GroupStr (snd N.D)
  back = invGroupEquiv N.five
  e = fst N.stable
  pre = Pre.With.At.by (η 9) (S₊∙ 5)

  module Via (c : Candidate) where
    low = fst (with-representative c)
    abstract
      compare : (v : fst Six.P) →
        fst (fst (L.at-eleven c)) v ≡ fst e (fst v , fst (fst (Charts.twelve-three low)) (snd v))
      compare (x , y) = L.survived c (x , y)
        ∙ cong (fst K.stable) (H.from-six c (x , y) ∙
          cong (λ z → fst SevenLiftDeath.upper (fst SevenFibre.E₆ z))
            (cong (fst (fst Six.suspension)) (cong (fst (fst F.suspension))
              (Charts.quaternionic low x y))))

      axis : fst by-η (fst R.up P.ε₆) ≡ fst e ((0 , tt) , b)
      axis = cong (fst by-η) R.generator ∙ sym (complex c)
        ∙ compare ((0 , tt) , (1 , tt) , (0 , tt))
        ∙ cong (λ z → fst e ((0 , tt) , z)) (Charts.mark low)

  opaque
    product : (x : π' 13 (S₊∙ 5)) → fst R.stable (fst pre x) ≡
      fst by-η (fst R.up (fst P.E₅ x))
    product = S.elim (λ _ → S.isSetPathImplicit) λ g →
      Post.natural 13 12 4 g 6 ∣ η 10 ∣₂

    shift : fst (fst back) (fst pre P.ε₅) ≡ ((0 , tt) , b)
    shift = sym (retEq e (fst (fst back) (fst pre P.ε₅)))
      ∙ cong (invEq e) (cong (fst R.stable) (secEq (fst N.five) (fst pre P.ε₅))
        ∙ product P.ε₅ ∙ T.rec (S.squash₂ _ _) Via.axis exists)
      ∙ retEq e ((0 , tt) , b)

module From (v : Rep) where
  module I = TodaIndeterminacy.For degree₂ (fst v) (η 9)
  open At v using (module B; possible; computes; value; complement)
  Classes = S.∥ Null v ∥₂
  evaluate : Classes → Choice
  evaluate = S.rec setChoice complement

  private
    number : Null v → Fin 2 ≃ Classes
    number p = compEquiv (fst thirteen-five) (isoToEquiv (S.setTruncIso
      (compIso (invIso I.L.comparison) (equivToIso (compPathlEquiv p)))))

    opaque
      different : (p : Null v) (q : B.RightNull) (g : S₊∙ 13 →∙ S₊∙ 5) → ∣ g ∣₂ ≡ P.ε₅ →
        Σ[ t ∈ Null v ] ¬ (complement t ≡ complement p)
      different p q g m = t , λ eq → survives (GroupTheory.·CancelR A (fst (complement p))
        (sym formula ∙ cong fst eq ∙ sym (X.·IdL _)))
        where
        w : Σ[ t ∈ Null v ] Σ[ r ∈ B.RightNull ] B.representative t r ≡ I.translate (B.representative p q) g (const∙ _ _)
        w = I.realize p q g (const∙ _ _)
        t : Null v
        t = fst w
        u₀ : value t ≡ fst pre P.ε₅ Y.· value p
        u₀ = computes t (fst (snd w)) ∙ cong ∣_∣₂ (snd (snd w))
          ∙ cong₂ Y._·_ (cong ∣_∣₂ (cong (g ∘∙_) (Pre.With.to-normal (η 9))) ∙ cong (fst pre) m) (cong₂ Y._·_ (sym (computes p q))
            (kills (1π' 14)) ∙ Y.·IdR _)
        formula : fst (complement t) ≡ b X.· fst (complement p)
        formula = cong snd (cong (fst (fst back)) u₀ ∙ pres· (snd back) _ _
          ∙ cong (Z._· fst (fst back) (value p)) shift)

      hit : (p : Null v) (q : B.RightNull) →
        T.∥ Σ[ t ∈ Null v ] ¬ (complement t ≡ complement p) ∥₁
      hit p q = T.map (λ { (g , m) → different p q g m }) (represent P.ε₅)
        where
        represent : (x : π' 13 (S₊∙ 5)) → T.∥ Σ[ g ∈ (S₊∙ 13 →∙ S₊∙ 5) ] ∣ g ∣₂ ≡ x ∥₁
        represent = S.elim (λ _ → isProp→isSet T.squash₁) λ g → T.∣ g , refl ∣₁

  opaque
    bij : isEquiv evaluate
    bij = T.rec2 (isPropIsEquiv _) (λ p q → T.rec (isPropIsEquiv _)
      (λ { (t , n) → doubleton S.squash₂ setChoice T.∣ number p ∣₁ two evaluate
        ∣ t ∣₂ ∣ p ∣₂ n }) (hit p q)) (Iso.fun S.PathIdTrunc₀Iso (first v)) possible

private
  reps : (x : π' 12 (S₊∙ 5)) → T.∥ Σ[ g ∈ (S₊∙ 12 →∙ S₊∙ 5) ] ∣ g ∣₂ ≡ x ∥₁
  reps = S.elim (λ _ → isProp→isSet T.squash₁) λ g → T.∣ g , refl ∣₁

  connected : (v w : Rep) → T.∥ v ≡ w ∥₁
  connected (g , p) (h , q) = T.map (Σ≡Prop (λ _ → S.squash₂ _ _))
    (Iso.fun S.PathIdTrunc₀Iso (p ∙ sym q))

  module Total = ComponentEvaluation.Family Null setChoice From.evaluate From.bij (reps u) connected

Classes = S.∥ Σ Rep Null ∥₂

equivalence : Classes ≃ Choice
equivalence = Total.equivalence
