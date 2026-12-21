{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthEta where

module Even where
  -- The eleventh-stem image of S³ consists of doubles. This holds
  -- already on S⁷, because stabilization is injective on the S⁵ image.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; bijIso)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import BinaryExponent using (commute)
  open import SuspensionComposition using (iterate)
  open import ElevenIntegral using (G; period)
  open import EleventhDescent using (C)
  open import ElevenStability using (Stable; section)
  open import ElevenSevenKernel using (double; injective)
  open import ZetaDescent using (onto-double)
  open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv)
  open import ThirdAxes using (up)
  import ElevenStability
  import ThirdObstruction
  import StableParity
  open import ElevenCanonical using (candidate)
  open IsGroupHom

  rise = iterate 13 2 4
  private
    module A = GroupStr (snd Stable)
    twice = Torsion.scale Stable (π'-comm 22 {A = S₊∙ 13}) 2
    seven-nine = BijectionIsoToGroupEquiv (bijIso double injective onto-double)
    back = GroupEquiv→GroupHom (invGroupEquiv seven-nine)
    lift₇ = compGroupHom section back

    abstract
      unscale : (y z : fst Stable) → pos 2 ℤ[ Stable ]· z ≡ pos 21 ℤ[ Stable ]· y →
        Σ[ v ∈ fst Stable ] pos 2 ℤ[ Stable ]· v ≡ y
      unscale y z t = (z A.· A.inv a) ,
        pres· (snd twice) z (A.inv a)
        ∙ cong₂ A._·_ t (presinv (snd twice) a ∙ cong A.inv (sym (multiply Stable y 2 10)))
        ∙ sym (A.·Assoc y b (A.inv b)) ∙ cong (y A.·_) (A.·InvR b) ∙ A.·IdR _
        where
        a : fst Stable
        a = pos 10 ℤ[ Stable ]· y
        b : fst Stable
        b = pos 20 ℤ[ Stable ]· y

      agrees : (x : fst G) → fst lift₇ (fst up x) ≡ fst rise x
      agrees x = cong (fst back) (cong fst (retEq (fst ElevenStability.image)
        (fst (iterate 13 2 6) x , T.∣ fst (iterate 13 2 2) x , refl ∣₁)))
        ∙ retEq (fst seven-nine) (fst rise x)

  abstract
    stable : (x : fst G) → Σ[ v ∈ fst Stable ] pos 2 ℤ[ Stable ]· v ≡ fst up x
    stable x =
      let d = candidate
          a = StableParity.At.even d (ThirdObstruction.blocked d) (pos 21 ℤ[ G ]· x)
                (sym (multiply G x 8 21) ∙ period x)
          j = fst (fst a)
      in unscale (fst up x) (pos j ℤ[ Stable ]· fst d)
        (commute Stable 2 j (fst d) ∙ snd a ∙ homPresℤ· up x (pos 21))

    seven : (x : fst G) → Σ[ v ∈ fst C ] pos 2 ℤ[ C ]· v ≡ fst rise x
    seven x = let v , t = stable x in fst lift₇ v ,
      sym (homPresℤ· lift₇ v (pos 2)) ∙ cong (fst lift₇) t ∙ agrees x

-- Both η actions vanish on the eleventh-stem image of S³.
-- For the left action this kills E⁵ on π₁₄(S²) before stabilization.
-- The right action includes μ η² η on S¹³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first)
open import SuspensionComposition using (iterate; raise; module Post)
open import HopfLiftDesuspension using (lift-over-sphere)
open import ThreeByThree using (send)
open import ElevenIntegral using (G)
open import ThirdAxes using (up)
open import EleventhDescent using (C)
open Even using (rise; seven; stable)
open import MuProduct using (μη²; module Right)
import StemSeven.EtaPre as Pre
import MuClassification
import EtaTwoStable
open S using (∣_∣₂)

Y = π'Gr 18 (S₊∙ 7)
left : (S₊∙ 8 →∙ S₊∙ 7) → fst C → fst Y
left f x = fst (π'∘∙Hom 18 f) (fst (iterate 17 6 1) x)
right = Right.by-η (S₊∙ 7) 15
stable-right = Right.by-η (S₊∙ 13) 21
hopf = π'∘∙Hom 13 HopfMap
five = iterate 13 1 5

private
  abstract
    twice : (f : S₊∙ 8 →∙ S₊∙ 7) (x : fst C) → pos 2 ℤ[ Y ]· left f x ≡ 1π' 19
    twice f = S.elim (λ _ → S.isSetPathImplicit) λ u →
      send {n = 2} (Pre.With.At.by u (S₊∙ 7)) ∣ f ∣₂ (Chart.period 1 _ (first 4) _)

    onto : isSurjective hopf
    onto = S.elim (λ _ → isProp→isSet T.squash₁) λ f →
      let (v , t) = lift-over-sphere 11 f in T.∣ ∣ v ∣₂ , cong ∣_∣₂ t ∣₁

abstract
  left-zero : (f : S₊∙ 8 →∙ S₊∙ 7) (x : fst G) → left f (fst rise x) ≡ 1π' 19
  left-zero f x = let v , t = seven x in
    cong (left f) (sym t)
      ∙ homPresℤ· (compGroupHom (iterate 17 6 1) (π'∘∙Hom 18 f)) v (pos 2)
      ∙ twice f v

  right-zero : (x : fst G) → isInKer right (fst rise x)
  right-zero x = let v , t = seven x in
    cong (fst right) (sym t) ∙ homPresℤ· right v (pos 2)
      ∙ Right.twice (S₊∙ 7) 15 v

  stable-zero : (x : fst G) → isInKer stable-right (fst up x)
  stable-zero x = let v , t = stable x in
    cong (fst stable-right) (sym t) ∙ homPresℤ· stable-right v (pos 2)
      ∙ Right.twice (S₊∙ 13) 21 v

  μη²η : isInKer stable-right μη²
  μη²η = T.rec (S.squash₂ _ _) (λ c →
    cong (fst stable-right) (sym (EtaTwoStable.At.marked c))
      ∙ stable-zero (EtaTwoStable.At.z c)) MuClassification.exists

  zero : (x : π' 14 (S₊∙ 2)) → isInKer five x
  zero x = T.rec (S.squash₂ _ _) (λ { (v , t) →
    cong (fst five) (sym t) ∙ Post.natural 13 2 1 HopfMap 5 v
      ∙ left-zero (raise 2 1 5 HopfMap) v }) (onto x)
