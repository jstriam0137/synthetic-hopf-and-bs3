{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthIntegral where

-- The integral lower calculation in the twelfth stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (isConnectedSuspMap; suspMap)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.EtaPre using (module With)
open import UnstableClient using (quaternionic)
open import ThreeByThree using (send)
open import TwelfthCellTest using (Clear)
open import TwelfthAtSeven using (on-seven)
import MuClassification as Mu
import SixClassification as Six
import SevenClassification as Seven
import EighthClassification as Eight
import TwelfthLower
import TwelfthStem
import TwelfthReadout
import TwelfthIntegralLift
import TwelfthQuaternion as Q
open TwelfthLower.AtSix using (double)
open IsGroupHom

private
  abstract
    push : {A B : Group₀} → GroupEquiv A B → Exponent 2 A → Exponent 2 B
    push {A} {B} e h x = let y = invEq (fst e) x in
      cong (pos 2 ℤ[ B ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) y (h y)

    bit : Exponent 2 Mu.C₂
    bit = ℤ/2-elim {A = λ i → pos 2 ℤ[ Mu.C₂ ]· i ≡ GroupStr.1g (snd Mu.C₂)} refl refl

    sixteen : Exponent 2 (π'Gr 15 (S₊∙ 7))
    sixteen = push Seven.splitting (λ { (v , t) → ≡-× (push Six.suspension Mu.Five.exponent v) (bit t) })

    eighteen : Exponent 2 (π'Gr 17 (S₊∙ 10))
    eighteen = push (Eight.eighth-stem 0) (λ { (v , t) → ≡-× (bit v) (bit t) })

    product : Clear (S₊∙ 16)
    product f = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      T.rec (ST.squash₂ _ _) (λ { (β , q) → cong (fst (π'∘∙Hom 18 f)) (cong ST.∣_∣₂ (sym q))
        ∙ on-seven 1 _ (send {n = 2} (With.At.by β (S₊∙ 7)) ST.∣ f ∣₂ (sixteen ST.∣ f ∣₂)) })
        (isConnectedSuc→isSurjection {n = 0}
          (isConnectedFunSubtr 1 11 _ (isConnectedSuspMap 17 14)) u)

abstract
  fourfold : (x : fst Q.D) → isInKer Q.fourfold x
  fourfold = TwelfthReadout.fourfold on-seven Q.product product eighteen

  triple : (x : fst Q.V) → isInKer Q.triple x
  triple x = Q.bottom x ∙ fourfold (snd (invEq (fst (quaternionic 14)) x))

  low : TwelfthStem.LowZero
  low x = on-seven 4 _ (sym (homPresℤ· double x (pos 16))
    ∙ T.rec (ST.squash₂ _ _) (λ { (v , p) → cong (fst double) (sym p) ∙ triple v })
      (TwelfthIntegralLift.desuspend x))

  seven : isContr (π' 19 (S₊∙ 7))
  seven = TwelfthStem.seven-zero low

  eight : isContr (π' 20 (S₊∙ 8))
  eight = isOfHLevelRespectEquiv 0 (fst TwelfthLower.Middle.seven) seven

  nine : isContr (π' 21 (S₊∙ 9))
  nine = isOfHLevelRespectEquiv 0 (fst TwelfthLower.Middle.double) seven
