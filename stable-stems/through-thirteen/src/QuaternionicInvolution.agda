{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module QuaternionicInvolution where

-- The quaternionic Whitehead square annihilates the entire
-- two-torsion in π₁₄(S⁷). The key point is that E² : π₁₃(S³) →
-- π₁₅(S⁵) is injective, whereas its analogue on π₆(S³) lands in
-- the even subgroup of π₈(S⁵).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Foundations.HLevels
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.Projection using (D₇)
open import StemSeven.FourthStem using (q; chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (fourteen-seven; six-three; third-stem; module Six)
open import ThreeByThree using (send; Period)
open import HopfLiftDesuspension using (suspend-composite-at)
open import FiveCoextensionSquare using (module Test; module W)
import StemSeven.JamesSuspension as J
import StemSeven.JamesDescent as D
import StemSeven.EtaPre as Pre
import ThirdDoubleSuspension as Lower
open import QuaternionicImage using (E₃; E₄)
open ST using (∣_∣₂)
open IsGroupHom

square = π'∘∙Hom 13 W.w

private
  A = π'Gr 12 (S₊∙ 6)
  E = suspMapπ'Hom {A = S₊∙ 6} 12
  B = π'Gr 13 (S₊∙ 4)
  Y = π'Gr 7 (S₊∙ 5)
  X = π'Gr 5 (S₊∙ 3)
  u = compGroupHom J.first W.E
  module C = Chart 119 D₇ fourteen-seven

  module At (g : S₊∙ 13 →∙ S₊∙ 6) (p : Period 2 A ∣ g ∣₂) where
    a = suspMap 12 g
    f = Pre.With.At.by g (S₊∙ 4)
    h = Pre.With.At.by a (S₊∙ 5)
    b = suspMap 13 a
    v = compGroupHom E (suspMapπ'Hom {A = S₊∙ 7} 13)

    opaque
      annihilate : (t : fst Y) → Period 2 (π'Gr 14 (S₊∙ 5)) (fst h t)
      annihilate = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ z →
        send {n = 2} (π'∘∙Hom 14 z) ∣ b ∣₂ (send {n = 2} v ∣ g ∣₂ p)

      even : (x : fst X) → isInKer h (fst u x)
      even x = cong (fst h) (sym (snd t)) ∙ homPresℤ· h (fst t) (pos 2) ∙ annihilate (fst t)
        where
        t : Σ[ y ∈ fst Y ] pos 2 ℤ[ Y ]· y ≡ fst u x
        t = Chart.divide 23 Y (third-stem 0) 11 2 refl (fst u x)
          (send {n = 12} u x (Chart.period 11 X six-three x))

      zero : (z : S₊∙ 6 →∙ S₊∙ 3) → ∣ z ∘∙ g ∣₂ ≡ 1π' 13
      zero z = Lower.injective _ (cong (fst E₄) (cong ∣_∣₂ (suspend-composite-at 5 12 z g))
        ∙ cong ∣_∣₂ (suspend-composite-at 6 13 (suspMap 5 z) a) ∙ even ∣ z ∣₂)

      bottom : (x : π' 6 (S₊∙ 3)) → isInKer f (fst J.first x)
      bottom = ST.elim (λ _ → ST.isSetPathImplicit) λ z →
        cong ∣_∣₂ (sym (suspend-composite-at 5 12 z g))
          ∙ cong (fst E₃) (zero z) ∙ pres1 (snd E₃)

      killed : isInKer square (fst E ∣ g ∣₂)
      killed = Test.kills q chart B f bottom
        (send {n = 2} (π'∘∙Hom 13 q) ∣ a ∣₂ (send {n = 2} E ∣ g ∣₂ p))

  opaque
    on-suspension : (x : fst A) → Period 2 A x → isInKer square (fst E x)
    on-suspension = ST.elim (λ _ → Cubical.Foundations.HLevels.isSetΠ λ _ → ST.isSetPathImplicit)
      At.killed

opaque
  vanishes : (y : fst D₇) → Period 2 D₇ y → isInKer square y
  vanishes y p = T.rec (ST.squash₂ _ _) (λ { (x , e) →
    let t = e ∙ snd r in cong (fst square) (sym t)
      ∙ on-suspension x (Six.thirteen-mono _ (homPresℤ· E x (pos 2)
        ∙ cong (pos 2 ℤ[ D₇ ]·_) t ∙ p)) }) (D.ToSeven.twice (fst r))
    where
    r : Σ[ z ∈ fst D₇ ] pos 2 ℤ[ D₇ ]· z ≡ y
    r = C.divide 59 2 refl y (multiply D₇ y 30 2 ∙ cong (pos 30 ℤ[ D₇ ]·_) p
      ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· D₇ _)
