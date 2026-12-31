{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimNineRestriction where

-- A class three degrees above the secondary axis is invisible at three.
-- Its double factors through S²⁶, where the composite has stem six.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; Susp^'; Susp∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.EtaPre using (module With)
open import RimBundle using (d)
open import RimBundle using (Y)
open import RimSpheres using (Bounds)
open import DesuspendPowers using (down)
import CofibrePowers as B
import Cubical.HITs.Pushout as P

X = Susp∙ (Susp^' 22 Y)
A = π'Gr 28 X
G = π'Gr 31 X

private
  u : S₊∙ 26 →∙ X
  u = up 23 d , refl
  module R = B.Cut 28 15 15 refl u (isConnectedSubtr 16 11 (sphereConnected 26))
    (cf-up 16 0 (up 7 d) (λ _ → isConnectedZero _))

  abstract
    bottom : B.Power 31 2 (Susp^' 26 (P.cofib d)) → B.Power 28 2 (typ R.E.Y)
    bottom six = B.along 28 2 (quotient 23 d (idEquiv _))
      (down 3 21 28 2 (c-up 23 0 (isConnectedZero _)) (13 , refl) six)

abstract
  killed : B.Power 31 2 (Susp^' 26 (P.cofib d)) → Bounds → (β : S₊∙ 31 →∙ S₊∙ 28) (a : fst A) →
    pos 4 ℤ[ G ]· fst (With.At.by β X) a ≡ 1π' 32
  killed six b β a = multiply G (fst by a) 2 2 ∙ cong (pos 2 ℤ[ G ]·_) (sym (homPresℤ· by a (pos 2)))
    ∙ T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ G ]·_)
      (cong (fst by) (sym t) ∙ sym (With.commute β u v))
      ∙ B.projects (π'∘∙Hom 31 u) 2 (Bounds.six b north) _ }) (R.lift 2 (bottom six) a)
    where
    by : Cubical.Algebra.Group.Morphisms.GroupHom A G
    by = With.At.by β X
