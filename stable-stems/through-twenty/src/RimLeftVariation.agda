{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimLeftVariation where

-- A change of left nullhomotopy contributes a composite through S¹⁴.
-- Its double lies on the rim. If the projection is zero then the
-- Whitehead coordinate kills that double once more.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (pos; abs)
open import Cubical.Data.Nat using (snotz)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RimSphere using (Q; module M)
open import QuaternionicDegree using (degree-two)
open import RimShift using (F)
open import RimAttachingLift using (b)
open import ThreeByThree using (Period; send)
import QuaternionicAxes as Axis
import QuaternionicRim as Lift
import RimAxis
import FibreConeExcision as Excision
import StemSeven.EtaPre as Pre
import RimSeventeen as P
open IsGroupHom

V = π'Gr 13 M.Q.fib
module Along = Pre.With b
pre = Along.At.by M.Q.fib
p = M.Q.fib→A 16

private
  module A (v : Lift.Lift) where
    module X = Lift.At v
    module Y = RimAxis.Model (fst X.σ)
      (λ r → snotz (sym (degree-two v) ∙ cong abs r))
      X.map X.map-connected Axis.y-connected
  module E = Excision.Attachment 13 7 8 refl (sphereConnected 7) M.rim
    (isConnectedFunSubtr 9 1 _ M.rim-connected)
  t = π'∘∙Hom 13 M.rim
  r = π'∘∙Hom 16 M.rim

  abstract
    exponent : Exponent 2 (π'Gr 13 Q)
    exponent x = T.rec (ST.squash₂ _ _) (λ v → A.Y.bound v x) Lift.exists

    twice : (x : fst V) → isInIm r (pos 2 ℤ[ F ]· fst pre x)
    twice x = T.map (λ { (v , e) → fst (Along.At.by (S₊∙ 7)) v ,
      Along.commute M.rim v ∙ cong (fst pre) e ∙ homPresℤ· pre x (pos 2) })
      (E.kernel _ (homPresℤ· (π'∘∙Hom 13 E.j) x (pos 2) ∙ exponent _))

abstract
  kill : (x : fst V) → isInKer p (fst pre x) → Period 4 F (fst pre x)
  kill x q = T.rec (ST.squash₂ _ _) (λ { (v , e) →
    multiply F _ 2 2 ∙ cong (pos 2 ℤ[ F ]·_) (sym e) ∙ send {n = 2} r v
      (P.kernel v (cong (fst P.top) (sym (P.compare v) ∙ cong (fst p) e
        ∙ homPresℤ· p (fst pre x) (pos 2) ∙ cong (pos 2 ℤ[ P.G ]·_) q
        ∙ rUnitℤ· P.G (pos 2)) ∙ pres1 (snd P.top))) }) (twice x)
