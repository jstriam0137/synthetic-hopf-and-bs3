{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimSixteen where

-- Passing from the looped bottom inclusion to the whole second
-- James stage costs one doubling, from π₁₇(S¹⁵).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp∙; Susp^'; north)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.NineRunExcision using (up; compose; quotient; c-up; cf-up; move-exp)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.PairCollapse using (module Under)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import SecondStem using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspendedClasses using (pointed; step)
open import QuaternionicAxes using (X; Y; b; y-connected; b-connected)
open import QuaternionicRim using (w; rim; rim-connected)
import FibreConeConnectivity
import FibreConeExcision as Ex
import RimSphere as R

private
  open IsGroupHom
  open import RimAxes using (Σ₈; lift₈)

  module Cone = FibreConeConnectivity.For 2 7 (fst b) (pt Y) (fst rim)
    y-connected b-connected rim-connected

  Z = Σ₈ (P.cofib (fst w))
  V = π'Gr 16 (Σ₈ (typ Y))
  i : typ X → P.cofib (fst w)
  i = P.inr
  inc = π'∘∙Hom 16 (lift₈ i)
  post = π'∘∙Hom 16 (lift₈ Cone.map)
  bottom = π'∘∙Hom 16 (lift₈ (fst b))

  module E = Ex.Attachment 16 11 7 refl
    (c-up 8 4 (isConnectedPath 4 (sphereConnected 4) _ _)) (lift₈ i)
    (cf-up 8 0 i (λ _ → isConnectedZero _))

  abstract
    top : Exponent 2 (π'Gr 16 E.Y)
    top = move-exp 16 2 (quotient 8 i (Under.sphere (fst w)))
      (isConnectedSubtr 2 14 (sphereConnected 15)) (ptSn 15)
      (Chart.period 1 _ (second-stem 11)) (pt E.Y)

    triangle : (x : π' 17 (Σ₈ (typ X))) → fst post (fst inc x) ≡ fst bottom x
    triangle = S.elim (λ _ → S.isSetPathImplicit) λ z →
      pointed (isConnectedSubtr 3 9 (c-up 8 4 y-connected)) _ _
        (cong (_∘ fst z) (sym (compose 8 Cone.map i)))

  Low = (x : π' 17 (Σ₈ (typ X))) → Period 8 V (fst bottom x)

  abstract
    cover : Low → Exponent 16 V
    cover low x = T.rec (S.squash₂ _ _) (λ { (v , p) →
      multiply V x 8 2 ∙ cong (pos 8 ℤ[ V ]·_)
        (cong (pos 2 ℤ[ V ]·_) (sym p) ∙ sym (homPresℤ· post v (pos 2)))
      ∙ T.rec (S.squash₂ _ _) (λ { (t , q) →
          cong (pos 8 ℤ[ V ]·_) (cong (fst post) (sym q) ∙ triangle t) ∙ low t })
          (E.kernel _ (homPresℤ· (π'∘∙Hom 16 E.j) v (pos 2) ∙ top _)) })
      (post-surjective 16 (lift₈ Cone.map) (cf-up 8 10 Cone.map Cone.map-connected) x)

    one : Low → Exponent 16 (π'Gr 16 (Susp∙ (typ R.Q)))
    one low = move-exp 16 16 R.quotient (isConnectedSubtr 2 10 (c-up 8 4 y-connected))
      north (cover low) north

  e = step R.Q 9 15 R.connected (2 , refl)
  h = GroupEquiv→GroupHom e

abstract
  bound : Low → Exponent 16 (π'Gr 15 R.Q)
  bound low x = sym (retEq (fst e) _)
    ∙ cong (invEq (fst e)) (homPresℤ· h x (pos 16) ∙ one low _ ∙ sym (pres1 (snd h)))
    ∙ retEq (fst e) _
