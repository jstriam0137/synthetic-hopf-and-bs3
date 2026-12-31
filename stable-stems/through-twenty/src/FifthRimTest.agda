{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthRimTest where

-- For a fixed seventh-stem direction, the lift of the product
-- defines a character on π₁₀ of the James fibre. It is zero on
-- the rim, so a single nonzero suspended projection tests it.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)

private module CyclicImageThree where
  -- A small image bound for a homomorphism factoring through the
  -- connecting morphism of a fibre sequence.
  open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
  open import Cubical.Data.Int using (pos; pos+)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.FiniteFamilyBound using (ImageBound; image-via)
  open IsGroupHom

  module Test {A B Z : Group₀} (d : GroupHom A B) (f : GroupHom A Z)
      (kills : (x : fst A) → isInKer d x → isInKer f x)
      (three : (x : fst A) → pos 3 ℤ[ Z ]· fst f x ≡ GroupStr.1g (snd Z)) where
    private
      module X = GroupStr (snd A)
      module Y = GroupStr (snd B)
      module Q = GroupStr (snd Z)

    abstract
      factors : (x y : fst A) → fst d x ≡ fst d y → fst f x ≡ fst f y
      factors x y p = sym (Q.·IdR _) ∙ cong (fst f x Q.·_) (sym (Q.·InvL (fst f y)))
        ∙ Q.·Assoc _ _ _ ∙ cong (Q._· fst f y)
          (cong (fst f x Q.·_) (sym (presinv (snd f) y)) ∙ sym (pres· (snd f) _ _)
            ∙ kills (x X.· X.inv y) (pres· (snd d) _ _
              ∙ cong₂ Y._·_ p (presinv (snd d) y) ∙ Y.·InvR _))
        ∙ Q.·IdL _

      descent : (x y : fst A) (n : ℕ) →
        pos n ℤ[ B ]· fst d y ≡ fst d (pos 256 ℤ[ A ]· x) →
        pos n ℤ[ Z ]· fst f y ≡ fst f x
      descent x y n p = sym (homPresℤ· f y (pos n))
        ∙ factors (pos n ℤ[ A ]· y) (pos 256 ℤ[ A ]· x) (homPresℤ· d y (pos n) ∙ p)
        ∙ homPresℤ· f x (pos 256) ∙ sym (Q.·IdR _)
        ∙ snd (inverse 3 256 1 85 refl) Z _ (three x)

    module At (y : fst A) where
      power : ℕ → fst Z
      power n = pos n ℤ[ Z ]· fst f y
      values : Fin 3 → fst Z
      values i = power (fst i)

      abstract
        reduce : (n : ℕ) → Σ[ i ∈ Fin 3 ] values i ≡ power n
        reduce zero = (0 , tt) , refl
        reduce 1 = (1 , tt) , refl
        reduce 2 = (2 , tt) , refl
        reduce (suc (suc (suc n))) =
          let i , q = reduce n in i , q ∙ sym (cong (λ k → k ℤ[ Z ]· fst f y) (pos+ 3 n)
            ∙ distrℤ· Z (fst f y) (pos 3) (pos n)
            ∙ cong (Q._· power n) (three y) ∙ Q.·IdL _)

        bound : ((x : fst A) → T.∥ Σ[ n ∈ ℕ ] power n ≡ fst f x ∥₁) →
          ImageBound 3 (fst f)
        bound generates = image-via (fst f) values (λ x → T.map
          (λ { (n , q) → fst (reduce n) , snd (reduce n) ∙ q }) (generates x))
          (λ _ g → T.∣ g , (λ _ _ p → cong values p) ∣₁)

open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.JamesReading using (module M)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import RimShift using (J₂; F; G; E₄; module Hi; module V)
open import FifthRimGenerator using (module At; K; σ)
open import FibreSeventeen using (cover)
open import FifthJamesSurjection using (onto)
open import FourteenthFromFive using (triple)

import StemSeven.EtaPre as Pre
import RimSevenComposite
import RimPrimitive as P
import InducedTransfer
open IsGroupHom
open Hi using (δ)
open ST using (∣_∣₂)

module By (z : S₊∙ 16 →∙ S₊∙ 9) {Z : Group₀} (h : GroupHom G Z)
  (bottom : (x : π' 18 (S₊∙ 4)) → isInKer h (fst E₄ x)) where
  private
    module X = GroupStr (snd Z)
    module B = GroupStr (snd F)
    scale = Torsion.scale F (π'-comm 15 {A = M.Q.fib}) 32
    u = suspMap 15 z
    module S = Pre.With z
    pre = S.At.by M.Q.fib
    k = compGroupHom pre scale

    abstract
      lifts : (x : fst P.H) → isInIm δ (fst k x)
      lifts = ST.elim (λ _ → isProp→isSet T.squash₁) λ v → At.lift-axis v ∣ u ∣₂

    f = compGroupHom V.realize h

    abstract
      kills : (x : fst J₂) → isInKer δ x → isInKer f x
      kills x k = T.rec (X.is-set _ _) (λ { (v , t) →
        cong (fst h) (cong (fst V.realize) (sym t) ∙ V.realize-bottom v) ∙ bottom v }) (Hi.exact x k)

      three : (x : fst J₂) → Period 3 Z (fst f x)
      three x = sym (homPresℤ· h (fst V.realize x) (pos 3))
        ∙ T.rec (X.is-set _ _) (λ { (v , t) → cong (fst h) (sym t) ∙ bottom v }) (triple (fst V.realize x))

    module Test = CyclicImageThree.Test δ f kills three
    module Tfr = InducedTransfer.Along δ k f kills lifts
    g = Tfr.map

    abstract
      periodic : (x : fst P.H) → Period 3 Z (fst g x)
      periodic x = T.rec (X.is-set _ _) (λ { (a , t) →
        cong (pos 3 ℤ[ Z ]·_) (Tfr.value x a t) ∙ three a }) (lifts x)

      rim : (a : π' 10 (S₊∙ 7)) → isInKer g (fst P.r a)
      rim a = Tfr.value _ (GroupStr.1g (snd J₂)) (pres1 (snd δ)
        ∙ sym (cong (fst scale) (sym (S.commute M.rim a))
          ∙ multiply F _ 4 8
          ∙ cong (pos 4 ℤ[ F ]·_) (send {n = 8} (π'∘∙Hom 16 M.rim) _ (RimSevenComposite.composite z a))
          ∙ rUnitℤ· F (pos 4))) ∙ pres1 (snd f)

  abstract
    descent : (s : ∣ u ∣₂ ≡ σ) (v : S₊∙ 10 →∙ M.Q.fib)
      (w : fst P.V) (nz : ¬ (w ≡ 1π' 9)) (e : fst P.p ∣ v ∣₂ ≡ fst P.E w)
      (a : fst J₂) → fst δ a ≡ ∣ v ∘∙ u ∣₂ → isInKer f a →
      (x : fst G) → isInKer h x
    descent s v w nz e a b ha x = T.rec (X.is-set _ _) (λ { (t , c) →
      T.rec (X.is-set _ _) (λ { (y , p) →
        let k₀ = sym (Tfr.value ∣ t ∣₂ y (p ∙ cong (fst (At.axis t)) (sym s))) ∙ vanishes ∣ t ∣₂ in
        T.rec (X.is-set _ _) (λ { (d , r) → T.rec (X.is-set _ _) (λ { (n , q) →
          cong (fst h) (sym r) ∙ sym (Test.descent d y n (cong (pos n ℤ[ F ]·_) p ∙ q))
          ∙ cong (pos n ℤ[ Z ]·_) k₀ ∙ rUnitℤ· Z (pos n) }) (At.generates t c d) }) (onto x) })
        (At.lift-axis t σ) }) cover
      where
      module D = P.At.For ∣ v ∣₂ w nz e g periodic rim
      vanishes : (t : fst P.H) → isInKer g t
      vanishes = D.detects (Tfr.value ∣ v ∣₂ (pos 32 ℤ[ J₂ ]· a)
        (homPresℤ· δ a (pos 32) ∙ cong (fst scale) b)
        ∙ homPresℤ· f a (pos 32) ∙ cong (pos 32 ℤ[ Z ]·_) ha ∙ rUnitℤ· Z (pos 32))
