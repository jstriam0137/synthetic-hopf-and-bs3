{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimCubicDescent where

-- The suspension from S⁴ and the products π₁₆(S⁵) α₁₆
-- jointly span π₁₉(S⁵). The proof applies to any homomorphism
-- that kills those two families.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.JamesReading using (module M)
open import HopfLiftDesuspension using (suspend-composite-at)
open import ThreeByThree using (Period)
open import FifthRimGenerator using (K; σ; Index; module Seven; module At)
open import RimShift using (G; F; J₂; E₄; module V; module Hi)
open import RimResidueBasis using (Primitive)
open import RimCubicWitness using (Fibre; right)
open import FourteenthFromFive using (triple)
open import BetaOne using (α₁)
import RimPrimitive as P
import ThirdSquare as Square
import ThirdPrimitive
import InducedTransfer
import RimAxisReduction
import FifthRimBracket as R
import FifthRimTest
import TodaOrientedBoundary as Boundary
open IsGroupHom
open Hi using (δ)

module By {Z : Group₀} (h : GroupHom G Z)
    (bottom : (x : π' 18 (S₊∙ 4)) → isInKer h (fst E₄ x))
    (products : (x : π' 16 (S₊∙ 5)) → isInKer h (fst right x)) where
  private
    module A = GroupStr (snd Z)
    f = compGroupHom V.realize h

    abstract
      kills : (x : fst J₂) → isInKer δ x → isInKer f x
      kills x k = T.rec (A.is-set _ _) (λ { (v , t) →
        cong (fst h) (cong (fst V.realize) (sym t) ∙ V.realize-bottom v) ∙ bottom v }) (Hi.exact x k)

      three : (x : fst J₂) → Period 3 Z (fst f x)
      three x = sym (homPresℤ· h (fst V.realize x) (pos 3))
        ∙ T.rec (A.is-set _ _) (λ { (v , t) → cong (fst h) (sym t) ∙ bottom v }) (triple (fst V.realize x))

      zero : (y : fst J₂) → isInIm right (fst V.realize y) → isInKer f y
      zero y = T.rec (A.is-set _ _) λ { (u , e) → cong (fst h) (sym e) ∙ products u }

    module Test (v : Fibre) where
      open At v using (axis; lift-axis)
      module Tr = InducedTransfer.Along δ axis f kills lift-axis
      g = Tr.map

      abstract
        periodic : (z : fst K) → Period 3 Z (fst g z)
        periodic z = T.rec (A.is-set _ _) (λ { (y , e) →
          cong (pos 3 ℤ[ Z ]·_) (Tr.value z y e) ∙ three y }) (lift-axis z)

        detect : (z : fst K) (y : fst J₂) → isInKer f y →
          (pos 8 ℤ[ F ]· fst axis z) ≡ fst δ (pos 128 ℤ[ J₂ ]· y) → isInKer g z
        detect z y a e = sym (snd (inverse 3 8 2 5 refl) Z _ (periodic z))
          ∙ cong (pos 2 ℤ[ Z ]·_) (sym (homPresℤ· g z (pos 8))
            ∙ Tr.value _ (pos 128 ℤ[ J₂ ]· y) (sym e ∙ sym (homPresℤ· axis z (pos 8)))
            ∙ homPresℤ· f y (pos 128) ∙ cong (pos 128 ℤ[ Z ]·_) a ∙ rUnitℤ· Z (pos 128))
          ∙ rUnitℤ· Z (pos 2)

      module D = ThirdPrimitive.Action (π'-comm 15 {A = S₊∙ 10}) g σ (periodic σ)
      abstract
        generator : (w : fst P.V) → fst P.p ∣ v ∣₂ ≡ fst P.E w → isInKer g σ
        generator w r = T.rec (A.is-set _ _) (λ { (z , y , prim , m , t) →
          D.detect z prim (detect z y (zero y m) t) (pos (Index z)) (sym (Seven.generates z)) })
          (RimAxisReduction.Axis.realize v w r)

        evaluate : (w : fst P.V) → fst P.p ∣ v ∣₂ ≡ fst P.E w →
          (x : fst J₂) → fst δ x ≡ fst (π'∘∙Hom 16 v) σ → isInKer f x
        evaluate w r x e = sym (snd (inverse 3 32 2 21 refl) Z _ (three x))
          ∙ cong (pos 2 ℤ[ Z ]·_) (sym (homPresℤ· f x (pos 32))
            ∙ sym (Tr.value σ (pos 32 ℤ[ J₂ ]· x) (homPresℤ· δ x (pos 32)
              ∙ cong (pos 32 ℤ[ F ]·_) e)) ∙ generator w r)
          ∙ rUnitℤ· Z (pos 2)

    abstract
      connected : isConnectedFun 3 (fst M.bottom)
      connected = isConnectedFunCancel' (fst M.bottom) (λ _ → tt) 3
        (isConnectedComp (λ _ → tt) (fst M.read) 4
          (isConnected→isConnectedFun 4 (isConnectedPath 4 (isConnectedSubtr 5 1 (sphereConnected 5)) _ _))
          (isConnectedFunSubtr 4 8 _ M.read-connected))
        (isConnected→isConnectedFun 3 (isConnectedSubtr 3 2 (sphereConnected 4)))

      stage : isConnected 3 (typ M.stage)
      stage = isConnectedFun→isConnected 3 (isConnectedFunCancel (fst M.bottom) (λ _ → tt) 2
        (isConnectedFunSubtr 2 1 _ connected)
        (isConnected→isConnectedFun 3 (isConnectedSubtr 3 2 (sphereConnected 4))))

    module From (m : Square.Good) where
      open Square.Good m using (a; nonzero)
      module U = R.At m
      abstract
        test : (x : fst J₂) → U.U.Member x → (y : fst G) → isInKer h y
        test x e y = T.rec (A.is-set _ _) (λ { (v , t , p) →
          let w = ∣ a ∘∙ α₁ 1 ∣₂ in
          let r = t ∙ cong ∣_∣₂ (sym (suspend-composite-at 5 8 a (α₁ 1))) in
          let i = GroupStr.inv (snd J₂) x in
          FifthRimTest.By.descent R.z h bottom R.generator v w nonzero r i (sym p)
           (Test.evaluate v w r i (sym p ∙ cong (fst (π'∘∙Hom 16 v)) R.generator)) y })
          (Boundary.witness 16 M.bottom stage connected U.f U.g U.h x e)

  abstract
    descent : (y : fst G) → isInKer h y
    descent y = T.rec (A.is-set _ _) (λ m → T.rec (A.is-set _ _)
      (λ { (x , e) → From.test m x e y }) (R.At.inhabited m)) Square.exists
