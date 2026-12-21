{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourthHopfOdd where
-- An element in the kernel of E : π₁₄(S⁴) → π₁₅(S⁵) has odd Hopf coefficient.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FiveFibre using (James; Agreement)
open import QuaternionicImage using (B; G) renaming (E₄ to up)
open import MarkedSeventh using (seventh-stem)
open import UnstableClient using (fourteen-seven)
import StemSeven.Signs as Signs
import OddFourthReduction
import EtaFourfold
import EtaEvenImage
import EtaOddLift
import FiveFibre
import FiveJames
import LoopHopf
open import Cubical.Data.Sigma using (_×_)
open IsGroupHom

open OddFourthReduction.Coordinates using (top; module C; module V)
Witness = Σ[ a ∈ fst G ] isInKer up a × (¬ Signs.At.Half B (fst top a))

private
  module E = EtaFourfold.Test (π'-comm 12 {A = S₊∙ 7}) top fourteen-seven (seventh-stem 0)
  module On (j : James) (p : Agreement j) where
    module L = EtaOddLift.On j p
    module Q = LoopHopf.Between (S₊∙ 4) (S₊∙ 8)
    module W = Q.With j (FiveFibre.On.j j p) (λ _ → refl) 13
    Lifted : fst G → Type₀
    Lifted a = fst L.i a ≡ pos 15 ℤ[ L.K ]· fst L.d V.generator

    abstract
      dies : (a : fst G) → Lifted a → isInKer up a
      dies a t = W.square a ∙ cong (fst (Q.Source.up 13))
        (cong (fst (L.J.F.fib→A 13)) (t ∙ sym (homPresℤ· L.d V.generator (pos 15)))
          ∙ L.D.zero 13 (pos 15 ℤ[ π'Gr 15 (S₊∙ 9) ]· V.generator)) ∙ pres1 (snd (Q.Source.up 13))

      odd : (a : fst G) → Lifted a → ¬ Signs.At.Half B (fst top a)
      odd a t (b , r) = T.rec isProp⊥ (λ { (v , e , b , u , w) → Detect.impossible v e b u w })
        (EtaEvenImage.On.witness j p)
        where
        v : pos 4 ℤ[ B ]· fst EtaOddLift.read a ≡ 1π' 14
        v = sym (multiply B (fst top a) 4 15) ∙ cong (pos 60 ℤ[ B ]·_) (sym r)
          ∙ sym (multiply B b 60 2) ∙ C.period b
        module Detect = E.Detect (π'-comm 12 {A = L.J.F.fib}) L.i L.d L.kernel a t v


      witness : T.∥ Witness ∥₁
      witness = T.map (λ { (a , t) → a , dies a t , odd a t }) L.lift₁₅

abstract
  exists : T.∥ Witness ∥₁
  exists = T.rec T.squash₁ (λ { (j , p) → On.witness j p }) FiveJames.extension
