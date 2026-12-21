{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthTransfer where

-- A two-primary class in the target need not come with a two-primary
-- lift. Divide in the second comparison kernel first. The odd factors
-- can then be removed in the target without integral finiteness.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import BinaryExponent using (cancel; commute; coprime)
open IsGroupHom

module At {A B C : Group₀} (c : Comm A)
  (f : GroupHom A B) (g : GroupHom B C)
  (onto : isSurjective (compGroupHom f g))
  (multiple : (x : fst B) → isInIm f (pos 240 ℤ[ B ]· x))
  (killed : (x : fst A) → isInKer f x → Period 2 A x)
  (roots : (x : fst B) → isInKer g x →
    T.∥ Σ[ u ∈ fst B ] isInKer g u × (pos 512 ℤ[ B ]· u ≡ pos 240 ℤ[ B ]· x) ∥₁)
  (vanish : (x : fst A) → Period 64 A x → isInKer (compGroupHom f g) x) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module Z = GroupStr (snd C)
    scale = Torsion.scale A c 32
    d = compGroupHom f g
    abstract
      compare : (x u : fst B) →
        pos 512 ℤ[ B ]· u ≡ pos 240 ℤ[ B ]· (pos 2 ℤ[ B ]· x) →
        pos 32 ℤ[ B ]· (pos 225 ℤ[ B ]· x) ≡ pos 32 ℤ[ B ]· (pos 240 ℤ[ B ]· u)
      compare x u p = commute B 32 225 x
        ∙ multiply B _ 15 15
        ∙ cong (pos 15 ℤ[ B ]·_) (sym (multiply B x 15 32)
          ∙ multiply B x 240 2 ∙ sym p ∙ multiply B u 16 32)
        ∙ sym (multiply B _ 15 16) ∙ commute B 240 32 u

      same : (v w : fst A) →
        pos 32 ℤ[ B ]· fst f v ≡ pos 32 ℤ[ B ]· fst f w → fst d v ≡ fst d w
      same v w eq = GroupTheory.·CancelR C (Z.inv (fst d w))
        (sym (pres· (snd d) v (X.inv w) ∙ cong (fst d v Z.·_) (presinv (snd d) w))
          ∙ vanish z (multiply A z 2 32 ∙ killed (fst scale z) small) ∙ sym (Z.·InvR _))
        where
        z : fst A
        z = v X.· X.inv w
        small : isInKer f (fst scale z)
        small = cong (fst f) (pres· (snd scale) v (X.inv w)
            ∙ cong (fst scale v X.·_) (presinv (snd scale) w))
          ∙ pres· (snd f) (fst scale v) (X.inv (fst scale w))
          ∙ cong₂ Y._·_ (homPresℤ· f v (pos 32) ∙ eq)
            (presinv (snd f) (fst scale w) ∙ cong Y.inv (homPresℤ· f w (pos 32)))
          ∙ Y.·InvR _

      adjust : (x a : fst A) → fst d a ≡ Z.1g →
        pos 32 ℤ[ B ]· (pos 225 ℤ[ B ]· fst f x) ≡ pos 32 ℤ[ B ]· fst f a →
        Period 225 C (fst d x)
      adjust x a q e = sym (homPresℤ· d x (pos 225)) ∙ same _ a
        (cong (pos 32 ℤ[ B ]·_) (homPresℤ· f x (pos 225)) ∙ e) ∙ q

      point : (x : fst A) → Period 2 C (fst d x) → fst d x ≡ Z.1g
      point x t = coprime C 112 1 _ (T.rec (Z.is-set _ _) (λ { (u , q , p) →
        T.rec (Z.is-set _ _) (λ { (a , h) →
          adjust x a (cong (fst g) h ∙ homPresℤ· g u (pos 240)
            ∙ cong (pos 240 ℤ[ C ]·_) q ∙ rUnitℤ· C (pos 240))
            (compare (fst f x) u p ∙ cong (pos 32 ℤ[ B ]·_) (sym h)) }) (multiple u) })
        (roots _ (homPresℤ· g (fst f x) (pos 2) ∙ t))) t

      single : (y : fst C) → Period 2 C y → y ≡ Z.1g
      single y t = T.rec (Z.is-set _ _) (λ { (x , q) → sym q ∙ point x
        (cong (pos 2 ℤ[ C ]·_) q ∙ t) }) (onto y)

  abstract
    complete : (k : ℕ) (y : fst C) → Period (2 ^ k) C y → y ≡ Z.1g
    complete = cancel {G = C} single
