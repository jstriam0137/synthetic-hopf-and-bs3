{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryLineParity where

-- A detector on a suspension kernel vanishes exactly on the
-- involutions in its chosen parameter group. If this parameter
-- group has no redundancy, the same test holds in the image.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _^_; _·_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open IsGroupHom

module At {G H K C : Group₀} (f : GroupHom G K) (h : GroupHom G H)
  (w : GroupHom H G) (i : GroupHom C H)
  (cover : (k : ℕ) (x : fst G) → Period (2 ^ k) G x → isInKer f x → isInIm (compGroupHom i w) x)
  (detect : (y : fst H) → isInKer h (fst w y) → Period 2 H y)
  (even : (y : fst H) → Period 2 H y → isInKer h (fst w y)) where
  private
    d = compGroupHom i w
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)

  abstract
    killed : (k : ℕ) (x : fst G) → Period (2 ^ k) G x → isInKer f x →
      isInKer h x → Period 2 G x
    killed k x t p z = T.rec (A.is-set _ _) (λ { (v , q) → subst (Period 2 G) q
      (send {n = 2} w (fst i v) (detect (fst i v) (cong (fst h) q ∙ z))) }) (cover k x t p)

    invisible : isInjective d → (k : ℕ) (x : fst G) → Period (2 ^ k) G x → isInKer f x →
      Period 2 G x → isInKer h x
    invisible mono k x t p z = T.rec (B.is-set _ _) (λ { (v , q) → cong (fst h) (sym q)
      ∙ even (fst i v) (send {n = 2} i v (mono _ (homPresℤ· d v (pos 2)
        ∙ cong (pos 2 ℤ[ G ]·_) q ∙ z))) }) (cover k x t p)

  module Test (k : ℕ) (x : fst G) (t : Period (2 ^ k) G x) (m : ℕ) (p : Period m K (fst f x)) where
    private
      y = pos m ℤ[ G ]· x
      abstract
        order : Period (2 ^ k) G y
        order = sym (multiply G x (2 ^ k) m)
          ∙ cong (λ j → pos j ℤ[ G ]· x) (·-comm (2 ^ k) m)
          ∙ multiply G x m (2 ^ k) ∙ cong (pos m ℤ[ G ]·_) t ∙ rUnitℤ· G (pos m)
        zero : isInKer f y
        zero = homPresℤ· f x (pos m) ∙ p
    abstract
      down : isInjective d → Period (2 · m) G x → Period m H (fst h x)
      down mono z = sym (homPresℤ· h x (pos m)) ∙ invisible mono k y order zero
        (sym (multiply G x 2 m) ∙ z)
      up : Period m H (fst h x) → Period (2 · m) G x
      up z = multiply G x 2 m ∙ killed k y order zero (homPresℤ· h x (pos m) ∙ z)
