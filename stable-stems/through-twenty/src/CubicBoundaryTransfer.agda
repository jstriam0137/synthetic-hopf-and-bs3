{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicBoundaryTransfer where

-- Consider D → A → B → C → E. If C is cyclic with ternary
-- part of order three, any nonzero 3-periodic boundary forces
-- the image of B in C to have no 3-torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; Inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MultipleLift using (Divides)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period; Reflects)
open import ChosenCharts using (C)
open import CubicImageKernel using (thirds)
open import PrimaryHeight using (powers; cancel)
open import RelativeMultiple using (Killed)
import CoprimeComparison

module Cyclic {X Y : Group₀} (d : GroupHom X Y)
    (n m : ℕ) (size : suc n ≡ m · 3) (inv : Inverse 3 m)
    (e : GroupEquiv (C (suc n)) X)
    (u : fst Y) (period : Period 3 Y u) (live : ¬ (u ≡ GroupStr.1g (snd Y))) where
  private
    module X = GroupStr (snd X)
    module Y = GroupStr (snd Y)
    module Q = Chart n X e
    g = Q.generator

    abstract
      kill : (a : ℕ) → isInKer d (pos a ℤ[ X ]· g) → (y : fst X) → Period a Y (fst d y)
      kill a p y = sym (homPresℤ· d y (pos a)) ∙ cong (fst d)
        (cong (pos a ℤ[ X ]·_) (sym (Q.generates y)) ∙ powers X g a (fst (invEq (fst e) y)))
        ∙ homPresℤ· d _ (pos (fst (invEq (fst e) y)))
        ∙ cong (pos (fst (invEq (fst e) y)) ℤ[ Y ]·_) p ∙ rUnitℤ· Y _

      reduce : (a : ℕ) → Period m X (pos (a · 3) ℤ[ X ]· g)
      reduce a = cong (pos m ℤ[ X ]·_) (multiply X g a 3)
        ∙ powers X (pos 3 ℤ[ X ]· g) m a
        ∙ cong (pos a ℤ[ X ]·_) (sym (multiply X g m 3)
          ∙ cong (λ j → pos j ℤ[ X ]· g) (sym size) ∙ Q.period g)
        ∙ rUnitℤ· X _

  abstract
    reflect : isInIm d u → Reflects 3 d
    reflect im x t h = cancel {X} 3 m inv x t
      (T.rec (X.is-set _ _) (λ { (v , q) →
        let k = fst (invEq (fst e) x)
            a = subst (Period k Y) q (kill k (cong (fst d) (Q.generates x) ∙ h) v)
            j , r = thirds Y u period live k a
        in cong (pos m ℤ[ X ]·_) (sym (Q.generates x) ∙ cong (λ l → pos l ℤ[ X ]· g) r)
          ∙ reduce j }) im)

module Exact {D A B X Y : Group₀} (c : Comm A)
    (i : GroupHom D A) (f : GroupHom A B) (h : GroupHom B X) (d : GroupHom X Y)
    (left : (x : fst A) → isInKer f x → isInIm i x)
    (right : (x : fst B) → isInKer h x → isInIm f x)
    (middle : (x : fst B) → isInIm f x → isInKer h x)
    (next : (x : fst X) → isInIm h x → isInKer d x) where
  private module R = CoprimeComparison.Along 3 c f

  abstract
    divide : (r : ℕ) → Inverse r 3 → Killed r D → Reflects 3 d → Divides 3 f
    divide r inv k reflect = R.square (R.kernel r inv (λ x a →
      T.rec (GroupStr.is-set (snd A) _ _) (λ { (v , p) →
        subst (Period r A) p (send {n = r} i v (k v)) }) (left x a)))
      (λ y a → right y (reflect (fst h y) (sym (homPresℤ· h y (pos 3)) ∙ middle _ a)
        (next _ T.∣ y , refl ∣₁)))
