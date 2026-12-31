{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSixExponent where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)

private module DoublingColumn where
  -- For A → G → Y exact and a homomorphism P : Y → G over doubling,
  -- decompose 2x into its A-part and P(Hx). This simultaneously bounds
  -- the exponent of G and controls its image after killing P.
  open import Cubical.Data.Nat using (ℕ; _·_)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open IsGroupHom

  module Exact {A G Y : Group₀} (c : Comm G)
    (u : GroupHom A G) (f : GroupHom G Y)
    (cover : (x : fst G) → isInKer f x → isInIm u x)
    (s : GroupHom Y G) (read : (y : fst Y) → fst f (fst s y) ≡ pos 2 ℤ[ Y ]· y) where

    private
      module B = GroupStr (snd G)
      module V = GroupStr (snd Y)
      module Parts (x : fst G) where
        y z v : fst G
        y = pos 2 ℤ[ G ]· x
        v = fst s (fst f x)
        z = y B.· B.inv v

        abstract
          split : y ≡ z B.· v
          split = sym (B.·IdR y) ∙ cong (y B.·_) (sym (B.·InvL v)) ∙ B.·Assoc y (B.inv v) v

          zero : isInKer f z
          zero = pres· (snd f) y (B.inv v) ∙ cong₂ V._·_ (homPresℤ· f x (pos 2))
            (presinv (snd f) v ∙ cong V.inv (read (fst f x))) ∙ V.·InvR _

    abstract
      exponent : (k : ℕ) → ((a : fst A) → Period 2 A a) →
        ((y : fst Y) → Period (k · 2) G (fst s y)) →
        (x : fst G) → Period ((k · 2) · 2) G x
      exponent k exp half x = multiply G x (k · 2) 2 ∙ cong (pos (k · 2) ℤ[ G ]·_) split
        ∙ pres· (snd (Torsion.scale G c (k · 2))) z v
        ∙ cong₂ B._·_ period (half (fst f x)) ∙ B.·IdL _
        where
        open Parts x
        period : Period (k · 2) G z
        period = multiply G z k 2 ∙ cong (pos k ℤ[ G ]·_)
          (T.rec (B.is-set _ _) (λ { (w , p) → cong (pos 2 ℤ[ G ]·_) (sym p)
            ∙ send {n = 2} u w (exp w) }) (cover z zero)) ∙ rUnitℤ· G (pos k)

      descend : {D : Group₀} (g : GroupHom G D) → ((y : fst Y) → isInKer g (fst s y)) →
        (x : fst G) → isInIm (compGroupHom u g) (pos 2 ℤ[ D ]· fst g x)
      descend {D} g kill x = T.map (λ { (w , p) → w ,
        cong (fst g) p ∙ sym (P.·IdR _) ∙ cong (fst g z P.·_) (sym (kill (fst f x)))
        ∙ sym (pres· (snd g) z v) ∙ cong (fst g) (sym split) ∙ homPresℤ· g x (pos 2) }) (cover z zero)
        where
        open Parts x
        module P = GroupStr (snd D)

open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ThreeByThree using (Period)
open import SixHopfParity using (I₁₁; id₁₁; module L)
open import SixteenSixExact using (A₅; A₆; Y; E₅; H; module On)
open import SixteenSixDouble using (E₆)

import SixteenSixDouble as D
import SixteenSixHalf as K
import SixJames
open S using (∣_∣₂)

c = π'-comm 20 {A = S₊∙ 6}
A₇ = π'Gr 22 (S₊∙ 7)
Up = compGroupHom E₅ E₆
Previous = (x : fst A₅) → Period 2 A₅ x

private
  module At (h : SixJames.James) (p : SixJames.Agreement h) where
    module With (w : S₊∙ 11 →∙ S₊∙ 6)
      (q : fst (L.H h 9) ∣ w ∣₂ ≡ pos 2 ℤ[ I₁₁ ]· id₁₁) where
      module P = D.On.With h p w q
      module B = DoublingColumn.Exact c E₅ (H h) (On.exact h p) P.s P.full

      abstract
        bound : Previous → (x : fst A₆) → Period 504 A₆ x
        bound a = B.exponent 126 a (K.half w)

        descend : (x : fst A₆) → isInIm Up (pos 2 ℤ[ A₇ ]· fst E₆ x)
        descend = B.descend E₆ P.killed

    abstract
      bound : Previous → (x : fst A₆) → Period 504 A₆ x
      bound a x = T.rec (S.squash₂ _ _) (λ { (w , q) → With.bound w q a x }) (D.On.exists h p)

      descend : (x : fst A₆) → isInIm Up (pos 2 ℤ[ A₇ ]· fst E₆ x)
      descend x = T.rec T.squash₁ (λ { (w , q) → With.descend w q x }) (D.On.exists h p)

abstract
  exponent : Previous → (x : fst A₆) → Period 504 A₆ x
  exponent a x = T.rec (S.squash₂ _ _) (λ { (h , p) → At.bound h p a x }) SixJames.extension

  descend : (x : fst A₆) → isInIm Up (pos 2 ℤ[ A₇ ]· fst E₆ x)
  descend x = T.rec T.squash₁ (λ { (h , p) → At.descend h p x }) SixJames.extension
