{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TorsionLifts where

-- Multiplication squares are closed under products of scalars.
-- A map into a reduced group therefore reads a torsion element
-- through any such comparison, even if the source is unbounded.
open import Cubical.Foundations.Prelude hiding (Lift; lift)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import MultipleLift using (Divides)
open import PrimeTransfer using (Reduced; module Powers)
open import ThreeByThree using (Period; send)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

Lift : {X A : Group₀} (p : ℕ) (f : GroupHom X A) → fst A → Type₀
Lift {X} p f y = T.∥ Σ[ x ∈ fst X ] Period p X x × (fst f x ≡ y) ∥₁

module _ {X A : Group₀} (f : GroupHom X A) where
  private
    module X = GroupStr (snd X)
    module A = GroupStr (snd A)
  abstract
    combine : (m n : ℕ) → Divides m f → Divides n f → Divides (m · n) f
    combine m n u v x y e = T.rec T.squash₁ (λ { (z , a , b) → T.map
      (λ { (w , c , d) → w , multiply X w m n ∙ cong (pos m ℤ[ X ]·_) c ∙ a , d })
      (v z y (sym b)) }) (u x (pos n ℤ[ A ]· y) (sym (multiply A y m n) ∙ e))

    nine : Divides 3 f → Divides 9 f
    nine u = combine 3 3 u u

    cubic : Divides 3 f → Divides 27 f
    cubic u = combine 3 9 u (nine u)

    lift : (p : ℕ) → Divides p f → (y : fst A) → Period p A y → Lift p f y
    lift p u y e = u X.1g y (e ∙ sym (pres1 (snd f)))

    kernel : (p : ℕ) → Divides p f → (x : fst X) → isInKer f x →
      T.∥ Σ[ z ∈ fst X ] pos p ℤ[ X ]· z ≡ x ∥₁
    kernel p u x e = T.map (λ { (z , a , _) → z , a }) (u x A.1g (rUnitℤ· A (pos p) ∙ sym e))

  module Read {B : Group₀} (c : Comm X) (u : Divides 3 f) (g : GroupHom X B)
    (small : Reduced 3 B) where
    private
      module B = GroupStr (snd B)
      h = Torsion.scale X c 27
    abstract
      zero : (x : fst X) → Period 27 X x → isInKer f x → isInKer g x
      zero x a e = T.rec (B.is-set _ _) (λ { (z , t) →
        sym (cong (fst g) t) ∙ homPresℤ· g z (pos 3)
          ∙ Powers.reduce 3 B small 4 (fst g z)
              (send {n = 81} g z (multiply X z 27 3 ∙ cong (fst h) t ∙ a)) })
        (kernel 3 u x e)

      agree : (x y : fst X) → Period 27 X x → Period 27 X y →
        fst f x ≡ fst f y → fst g x ≡ fst g y
      agree x y a b e = GroupTheory.·CancelR B (B.inv (fst g y))
        (cong (B._·_ (fst g x)) (sym (presinv (snd g) y)) ∙ sym (pres· (snd g) x _)
          ∙ zero (x X.· X.inv y)
            (pres· (snd h) x _ ∙ cong₂ X._·_ a (presinv (snd h) y ∙ cong X.inv b) ∙ X.·InvR _)
            (pres· (snd f) x _ ∙ cong₂ A._·_ e (presinv (snd f) y) ∙ A.·InvR _)
          ∙ sym (B.·InvR _))

-- A primary class in the image lifts to the same primary component
-- when the exponent of the kernel is known.
module Bound {C X A : Group₀} (d : GroupHom C X) (f : GroupHom X A)
    (exact : (x : fst X) → isInKer f x → isInIm d x)
    (p r m : ℕ) (v : Inverse p m) (bound : (z : fst C) → Period (r · m) C z) where
  private
    module X = GroupStr (snd X)
    i = fst v

  abstract
    raise : (y : fst A) → Period p A y → isInIm f y → Lift (r · p) f y
    raise y a = T.rec T.squash₁ λ { (x , e) → T.map
      (λ { (z , t) → pos i ℤ[ X ]· (pos m ℤ[ X ]· x) ,
        times (pos m ℤ[ X ]· x) (sym (multiply X x (r · p) m)
          ∙ cong (λ j → pos j ℤ[ X ]· x) swap
          ∙ multiply X x (r · m) p ∙ cong (pos (r · m) ℤ[ X ]·_) (sym t)
          ∙ send {n = r · m} d z (bound z)) ,
        homPresℤ· f _ (pos i) ∙ cong (pos i ℤ[ A ]·_)
          (homPresℤ· f x (pos m) ∙ cong (pos m ℤ[ A ]·_) e) ∙ snd v A y a })
      (exact (pos p ℤ[ X ]· x) (homPresℤ· f x (pos p) ∙ cong (pos p ℤ[ A ]·_) e ∙ a)) }
      where
      open import Cubical.Data.Nat using (·-comm; ·-assoc)
      swap : r · p · m ≡ r · m · p
      swap = sym (·-assoc r p m) ∙ cong (r ·_) (·-comm p m) ∙ ·-assoc r m p
      times : (x : fst X) → Period (r · p) X x → Period (r · p) X (pos i ℤ[ X ]· x)
      times x a = sym (multiply X x (r · p) i)
        ∙ cong (λ j → pos j ℤ[ X ]· x) (·-comm (r · p) i)
        ∙ multiply X x i (r · p) ∙ cong (pos i ℤ[ X ]·_) a ∙ rUnitℤ· X (pos i)
