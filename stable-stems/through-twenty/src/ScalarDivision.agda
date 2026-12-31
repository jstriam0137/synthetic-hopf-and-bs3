{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ScalarDivision where

-- A multiple coprime to p may be removed from a divisibility test.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RelativeMultiple using (Divisible; Killed)
open IsGroupHom

module At (G : Group₀) (c : Comm G) (p : ℕ) where
  private module U = GroupStr (snd G)
  times : ℕ → fst G → fst G
  times n = pos n ℤ[ G ]·_
  P = Torsion.scale G c p
  Has : fst G → Type₀
  Has = isInIm P

  abstract
    drop : (k a b : ℕ) → a · k ≡ suc (p · b) → (x : fst G) → Has (times k x) → Has x
    drop k a b e x = T.map λ { (v , t) → (times a v U.· U.inv (times b x))
      , pres· (snd P) _ _
        ∙ cong₂ U._·_ (homPresℤ· P v (pos a) ∙ cong (times a) t ∙ sym (multiply G x a k)
          ∙ cong (λ j → times j x) e ∙ cong (x U.·_) (multiply G x p b))
          (presinv (snd P) _)
        ∙ sym (U.·Assoc _ _ _)
        ∙ cong (x U.·_) (U.·InvR _) ∙ U.·IdR _ }

    along : {A : Group₀} (f : GroupHom A G) → Divisible p A → (x : fst A) → Has (fst f x)
    along f d x = T.map (λ { (v , t) → fst f v , sym (homPresℤ· f v (pos p)) ∙ cong (fst f) t }) (d x)

    combine : (x y : fst G) → Has x → Has y → Has (x U.· y)
    combine x y = T.map2 λ { (u , a) (v , b) → (u U.· v) , pres· (snd P) _ _ ∙ cong₂ U._·_ a b }

  abstract
    through : {A B C : Group₀} (f : GroupHom A B) (d : GroupHom B C)
      → ((x : fst B) → isInKer d x → isInIm f x)
      → (k a b : ℕ) → a · k ≡ suc (p · b) → Killed k C
      → (g : GroupHom B G)
      → ((x : fst A) → Has (fst g (fst f x)))
      → (x : fst B) → Has (fst g x)
    through f d exact k a b e small g hit x = drop k a b e (fst g x)
      (T.rec T.squash₁ (λ { (v , t) → subst Has (cong (fst g) t ∙ homPresℤ· g x (pos k)) (hit v) })
        (exact _ (homPresℤ· d x (pos k) ∙ small _)))
