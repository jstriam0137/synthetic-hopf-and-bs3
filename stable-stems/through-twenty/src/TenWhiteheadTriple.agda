{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TenWhiteheadTriple where

-- The iterated Whitehead product lies in the kernel of the
-- James comparison at S¹⁰. In particular three times the
-- product and its suspension both vanish.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
import WhiteheadProductCell

private module WhiteheadFibreAction where
  -- A product test in a homotopy fibre. A class null under
  -- the projection acts through the loop action on the fibre,
  -- so its Whitehead products vanish.

  open import Cubical.Foundations.Path using (compPath→Square; compPathl-cancel)
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
  open import Cubical.Homotopy.Group.LES using (module π'LES)

  module At (n m : ℕ) {X : Pointed₀} (f : S₊∙ (2 + n) →∙ X) (g : S₊∙ (2 + m) →∙ X)
      {A B : Pointed₀} (h : A →∙ B) (j : typ X → typ (π'LES.fib h)) where
    module P = WhiteheadProductCell.At n m f g
    module W = P.After j
    private
      F = π'LES.fib h
      D = S₊ (2 + n)
      E = S₊ (2 + m)
      x = ptSn (2 + n)
      y = ptSn (2 + m)
      i : D → typ F
      i a = j (fst f a)
      k : E → typ F
      k b = j (fst g b)

      abstract
        move : {a b : typ A} (p : a ≡ b) (t : fst h b ≡ pt B) →
          Path (typ F) (a , cong (fst h) p ∙ t) (b , t)
        move p t = ΣPathP (p , compPath→Square
          {p = cong (fst h) p} {q = refl} {r = cong (fst h) p ∙ t} {s = t} (rUnit _))

    module Given (e : (b : S₊ (2 + m)) → fst (j (fst g b)) ≡ fst (j (fst f (ptSn (2 + n))))) where
      private
        z : E → typ (Ω B)
        z b = sym (snd (i x)) ∙ cong (fst h) (sym (e b)) ∙ snd (k b)
        t : D → E → typ F
        t a b = fst (i a) , snd (i a) ∙ z b

        abstract
          extend : z y ≡ refl → W.Extension
          extend p = t ,
            (λ a → cong (fst (i a) ,_) (cong (snd (i a) ∙_) p ∙ sym (rUnit _))) ,
            (λ b → cong (fst (i x) ,_) (compPathl-cancel (snd (i x))
              (cong (fst h) (sym (e b)) ∙ snd (k b))) ∙ move (sym (e b)) (snd (k b)))

      abstract
        trivial : isConnected 3 (typ B) → isConnected 3 (typ (π'LES.fib h)) →
          T.∥ ((s : P.S) → j (P.w s) ≡ j (pt X)) ∥₁
        trivial c d = Tr.rec T.squash₁ (λ p → W.annihilate d (extend p))
          (fst (isConnectedPath 1 (isConnectedPath 2 c _ _) (z y) refl))

open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Whitehead using ([_∣_])
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import CellObstruction using (pointed)
open import ThreeByThree using (Period)
open import TenLetterComparison using (James; Agreement; extension)
open import TenLetterFibre using (X; σ)
import TenLetterFibre

import LoopHopf

ι = idfun∙ X
square : S₊∙ 19 →∙ X
square = [ ι ∣ ι ]
triple : S₊∙ 28 →∙ X
triple = [ ι ∣ square ]

G = π'Gr 27 X
E = suspMapπ'Hom {A = X} 27
value : fst G
value = ∣ triple ∣₂

private module First = WhiteheadProductCell.At 8 8 ι ι
module Second = WhiteheadProductCell.At 8 17 ι square

private
  module A = First.After (fst σ)
  abstract
    null : T.∥ ((t : S₊ 19) → fst σ (fst square t) ≡ fst σ (pt X)) ∥₁
    null = A.annihilate (isConnectedSubtr 3 8 (isConnectedPath 11 (sphereConnected 11) _ _))
      ((λ x y → fst σ x ∙ fst σ y) ,
       (λ x → cong (fst σ x ∙_) (snd σ) ∙ sym (rUnit _)) ,
       (λ y → cong (_∙ fst σ y) (snd σ) ∙ sym (lUnit _)))

module On (h : James) (a : Agreement h) where
  module L = TenLetterFibre.On h a
  private
    module W = WhiteheadFibreAction.At 8 17 ι square h (fst L.j)
    module H = LoopHopf.Between X (S₊∙ 20)
    module R = H.With h L.j (λ _ → refl) 27
    r = compGroupHom R.project (H.Source.up 27)

  abstract
    kernel : isInKer L.include value
    kernel = pointed (L.j ∘∙ triple) (T.rec T.squash₁ (λ p → T.map
      (λ e → fst L.j (pt X) , funExt e)
      (W.Given.trivial p (isConnectedSubtr 3 18 (isConnectedPath 21 (sphereConnected 21) _ _))
        (isConnectedSubtr 3 8 L.target))) null)

    zero : isInKer E value
    zero = R.square value ∙ cong (fst r) kernel ∙ IsGroupHom.pres1 (snd r)

abstract
  period : Period 3 G value
  period = T.rec (S.squash₂ _ _) (λ { (h , a) → On.L.kernel h a value (On.kernel h a) }) extension

  killed : isInKer E value
  killed = T.rec (S.squash₂ _ _) (λ { (h , a) → On.zero h a }) extension
