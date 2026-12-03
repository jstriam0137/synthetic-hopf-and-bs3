{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberQuotientNaturality where

-- Full pointed quotient naturality for the actual specified-square
-- cofiber map. The basepoint square of the supplied arrow homotopy is
-- essential; the underlying functions alone do not prove this equality.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import HopfInvariantOne.Geometry.CofiberCounit as Cof

private
  rectangle : ∀ {ℓ} {X : Type ℓ} {x y z w o : X}
    (p : x ≡ y) (q : y ≡ z) (r : x ≡ w) (s : w ≡ z)
    (h : o ≡ w) (k : o ≡ z)
    → p ∙ q ≡ r ∙ s → h ∙ s ≡ k
    → sym p ∙ r ∙ sym h ≡ q ∙ sym k
  rectangle p q r s h k square triangle =
    cong (λ v → sym p ∙ r ∙ v) (sym cancel-triangle)
    ∙ cong (sym p ∙_) (assoc r s (sym k))
    ∙ cong (λ v → sym p ∙ v ∙ sym k) (sym square)
    ∙ cong (sym p ∙_) (sym (assoc p q (sym k)))
    ∙ assoc (sym p) p (q ∙ sym k)
    ∙ cong (_∙ (q ∙ sym k)) (lCancel p)
    ∙ sym (lUnit (q ∙ sym k))
    where
    cancel-triangle : s ∙ sym k ≡ sym h
    cancel-triangle = cong (s ∙_) (cong sym (sym triangle))
      ∙ cong (s ∙_) (symDistr h s)
      ∙ assoc s (sym s) (sym h)
      ∙ cong (_∙ sym h) (rCancel s)
      ∙ sym (lUnit (sym h))

module Construction {ℓ : Level} {A B A' B' : Pointed ℓ}
  (f : A →∙ B) (g : A' →∙ B') (a : A →∙ A') (b : B →∙ B')
  (square : b ∘∙ f ≡ g ∘∙ a) where

  map = Cof.cofiber-map∙ (f .fst) (g .fst) (a .fst) (b .fst)
    (λ x i → square i .fst x)

  private
    inclusion : typ B' → cofib (g .fst)
    inclusion = inr

    cone : (x : typ A') → Path (cofib (g .fst)) (inl tt) (inr (g .fst x))
    cone = push

    p = cong (b .fst) (f .snd)
    q = b .snd
    r : b .fst (f .fst (pt A)) ≡ g .fst (a .fst (pt A))
    r = λ i → square i .fst (pt A)
    s = cong (g .fst) (a .snd) ∙ g .snd

    based-square : p ∙ q ≡ r ∙ s
    based-square = rUnit (p ∙ q) ∙ sym (Square→compPath (λ i j → square i .snd j))

    image-square : cong inclusion p ∙ cong inclusion q
      ≡ cong inclusion r ∙ cong inclusion s
    image-square = sym (cong-∙ inclusion p q)
      ∙ cong (cong inclusion) based-square ∙ cong-∙ inclusion r s

    cone-at-source = cone (a .fst (pt A))
    cone-at-target = cone (pt A') ∙ cong inclusion (g .snd)

    cone-along-a : cone (a .fst (pt A)) ∙ cong inclusion (cong (g .fst) (a .snd))
      ≡ cone (pt A')
    cone-along-a = sym (Square→compPath (λ i j → cone (a .snd i) j))
      ∙ sym (lUnit (cone (pt A')))

    cone-triangle : cone-at-source ∙ cong inclusion s ≡ cone-at-target
    cone-triangle =
      cong (cone-at-source ∙_) (cong-∙ inclusion (cong (g .fst) (a .snd)) (g .snd))
      ∙ assoc cone-at-source (cong inclusion (cong (g .fst) (a .snd)))
          (cong inclusion (g .snd))
      ∙ cong (_∙ cong inclusion (g .snd)) cone-along-a

    left-base : (map ∘∙ Cof.PointedArrow.quotient f) .snd
      ≡ sym (cong inclusion p) ∙ cong inclusion r ∙ sym cone-at-source
    left-base = sym (rUnit (cong (map .fst) (Cof.PointedArrow.quotient f .snd)))
      ∙ cong-∙ (map .fst) (cong inr (sym (f .snd))) (sym (push (pt A)))
      ∙ cong (sym (cong inclusion p) ∙_)
          (symDistr cone-at-source (cong inclusion (sym r)))

    right-base : (Cof.PointedArrow.quotient g ∘∙ b) .snd
      ≡ cong inclusion q ∙ sym cone-at-target
    right-base = cong (cong inclusion q ∙_)
      (sym (symDistr (cone (pt A')) (cong inclusion (g .snd))))

  quotient-square : map ∘∙ Cof.PointedArrow.quotient f
    ≡ Cof.PointedArrow.quotient g ∘∙ b
  quotient-square = ΣPathP (refl ,
    left-base ∙ rectangle (cong inclusion p) (cong inclusion q)
      (cong inclusion r) (cong inclusion s) cone-at-source cone-at-target
      image-square cone-triangle ∙ sym right-base)
