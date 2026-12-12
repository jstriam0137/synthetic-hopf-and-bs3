{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FreeTransfer where

-- After three suspensions a degree-d test on the source reflects
-- constancy of families, at the cost of the same scalar d.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int using (abs; abs·)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Degree using (degree; degreeComp; degreeSusp)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; suspFunComp; toSusp)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import CrossPower using (power)
open import FreeDesuspension using (D; module With)
open import FreeScalar using (pinch; adjust; scalar; value)
open import LineRead using (raw)
open import StemSeven.JamesJoin using (up)

U = S₊ 8 → typ (Ω (S₊∙ 9))
V = S₊ 11 → typ (Ω (S₊∙ 12))
cone : U → S₊ 9 → S₊ 9
cone = raw (S₊∙ 9)
unit : S₊ 11 → typ (Ω (S₊∙ 12))
unit = toSusp (S₊∙ 11)
test : (S₊ 11 → S₊ 11) → U → V
test δ u = unit ∘ up 2 (cone u) ∘ δ

abstract
  pre : {A X : Type₀} (B : Pointed₀) (f : A → typ (Ω B)) (g : X → A) →
    raw B (f ∘ g) ≡ raw B f ∘ suspFun g
  pre B f g i north = pt B
  pre B f g i south = pt B
  pre B f g i (merid x j) = f (g x) j

  two : {X Y Z : Type₀} (f : Y → Z) (g : X → Y) →
    up 2 (f ∘ g) ≡ up 2 f ∘ up 2 g
  two f g = cong suspFun (suspFunComp f g) ∙ suspFunComp (suspFun f) (suspFun g)

  align : (d t : ℕ) (δ : S₊ 11 → S₊ 11) → abs (degree 11 δ) ≡ d →
    T.∥ Σ[ h ∈ (S₊ 11 → S₊ 11) ] δ ∘ pinch 10 t ∘ h ≡ up 3 (pinch 7 (d · t)) ∥₁
  align d t δ a = adjust 10 (d · t) (δ ∘ pinch 10 t) (up 3 p)
    (cong abs (degreeComp 11 δ (pinch 10 t)) ∙ abs· _ _
      ∙ cong₂ _·_ a (cong abs (value 10 t)))
    (sym (degreeSusp 8 p ∙ degreeSusp 9 (up 1 p) ∙ degreeSusp 10 (up 2 p))
      ∙ value 7 (d · t))
    where
    p : S₊ 8 → S₊ 8
    p = pinch 7 (d · t)

module Family {W : Type₀} (dim : D 7 W) (w₀ : W) where
  open With dim w₀

  abstract
    cancel : (f : W → U) → Quiet (test (idfun _) ∘ f) → Quiet f
    cancel f h = faces (sphereConnected 9) (cone ∘ f) north north
      (λ _ → refl) (λ _ → refl) f (λ w x → doubleCompPath-filler refl (f w x) refl)
      (twice (cone ∘ f) (unloop (λ w → up 2 (cone (f w))) h))

    reflect-degree : (d t : ℕ) (δ : S₊ 11 → S₊ 11) → abs (degree 11 δ) ≡ d →
      (f : W → U) → Quiet (λ w → power t ∘ test δ (f w)) →
      Quiet (λ w → power (d · t) ∘ f w)
    reflect-degree d t δ a f q = T.rec T.squash₁ (λ { (h , e) →
      T.rec T.squash₁ (λ outer → T.rec T.squash₁ (λ inner →
        push (λ w → f w ∘ p) _ (idfun _) (λ w → funExt (inner w))
        (cancel (λ w → f w ∘ p)
        (push (λ w → power t ∘ test δ (f w)) _ (_∘ h)
          (λ w → funExt (λ x → sym (outer w (h x)))
            ∙ cong (λ j → unit ∘ up 2 (cone (f w)) ∘ j) e
            ∙ cong (unit ∘_) (sym (two (cone (f w)) (suspFun p))
              ∙ cong (up 2) (sym (pre (S₊∙ 9) (f w) p)))) q)))
        (scalar dim 7 (d · t) (S₊∙ 9) (sphereConnected 9) f))
        (scalar dim 10 t (S₊∙ 12) (isConnectedSubtr 10 3 (sphereConnected 12)) (test δ ∘ f)) })
      (align d t δ a)
      where
      p : S₊ 8 → S₊ 8
      p = pinch 7 (d · t)
