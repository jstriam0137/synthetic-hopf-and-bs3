{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.CirclePairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.S1 as C
import Cubical.HITs.Pushout.Base as P
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.BoundaryCochains as BC

private
  variable
    ℓ ℓE ℓV ℓD : Level

wave : {Z : Pointed ℓ} → typ (Ω (Ω Z)) → C.S¹ → typ (Ω Z)
wave u C.base = refl
wave u (C.loop i) = u i

value : {Z : Pointed ℓ} → (C.S¹ → typ (Ω (Ω Z))) → C.S¹ × C.S¹ → typ (Ω Z)
value u (x , y) = wave (u y) x

-- Interchange square with its complete unit boundary. In Cubical Agda
-- the path refl∙refl is retained, including its chosen unit filler.
sum-square : {Z : Pointed ℓ} (u v : typ (Ω (Ω Z)))
  → Square (rUnit refl) (rUnit refl) (u ∙ v) (cong₂ _∙_ u v)
sum-square u v i j = hcomp
  (λ k → λ { (j = i0) → (u ∙ v) i
            ; (j = i1) → cong₂Funct _∙_ u v (~ k) i
            ; (i = i0) → rUnit refl j
            ; (i = i1) → rUnit refl j })
  ((cong (λ x → rUnit x j) u ∙ cong (λ x → lUnit x j) v) i)

wave-sum : {Z : Pointed ℓ} (u v : typ (Ω (Ω Z))) (x : C.S¹)
  → wave (u ∙ v) x ≡ wave u x ∙ wave v x
wave-sum u v C.base = rUnit refl
wave-sum u v (C.loop i) = sum-square u v i

wave-from-generator : {Z : Pointed ℓ} (f : C.S¹ → typ (Ω Z))
  (k : typ (Ω (Ω Z))) (p : f C.base ≡ refl)
  → cong f C.loop ∙ p ≡ p ∙ k → (x : C.S¹) → f x ≡ wave k x
wave-from-generator f k p relation C.base = p
wave-from-generator f k p relation (C.loop i) = compPath→Square relation i

module Representatives (Z : Pointed ℓ) (connected : isConnected 3 (typ (Ω Z))) where
  all : (f : C.S¹ × C.S¹ → typ (Ω Z))
    → PT.∥ (Σ[ u ∈ (C.S¹ → typ (Ω (Ω Z))) ] value u ≡ f) ∥₁
  all f = PT.map build
    (BC.dimension-null 1 D.circle (Ω Z) connected (λ q → f (C.base , q)))
    where
    build : ((λ _ → refl) ≡ (λ q → f (C.base , q)))
      → Σ[ u ∈ (C.S¹ → typ (Ω (Ω Z))) ] value u ≡ f
    build p = m , funExt λ { (x , q) → homotopy q x }
      where
      anchor : (q : C.S¹) → refl ≡ f (C.base , q)
      anchor q i = p i q
      orbit : (q : C.S¹) → f (C.base , q) ≡ f (C.base , q)
      orbit q = cong (λ x → f (x , q)) C.loop
      m : C.S¹ → typ (Ω (Ω Z))
      m q = (anchor q ∙ orbit q) ∙ sym (anchor q)
      face : (q : C.S¹) → m q ∙ anchor q ≡ anchor q ∙ orbit q
      face q = sym (assoc (anchor q ∙ orbit q) (sym (anchor q)) (anchor q))
        ∙ cong ((anchor q ∙ orbit q) ∙_) (lCancel (anchor q)) ∙ sym (rUnit _)
      homotopy : (q x : C.S¹) → wave (m q) x ≡ f (x , q)
      homotopy q C.base = anchor q
      homotopy q (C.loop i) = compPath→Square (face q) i

module CocycleAddition {E : Type ℓE} {V : Type ℓV} {D : Type ℓD}
  (f : E → V) (g : E → D) (Y : Pointed ℓ) where
  module N = BC.Normal f g (Ω Y)
  cocycle-sum : (a b : E → typ (Ω (Ω Y))) (x : P.Pushout f g)
    → N.cocycle (λ e → a e ∙ b e) x ≡ N.cocycle a x ∙ N.cocycle b x
  cocycle-sum a b (P.inl _) = rUnit refl
  cocycle-sum a b (P.inr _) = rUnit refl
  cocycle-sum a b (P.push e i) = sum-square (a e) (b e) i
