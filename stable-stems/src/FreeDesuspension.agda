{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FreeDesuspension where

-- Families of free maps parametrized in dimension at most seven.
-- Record explicitly how to forget a suspension, including the two
-- moving endpoints of the meridians.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; toSusp)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedMerid; isConnectedσ)
open import Cubical.Homotopy.Loopspace using (Ω)
open import TensorLift using (sections)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

D : ℕ → Type₀ → Type₁
D = Dim.Dimension ℓ-zero

module With {W : Type₀} (dim : D 7 W) (w₀ : W) where
  Quiet : {X : Type₀} → (W → X) → Type₀
  Quiet f = T.∥ ((w : W) → f w ≡ f w₀) ∥₁

  push : {X Y : Type₀} (f : W → X) (g : W → Y) (k : X → Y) →
    ((w : W) → k (f w) ≡ g w) → Quiet f → Quiet g
  push f g k h = T.map (λ e w → sym (h w) ∙ cong k (e w) ∙ h w₀)

  abstract
    reflect : {X Y : Type₀} (n : ℕ) (u : X → Y) → isConnectedFun (9 + n) u →
      (f : W → S₊ n → X) → Quiet (λ w (a : S₊ n) → u (f w a)) → Quiet f
    reflect {X} {Y} n u c f = T.rec T.squash₁ step
      where
      step : ((w : W) → (λ (a : S₊ n) → u (f w a)) ≡ (λ (a : S₊ n) → u (f w₀ a))) → Quiet f
      step h = T.map (λ g w → funExt (λ a → fst (g w a)))
        (dim (λ w → (a : S₊ n) → L w a)
          (λ w → sections n (Dim.sphere n) 8 (L w) (λ a →
            isConnectedCong (8 + n) u c (funExt⁻ (h w) a))))
        where
        L : W → S₊ n → Type₀
        L w a = fiber (λ (p : f w a ≡ f w₀ a) → cong u p) (funExt⁻ (h w) a)

    faces : {A X : Type₀} (c : isConnected 10 X) (f : W → Susp A → X)
      (n s : X) (hn : (w : W) → f w north ≡ n) (hs : (w : W) → f w south ≡ s)
      (r : W → A → n ≡ s)
      (eq : (w : W) (a : A) → r w a ≡ sym (hn w) ∙∙ cong (f w) (merid a) ∙∙ hs w)
      → Quiet f → Quiet r
    faces {A} {X} c f n s hn hs r eq = T.rec T.squash₁ step
      where
      step : ((w : W) → f w ≡ f w₀) → Quiet r
      step e = T.map2 (λ p q w → funExt λ a → eq w a
        ∙ cong₂ (λ b d → sym b ∙∙ cong (f w) (merid a) ∙∙ d) (p w) (q w)
        ∙ (λ i → sym (p' w i) ∙∙ cong (e w i) (merid a) ∙∙ q' w i) ∙ sym (eq w₀ a))
        (dim (λ w → hn w ≡ p' w i0) λ w → isConnectedPath 8 (isConnectedPath 9 c _ _) _ _)
        (dim (λ w → hs w ≡ q' w i0) λ w → isConnectedPath 8 (isConnectedPath 9 c _ _) _ _)
        where
        p' : (w : W) (i : I) → e w i north ≡ n
        p' w i = compPath-filler' (λ j → e w j north) (hn w₀) (~ i)
        q' : (w : W) (i : I) → e w i south ≡ s
        q' w i = compPath-filler' (λ j → e w j south) (hs w₀) (~ i)

    desuspend : (n : ℕ) (c : isConnected 10 (Susp (S₊ n))) →
      isConnectedFun (9 + n) (merid {A = S₊ n}) →
      (f : W → S₊ n → S₊ n) → Quiet (λ w → suspFun (f w)) → Quiet f
    desuspend n c h f e = reflect n merid h f (faces c (λ w → suspFun (f w))
      north south (λ w → refl) (λ w → refl) (λ w x → merid (f w x))
        (λ w x → doubleCompPath-filler refl (merid (f w x)) refl) e)

    twice : (f : W → S₊ 9 → S₊ 9) → Quiet (λ w → suspFun (suspFun (f w))) → Quiet f
    twice f e = desuspend 9 (isConnectedSubtr 10 1 (sphereConnected 10))
      (isConnectedMerid 8 {A = S₊∙ 9} (sphereConnected 9)) f
      (desuspend 10 (isConnectedSubtr 10 2 (sphereConnected 11))
        (isConnectedFunSubtr 19 1 _ (isConnectedMerid 9 {A = S₊∙ 10} (sphereConnected 10)))
        (λ w → suspFun (f w)) e)

    unloop : (f : W → S₊ 11 → S₊ 11) →
      Quiet (λ w (x : S₊ 11) → toSusp (S₊∙ 11) (f w x)) → Quiet f
    unloop = reflect 11 (toSusp (S₊∙ 11))
      (isConnectedFunSubtr 20 2 _ (isConnectedσ 10 {A = S₊∙ 11} (sphereConnected 11)))
