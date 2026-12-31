{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module InterchangeReadout where

-- For a word of two letters, read the square of a path to the
-- transpose on the smash product. This only uses a bound on the
-- target and the vanishing of the reader on top-dimensional loops.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Wedge using (_⋁_; ⋁↪)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)

private module InterchangeAction where
  -- A homotopy to the transpose has a square on the product. Correct
  -- one edge by a loop so that this square is trivial on both axes.
  open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; lCancel; rCancel)
  open import Cubical.Foundations.Path using (compPathrEquiv; congPathEquiv; compPathl-cancel)
  open import Cubical.Foundations.Transport using (substEquiv)
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; secEq; retEq)

  Loop : {A : Type} → A → Type
  Loop x = x ≡ x

  module Translate (X : Pointed₀) where
    U = typ (Ω X)
    D = Loop (pt (Ω X))

    abstract
      shift : (a : U) → D ≃ Loop a
      shift a = compEquiv (congPathEquiv (λ _ → compPathrEquiv a)) (substEquiv Loop (sym (lUnit a)))

      zero : (a : U) → fst (shift a) refl ≡ refl
      zero a = fromPathP (λ i → refl {x = lUnit a (~ i)})

      back : (a : U) → invEq (shift a) refl ≡ refl
      back a = cong (invEq (shift a)) (sym (zero a)) ∙ retEq (shift a) refl

  module Axes (A X : Pointed₀) (c : isConnected 4 (typ (Ω X))) where
    open Translate X
    Z = typ A
    b = pt A
    W = A ⋁ A
    i : W → Z × Z
    i = ⋁↪ {A = A} {B = A}
    module At (F : Z → Z → U) where
      Turn = (x y : Z) → F y x ≡ F x y
      norm : Turn → (v : Z × Z) → Loop (F (fst v) (snd v))
      norm t (x , y) = t y x ∙ t x y
      Good : Turn → Type
      Good t = (w : W) → norm t (i w) ≡ refl

      module Correct (p : Turn) where
        private
          q : Z → D
          q x = invEq (shift (F x b)) (sym (p x b) ∙ sym (p b x))
        turn : Turn
        turn x y = p x y ∙ fst (shift (F x y)) (q x)

        private
          r : (x : Z) → turn x b ≡ sym (p b x)
          r x = cong (p x b ∙_) (secEq (shift (F x b)) _)
            ∙ compPathl-cancel (p x b) (sym (p b x))

          module Fill (j : q b ≡ refl) where
            l : (x : Z) → turn b x ≡ p b x
            l x = cong (p b x ∙_) (cong (fst (shift (F b x))) j ∙ zero _) ∙ sym (rUnit _)
            first : (x : Z) → norm turn (x , b) ≡ refl
            first x = cong₂ _∙_ (l x) (r x) ∙ rCancel (p b x)
            second : (x : Z) → norm turn (b , x) ≡ refl
            second x = cong₂ _∙_ (r x) (l x) ∙ lCancel (p b x)
            combine : first b ≡ second b → Good turn
            combine h (inl x) = first x
            combine h (inr y) = second y
            combine h (push tt k) = h k

            join : T.∥ Good turn ∥₁
            join = T.map combine (inhabited (isConnectedPath 1
              (isConnectedPath 2 (isConnectedPath 3 c _ _) _ _) _ _))

        abstract
          good : T.∥ Good turn ∥₁
          good = T.rec T.squash₁ Fill.join (inhabited (isConnectedPath 1
            (isConnectedPath 2 (isConnectedSubtr 3 1 c) _ _) _ _))

open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open InterchangeAction using (Loop; module Translate; module Axes)
open import EvenSquareNorm using (Zero)
import CancelTurns

module At (A X : Pointed₀) (c : isConnected 4 (typ (Ω X)))
  {V : Type} (v : isConnected 4 V) (n : ℕ) (level : isOfHLevel n V)
  (wide : isConnectedFun n (⋁↪ {A = A ⋀∙ A} {B = Ω X}))
  (h : typ (Ω X) → V) where
  open Translate X
  C = A ⋀∙ A
  Z = typ A
  M = Z × Z → V
  swap : M → M
  swap g (x , y) = g (y , x)

  Test = (g : typ C → D) → T.∥ ((s : typ C) → cong h (g s) ≡ refl) ∥₁

  module On (test : Test) (F : Z → Z → U) where
    private module A₀ = Axes A X c
    open A₀.At F
    module Given (p : Turn) where
      open Correct p
      word : M
      word (x , y) = h (F x y)
      module Detect (axes : Good turn) where
        private
          g : typ C → D
          g (inl tt) = refl
          g (inr (x , y)) = invEq (shift (F x y)) (norm turn (x , y))
          g (push w j) = (sym (back a) ∙ cong (invEq (shift a)) (sym (axes w))) j
            where
            a = F (fst (A₀.i w)) (snd (A₀.i w))

          P : typ C × U → Type
          P (s , a) = cong h (fst (shift a) (g s)) ≡ refl
          left : T.∥ ((s : typ C) → P (s , refl)) ∥₁
          left = test (λ s → fst (shift refl) (g s))
          right : (a : U) → P (pt C , a)
          right a = cong (cong h) (zero a)

          module With (l : (s : typ C) → P (s , refl)) where
            Cross = l (pt C) ≡ right refl
            cross : T.∥ Cross ∥₁
            cross = inhabited (isConnectedPath 1 (isConnectedPath 2 (isConnectedPath 3 v _ _) _ _) _ _)
            ends : Cross → (w : C ⋁ Ω X) → P (⋁↪ {A = C} {B = Ω X} w)
            ends e (inl s) = l s
            ends e (inr a) = right a
            ends e (push tt k) = e k
            whole : Cross → (b : typ C × U) → P b
            whole e = Iso.inv (elim.isIsoPrecompose _ n
              (λ b → P b , isOfHLevelPath n (isOfHLevelPath n level _ _) _ _) wide) (ends e)
            square : Cross → (x y : Z) → cong h (norm turn (x , y)) ≡ refl
            square e x y = cong (cong h) (sym (secEq (shift (F x y)) _))
              ∙ whole e (inr (x , y) , F x y)
            path : swap word ≡ word
            path j (x , y) = h (turn x y j)
            result : Cross → Zero swap word refl
            result e = path , CancelTurns.expose (cong swap path) path
              ∙ λ k j → λ { (x , y) → (sym (cong-∙ h (turn y x) (turn x y)) ∙ square e x y) k j }

        abstract
          zero-norm : T.∥ Zero swap word refl ∥₁
          zero-norm = T.rec T.squash₁ (λ l → T.map (With.result l) (With.cross l)) left
      abstract
        clear : T.∥ Zero swap word refl ∥₁
        clear = T.rec T.squash₁ Detect.zero-norm good
