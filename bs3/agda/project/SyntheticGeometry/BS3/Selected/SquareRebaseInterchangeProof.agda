{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeProof where

-- Ordinary frame-path induction and based path fibers reduce the exact
-- literal interchange equation to its checked all-reflexive calculation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Path
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as I
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeBase as Base

private
  variable ℓ ℓP ℓX ℓY ℓZ : Level
  flat : {A : Type ℓ} {x : A}
    (P : (p : x ≡ x) → refl ∙ p ≡ refl ∙ refl → Type ℓP)
    → P refl refl → (p : x ≡ x) (h : refl ∙ p ≡ refl ∙ refl) → P p h
  flat {x = x} P initial p h = subst (λ q → P (q .fst) (q .snd))
    (isContr→isProp ((compPathl-isEquiv (refl {x = x})) .equiv-proof (refl ∙ refl))
      (refl , refl) (p , h)) initial

module Proof {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X} (x : I.Frame n s) (cell : I.Fill x) where
  SX = I.Frame n s
  SY = I.Frame (f n) (f s)
  SZ = I.Frame (g (f n)) (g (f s))
  fx : SY
  fx = I.map f x
  gx : SZ
  gx = I.map g fx

  Goal : {x′ : SX} {y y′ : SY} {z z′ : SZ}
    (u : x ≡ x′) (v : y ≡ y′) (w : z ≡ z′)
    (i : fx ≡ y) (i′ : I.map f x′ ≡ y′)
    (j : I.map g y ≡ z) (j′ : I.map g y′ ≡ z′)
    (h : cong (I.map f) u ∙ i′ ≡ i ∙ v)
    (k : cong (I.map g) v ∙ j′ ≡ j ∙ w) → Type ℓZ
  Goal u v w i i′ j j′ h k = I.TwoMaps.Interchange f g u v w i i′ j j′ h k cell

  private
    after-w : {z′ : SZ} (w : gx ≡ z′) (j′ : gx ≡ z′)
      (k : refl ∙ j′ ≡ refl ∙ w)
      → Goal refl refl w refl refl refl j′ refl k
    after-w w = J
      (λ z′ w → (j′ : gx ≡ z′) (k : refl ∙ j′ ≡ refl ∙ w)
        → Goal refl refl w refl refl refl j′ refl k)
      (flat (λ j′ k → Goal refl refl refl refl refl refl j′ refl k)
        (Base.Reflexive.proof f g x cell)) w

    after-j : {z z′ : SZ} (j : gx ≡ z) (w : z ≡ z′) (j′ : gx ≡ z′)
      (k : refl ∙ j′ ≡ j ∙ w)
      → Goal refl refl w refl refl j j′ refl k
    after-j j = J
      (λ z j → {z′ : SZ} (w : z ≡ z′) (j′ : gx ≡ z′)
        (k : refl ∙ j′ ≡ j ∙ w) → Goal refl refl w refl refl j j′ refl k)
      after-w j

    after-i′ : (i′ : fx ≡ fx) (h : refl ∙ i′ ≡ refl ∙ refl)
      {z z′ : SZ} (j : gx ≡ z) (w : z ≡ z′) (j′ : gx ≡ z′)
      (k : refl ∙ j′ ≡ j ∙ w)
      → Goal refl refl w refl i′ j j′ h k
    after-i′ = flat
      (λ i′ h → {z z′ : SZ} (j : gx ≡ z) (w : z ≡ z′) (j′ : gx ≡ z′)
        (k : refl ∙ j′ ≡ j ∙ w) → Goal refl refl w refl i′ j j′ h k)
      after-j

    after-v : {y′ : SY} (v : fx ≡ y′) (i′ : fx ≡ y′)
      (h : refl ∙ i′ ≡ refl ∙ v)
      {z z′ : SZ} (j : gx ≡ z) (w : z ≡ z′) (j′ : I.map g y′ ≡ z′)
      (k : cong (I.map g) v ∙ j′ ≡ j ∙ w)
      → Goal refl v w refl i′ j j′ h k
    after-v v = J
      (λ y′ v → (i′ : fx ≡ y′) (h : refl ∙ i′ ≡ refl ∙ v)
        {z z′ : SZ} (j : gx ≡ z) (w : z ≡ z′) (j′ : I.map g y′ ≡ z′)
        (k : cong (I.map g) v ∙ j′ ≡ j ∙ w)
        → Goal refl v w refl i′ j j′ h k)
      after-i′ v

    after-i : {y y′ : SY} (i : fx ≡ y) (v : y ≡ y′) (i′ : fx ≡ y′)
      (h : refl ∙ i′ ≡ i ∙ v)
      {z z′ : SZ} (j : I.map g y ≡ z) (w : z ≡ z′) (j′ : I.map g y′ ≡ z′)
      (k : cong (I.map g) v ∙ j′ ≡ j ∙ w)
      → Goal refl v w i i′ j j′ h k
    after-i i = J
      (λ y i → {y′ : SY} (v : y ≡ y′) (i′ : fx ≡ y′)
        (h : refl ∙ i′ ≡ i ∙ v)
        {z z′ : SZ} (j : I.map g y ≡ z) (w : z ≡ z′) (j′ : I.map g y′ ≡ z′)
        (k : cong (I.map g) v ∙ j′ ≡ j ∙ w)
        → Goal refl v w i i′ j j′ h k)
      after-v i

  run : {x′ : SX} (u : x ≡ x′)
    {y y′ : SY} (i : fx ≡ y) (v : y ≡ y′) (i′ : I.map f x′ ≡ y′)
    (h : cong (I.map f) u ∙ i′ ≡ i ∙ v)
    {z z′ : SZ} (j : I.map g y ≡ z) (w : z ≡ z′) (j′ : I.map g y′ ≡ z′)
    (k : cong (I.map g) v ∙ j′ ≡ j ∙ w)
    → Goal u v w i i′ j j′ h k
  run u = J
    (λ x′ u → {y y′ : SY} (i : fx ≡ y) (v : y ≡ y′) (i′ : I.map f x′ ≡ y′)
      (h : cong (I.map f) u ∙ i′ ≡ i ∙ v)
      {z z′ : SZ} (j : I.map g y ≡ z) (w : z ≡ z′) (j′ : I.map g y′ ≡ z′)
      (k : cong (I.map g) v ∙ j′ ≡ j ∙ w)
      → Goal u v w i i′ j j′ h k)
    after-i u

interchange : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X}
  {x x′ : I.Frame n s} {y y′ : I.Frame (f n) (f s)}
  {z z′ : I.Frame (g (f n)) (g (f s))}
  (u : x ≡ x′) (v : y ≡ y′) (w : z ≡ z′)
  (i : I.map f x ≡ y) (i′ : I.map f x′ ≡ y′)
  (j : I.map g y ≡ z) (j′ : I.map g y′ ≡ z′)
  (h : cong (I.map f) u ∙ i′ ≡ i ∙ v)
  (k : cong (I.map g) v ∙ j′ ≡ j ∙ w)
  (cell : I.Fill x) → I.TwoMaps.Interchange f g u v w i i′ j j′ h k cell
interchange f g {x = x} u v w i i′ j j′ h k cell =
  Proof.run f g x cell u i v i′ h j w j′ k
