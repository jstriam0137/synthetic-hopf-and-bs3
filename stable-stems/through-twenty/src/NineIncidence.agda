{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineIncidence where

-- Extend the model of EightIncidence by two cells. Keep the comparison
-- to the James stage so that later stages can start here.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelΠ)
open import Cubical.Foundations.Pointed using (pt)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
import SyntheticGeometry.Cellular.HomotopyDimension as D
open import TorusSmallRestriction using (BT)
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.CellChain using (chain; module On)
open import StemSeven.EnhancedChain using (Enhanced; enhanced)
open import StemSeven.TwoCells using (Two)
open import StemSeven.WordBundle using (Rstage; bundle; bottom)
import StemSeven.WordBundle as Old
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.MooreJamesCell using (R; b; module Read; module J₂)
open import StemSeven.BundleStep using (total-map)
open import StemSeven.MiddleOrder using (Degree)
import StemSeven.MiddleOrder as Order
open import CircleWordOrder using (module Fourteen)
open import CircleSixteen using (module Sixteen)
open import SevenIncidence using (long)

import EightIncidence as Eight
open import CircleEighteen using (module Eighteen)

record Data (Y : Type₀) : Type₀ where
  constructor model
  field
    previous : Eight.Model
    a₁₇ : S₊ 17 → P.cofib (Eight.Model.a₁₆ previous)
    a₁₈ : S₊ 18 → P.cofib a₁₇
    compare : P.cofib a₁₈ ≃ Y
    pointed : T.∥ Σ[ p ∈ collapse (a₁₇ (ptSn 17)) ≡ ptSn 17 ]
      Degree 16 (collapse ∘ a₁₇ , p) 9 ∥₁

Model = Data (Rstage 9)
module Model = Data

module Stages where
  module Stage = J₂.Stage
  base : (n : ℕ) → Stage.𝕁 n → L
  base n = fst Read.∞≃Ω ∘ Stage.inl∞ 2 (sphereConnected 2) n
  F : L → Type₀
  F x = pt BT ≡ b x
  read : (n : ℕ) {X : Type₀} → X ≃ Rstage n → X → R
  read n e = total-map (base n) F ∘ fst e

  -- A family over the total space can be viewed fibrewise over the
  -- base. Precomposition on that dependent product is an equivalence.
  abstract
    total-connected : {X Y : Type₀} (i : X → Y) (F : Y → Type₀) (n : ℕ) →
      isConnectedFun n i → isConnectedFun n (total-map i F)
    total-connected i F n h = elim.isConnectedPrecompose (total-map i F) n λ P →
      let Q = λ y → ((v : F y) → fst (P (y , v))) , isOfHLevelΠ n (λ v → snd (P (y , v)))
          e = elim.isIsoPrecompose i n Q h
      in (λ f y → Iso.inv e (λ x v → f (x , v)) (fst y) (snd y))
         , (λ f → funExt λ { (x , v) j → Iso.sec e (λ t u → f (t , u)) j x v })

    connected : (n : ℕ) {X : Type₀} (e : X ≃ Rstage n) → isConnectedFun (suc n · 2) (read n e)
    connected n e = isConnectedComp (total-map (base n) F) (fst e) (suc n · 2) (total-connected (base n) F (suc n · 2)
      (isConnectedComp (fst Read.∞≃Ω) (Stage.inl∞ 2 (sphereConnected 2) n) (suc n · 2)
        (isEquiv→isConnected _ (snd Read.∞≃Ω) (suc n · 2))
        (Stage.isConnectedInl 2 (sphereConnected 2) n))) (isEquiv→isConnected _ (snd e) (suc n · 2))

  point : (n : ℕ) → D.Dimension ℓ-zero n Unit
  point 0 = D.unit
  point (suc n) = D.weaken (point n)

  attach : (n : ℕ) {X : Type₀} (a : S₊ n → X) →
    D.Dimension ℓ-zero n X → D.Dimension ℓ-zero (suc n) (P.cofib a)
  attach n a d = D.pushout n (λ _ → tt) a (D.sphere n) (point (suc n)) (D.weaken d)

  step : (n : ℕ) {X : Type₀} → X ≃ Rstage n →
    T.∥ Two (n + n) X (Rstage (suc n)) ∥₁
  step n e = subst (λ Y → T.∥ Two (n + n) Y (Rstage (suc n)) ∥₁)
    (sym (ua e)) (bundle n)

private
  open Stages
  module Final (e : Enhanced)
      (a₁₁ : S₊ 11 → P.cofib (Enhanced.a₁₀ e))
      (a₁₂ : S₊ 12 → P.cofib a₁₁)
      (a₁₃ : S₊ 13 → P.cofib a₁₂)
      (a₁₄ : S₊ 14 → P.cofib a₁₃)
      (c : P.cofib a₁₄ ≃ Rstage 7)
      (r₁₄ : P.cofib a₁₄ → S₊ 14)
      (e₁₄ : (x : P.cofib a₁₃) → r₁₄ (P.inr x) ≡ collapse x) where
    open Enhanced e using (t; a₈; a₉; a₁₀)

    abstract
      d₁₂ : D.Dimension ℓ-zero 12 (P.cofib a₁₁)
      d₁₂ = attach 11 a₁₁ (attach 10 a₁₀ (attach 9 a₉ (attach 8 a₈ (On.dim t))))

      d₁₃ : D.Dimension ℓ-zero 13 (P.cofib a₁₂)
      d₁₃ = attach 12 a₁₂ d₁₂

      conn : isConnectedFun 16 (read 7 c)
      conn = connected 7 c

    module Top = Order.On 11 a₁₂ d₁₂ a₁₃ d₁₃ a₁₄ r₁₄ e₁₄ (read 7 c) conn
      5 Fourteen.equivalence Fourteen.annihilate

    module Last (a₁₅ : S₊ 15 → P.cofib a₁₄)
      (a₁₆ : S₊ 16 → P.cofib a₁₅)
      (h : P.cofib a₁₆ ≃ Rstage 8)
      (r₁₆ : P.cofib a₁₆ → S₊ 16)
      (e₁₆ : (x : P.cofib a₁₅) → r₁₆ (P.inr x) ≡ collapse x) where
      abstract
        d₁₄ : D.Dimension ℓ-zero 14 (P.cofib a₁₃)
        d₁₄ = attach 13 a₁₃ d₁₃

        d₁₅ : D.Dimension ℓ-zero 15 (P.cofib a₁₄)
        d₁₅ = attach 14 a₁₄ d₁₄

        full : isConnectedFun 18 (read 8 h)
        full = connected 8 h

      module End = Order.On 13 a₁₄ d₁₄ a₁₅ d₁₅ a₁₆ r₁₆ e₁₆ (read 8 h) full
        6 Sixteen.equivalence Sixteen.annihilate

      previous : (r₁₂ : P.cofib a₁₂ → S₊ 12) →
        ((x : P.cofib a₁₁) → r₁₂ (P.inr x) ≡ collapse x) → Eight.Model
      previous r₁₂ e₁₂ = Eight.model (long e a₁₁ a₁₂ a₁₃ a₁₄ (read 7 c) conn
        r₁₂ e₁₂ r₁₄ e₁₄ Top.degree Top.pointed) a₁₅ a₁₆ (read 8 h) full End.pointed

      finish : (r₁₂ : P.cofib a₁₂ → S₊ 12) →
        ((x : P.cofib a₁₁) → r₁₂ (P.inr x) ≡ collapse x) → Two 16 (P.cofib a₁₆) (Rstage 9) → Model
      finish r₁₂ e₁₂ (a₁₇ , a₁₈ , k , r₁₈ , e₁₈) =
        model (previous r₁₂ e₁₂) a₁₇ a₁₈ k Nine.pointed
        where
        d₁₆ = attach 15 a₁₅ d₁₅
        d₁₇ = attach 16 a₁₆ d₁₆
        module Nine = Order.On 15 a₁₆ d₁₆ a₁₇ d₁₇ a₁₈ r₁₈ e₁₈ (read 9 k) (connected 9 k)
          7 Eighteen.equivalence Eighteen.annihilate

  extend : (e : Enhanced) → P.cofib (Enhanced.a₁₀ e) ≃ Rstage 5 → T.∥ Model ∥₁
  extend e c = T.rec T.squash₁ (λ { (a11 , a12 , c6 , r12 , p12) →
    T.rec T.squash₁ (λ { (a13 , a14 , c7 , r14 , p14) →
      T.rec T.squash₁ (λ { (a15 , a16 , c8 , r16 , p16) →
        T.map (Final.Last.finish e a11 a12 a13 a14 c7 r14 p14 a15 a16 c8 r16 p16 r12 p12) (step 8 c8) })
        (step 7 c7) }) (step 6 c6) }) (step 5 c)

abstract
  stages : T.∥ Model ∥₁
  stages =
    T.rec T.squash₁ (λ { (a3 , a4 , e2 , r4 , p4) →
    T.rec T.squash₁ (λ { (a5 , a6 , e3 , r6 , p6) →
    T.rec T.squash₁ (λ { (a7 , a8 , e4 , r8 , p8) →
    T.rec T.squash₁ (λ { (a9 , a10 , e5 , r , p) →
      extend (enhanced (chain a3 a4 a5 a6 a7 a8 a9 a10 r p (Old.read ∘ fst e5)
        (isConnectedComp Old.read (fst e5) 12 Old.connected (isEquiv→isConnected _ (snd e5) 12)))
          r4 p4 r6 p6 r8 p8) e5
      }) (step 4 e4) }) (step 3 e3) }) (step 2 e2) }) (step 1 bottom)
