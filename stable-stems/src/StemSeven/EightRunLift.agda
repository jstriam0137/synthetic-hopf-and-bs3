{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EightRunLift where

-- The top projection X₆→S⁶ factors through the degree-three Moore
-- quotient X₆/X₄, whose π₇ vanishes. Excision takes us back to X₅.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import JamesRimPrimaryLift as J
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.PairCollapse using (inc; collapse; module Under)
open import StemSeven.NineRunExcision using (Through; contract; module BM)
open import StemSeven.ProjectiveExtension using (L)
import StemSeven.NineRunMoore as Moore
import StemSeven.NineRunLift as High
import StemSeven.MiddleDegree as Degree

private
  module Read = J.J₂.LoopComparison 2 (sphereConnected 2) (isConnectedSubtr 2 1 (sphereConnected 2))
  point : (n : ℕ) → Dim.Dimension ℓ-zero n Unit
  point 0 = Dim.unit
  point (suc n) = Dim.weaken (point n)
  attach : (n : ℕ) {X : Type₀} (a : S₊ n → X) →
    Dim.Dimension ℓ-zero n X → Dim.Dimension ℓ-zero (suc n) (P.cofib a)
  attach n a d = Dim.pushout n (λ _ → tt) a (Dim.sphere n) (point (suc n)) (Dim.weaken d)

module On (e : Enhanced) where
  open Enhanced e
  module D = Degree.On t r₆ e₆ r₈ e₈
  X₅ = P.cofib a₄
  X₆ = P.cofib a₅
  i = inc a₅
  private
    u = D.u
    M = P.cofib u
    quotient : X₆ → M
    quotient (P.inl _) = P.inl tt
    quotient (P.inr z) = P.inr (collapse z)
    quotient (P.push x j) = P.push x j
    top : (x : X₆) → collapse (quotient x) ≡ collapse x
    top (P.inl _) = refl
    top (P.inr z) = refl
    top (P.push x j) = refl
    abstract
      cm : isConnected 6 M
      cm = isConnectedCofib 4 (isConnectedFunCancel' u (λ _ → tt) 5
        (isConnected→isConnectedFun 6 (sphereConnected 5))
        (isConnected→isConnectedFun 5 (isConnectedSubtr 5 1 (sphereConnected 5))))
      c₅ : isConnected 4 X₅
      c₅ = isConnectedCofib 2 (isConnectedFunCancel' a₄ (λ _ → tt) 3
        (isConnected→isConnectedFun 4 (High.On.c₄ e))
        (isConnected→isConnectedFun 3 (isConnectedSubtr 3 2 (sphereConnected 4))))
      dim : Dim.Dimension ℓ-zero 5 X₅
      dim = attach 4 a₄ (attach 3 a₃ (Dim.sphere 3))
      kill : (y : S₊ 7 → X₆) → T.∥ quotient ∘ y ≡ (λ _ → P.inl tt) ∥₁
      kill y = T.rec T.squash₁ (λ { (p , d) → contract 6 {A = P.cofib∙ u}
        (isConnectedSubtr 2 4 cm) (Moore.On.seven (u , p) d) (quotient ∘ y) (P.inl tt) }) D.degree₃

    module K = BM 3 5 7 i c₅ (inrConnected 6 (λ _ → tt) a₅
      (isConnected→isConnectedFun 6 (sphereConnected 5))) (0 , refl)
  abstract
    five : (y : S₊ 7 → X₆) → Through 7 i y
    five y = K.factor (Under.sphere a₅) y (T.map (λ p → funExt λ x →
      Under.law a₅ (y x) ∙ sym (top (y x)) ∙ cong (collapse {u = u}) (funExt⁻ p x)
        ∙ merid (ptSn 5)) (kill y))

    two : (f : X₆ → L) (y : S₊ 7 → X₆) → Through 7 (fst J.read-word) (f ∘ y)
    two f y = T.map2 (λ { (z , p) g → (λ x → fst (g (z x))) ,
      funExt (λ x → snd (g (z x))) ∙ cong (f ∘_) p })
      (five y) (dim (λ x → fiber (fst J.read-word) (f (i x)))
        (λ x → Read.cell→Ω-connected (f (i x))))
