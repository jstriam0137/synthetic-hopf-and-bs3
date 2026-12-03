{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteBooleanCharacterLifting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSetBool; isFinSet→Dec∥∥)
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Data.Sigma using (Σ-syntax)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.BooleanCharacterLiftStep as Step

module At {A B : AbGroup ℓ-zero} (u : AbGroupHom A B) (two : Step.Line.Two A) where
  LinearPreimage : (G : AbGroup ℓ-zero) → AbGroupHom G B → Type₀
  LinearPreimage G f = Σ[ h ∈ AbGroupHom G A ] ((x : G .fst) → u .fst (h .fst x) ≡ f .fst x)
  private
    bit-zero : (b : Bool) → ¬ (b ≡ true) → b ≡ false
    bit-zero false _ = refl
    bit-zero true ne = Empty.rec (ne refl)
  choose : (n : ℕ) (G : AbGroup ℓ-zero) (finite : isFinSet (G .fst)) (exp : Step.Line.Two G)
    (read : F.Fin n → AbGroupHom G Scalars)
    (separates : (x y : G .fst) → ((i : F.Fin n) → read i .fst x ≡ read i .fst y) → x ≡ y)
    (f : AbGroupHom G B) (lifts : (x : G .fst) → isInIm u (f .fst x)) → PT.∥ LinearPreimage G f ∥₁
  choose zero G finite exp read separates f lifts = PT.∣ trivGroupHom ,
    (λ x → IsGroupHom.pres1 (u .snd) ∙ sym (IsGroupHom.pres1 (f .snd))
      ∙ cong (f .fst) (separates (AbGroupStr.0g (G .snd)) x λ ())) ∣₁
  choose (suc n) G finite exp read separates f lifts = decide (isFinSet→Dec∥∥ fiber-finite)
    where
    pr = read F.zero
    module K = Step.Kernel pr
    fiber-finite = isFinSetFiber (_ , finite) (Bool , isFinSetBool) (pr .fst) true
    tail : F.Fin n → AbGroupHom G Scalars
    tail i = read (F.suc i)
    at-pivot : (v : G .fst) (e : pr .fst v ≡ true) (a : A .fst) (h : u .fst a ≡ f .fst v) → PT.∥ LinearPreimage G f ∥₁
    at-pivot v e a h = PT.map (λ { (s , r) → E.extend s , E.extends s r }) recursive
      where
      module E = Step.At u f two exp pr v e a h
      sep : (x y : K.K .fst) → ((i : F.Fin n) → tail i .fst (x .fst) ≡ tail i .fst (y .fst)) → x ≡ y
      sep x y same = kerGroup≡ pr (separates (x .fst) (y .fst) λ { F.zero → x .snd ∙ sym (y .snd) ; (F.suc i) → same i })
      recursive = choose n K.K (isFinSetFiber (_ , finite) (Bool , isFinSetBool) (pr .fst) false)
        (K.two exp) (λ i → compGroupHom K.inclusion (tail i)) sep (compGroupHom K.inclusion f) (λ z → lifts (z .fst))
    decide : Dec PT.∥ fiber (pr .fst) true ∥₁ → PT.∥ LinearPreimage G f ∥₁
    decide (yes has) = PT.rec PT.squash₁ (λ { (v , e) → PT.rec PT.squash₁ (λ { (a , h) → at-pivot v e a h }) (lifts v) }) has
    decide (no missing) = choose n G finite exp tail sep f lifts
      where
      gone : (g : G .fst) → pr .fst g ≡ false
      gone g = bit-zero (pr .fst g) λ e → missing PT.∣ g , e ∣₁
      sep : (x y : G .fst) → ((i : F.Fin n) → tail i .fst x ≡ tail i .fst y) → x ≡ y
      sep x y same = separates x y λ { F.zero → gone x ∙ sym (gone y) ; (F.suc i) → same i }
