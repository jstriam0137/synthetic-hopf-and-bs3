{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.FiniteDualSeparation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber; compEquiv; invEquiv; invEq; secEq)
open import Cubical.Data.Bool using (Bool; true; false; _⊕_)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Empty as Empty using (⊥)
import Cubical.Data.FinData.Base as F
open import Cubical.Data.FinSet.Base using (isFinSet; isFinOrd)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
open import Cubical.Data.FinSet.Properties using (isFinSetBool; isFinSet→Dec∥∥)
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.BooleanCharacterLiftStep as Bit

private
  module S = AbGroupStr (Scalars .snd)
  twice : (b : Bool) → b ⊕ b ≡ false
  twice false = refl
  twice true = refl
  off : (b : Bool) → (b ≡ true → ⊥) → b ≡ false
  off false _ = refl
  off true ne = Empty.rec (ne refl)
  repair : (a b c d : Bool) → a ⊕ b ≡ c ⊕ d → a ⊕ (b ⊕ d) ≡ c
  repair a b c d e = S.+Assoc a b d ∙ cong (_⊕ d) e ∙ sym (S.+Assoc c d d)
    ∙ cong (c ⊕_) (twice d) ∙ S.+IdR c

module At {A B : AbGroup ℓ-zero} (u : AbGroupHom A B) (χ : AbGroupHom A Scalars) where
  Extension = Σ[ h ∈ AbGroupHom B Scalars ] ((x : A .fst) → h .fst (u .fst x) ≡ χ .fst x)

-- A character on a finite group that kills the common kernel of the
-- observed coordinates extends to a character on their ambient group.
extend : {A B : AbGroup ℓ-zero} (n : ℕ) (u : AbGroupHom A B) (χ : AbGroupHom A Scalars)
  (finite : isFinSet (A .fst)) (read : F.Fin n → AbGroupHom B Scalars) →
  ((x : A .fst) → ((i : F.Fin n) → read i .fst (u .fst x) ≡ false) → χ .fst x ≡ false) →
  PT.∥ At.Extension {A} {B} u χ ∥₁
extend zero u χ finite read kills = PT.∣ trivGroupHom , (λ x → sym (kills x λ ())) ∣₁
extend {A} {B} (suc n) u χ finite read kills = decide (isFinSet→Dec∥∥ pivot-finite)
  where
  module G = AbGroupStr (A .snd)
  first = read F.zero
  p = compGroupHom u first
  module K = Bit.Kernel {G = A} p
  tail : F.Fin n → AbGroupHom B Scalars
  tail i = read (F.suc i)
  pivot-finite = isFinSetFiber (_ , finite) (Bool , isFinSetBool) (p .fst) true

  at-pivot : (v : A .fst) → p .fst v ≡ true → PT.∥ At.Extension {A} {B} u χ ∥₁
  at-pivot v pv = PT.map correct (extend {K.K} {B} n u' χ' finite' tail kills')
    where
    u' = compGroupHom K.inclusion u
    χ' = compGroupHom K.inclusion χ
    finite' = isFinSetFiber (_ , finite) (Bool , isFinSetBool) (p .fst) false
    kills' : (z : K.K .fst) → ((i : F.Fin n) → tail i .fst (u' .fst z) ≡ false) → χ' .fst z ≡ false
    kills' z tests = kills (z .fst) λ { F.zero → z .snd ; (F.suc i) → tests i }
    correct : At.Extension {K.K} {B} u' χ' → At.Extension {A} {B} u χ
    correct (h , agrees) = addGroupHom B Scalars h (compGroupHom first line) , go
      where
      hu = compGroupHom u h
      c = hu .fst v ⊕ χ .fst v
      line = Bit.Line.hom Scalars twice c
      value : (x : A .fst) (b : Bool) → p .fst x ≡ b → hu .fst x ⊕ line .fst b ≡ χ .fst x
      value x false eq = S.+IdR _ ∙ agrees (x , eq)
      value x true eq = repair _ _ _ _ (sym (IsGroupHom.pres· (hu .snd) x v)
        ∙ agrees (x G.+ v , IsGroupHom.pres· (p .snd) x v ∙ cong₂ _⊕_ eq pv)
        ∙ IsGroupHom.pres· (χ .snd) x v)
      go : (x : A .fst) → hu .fst x ⊕ line .fst (p .fst x) ≡ χ .fst x
      go x = value x (p .fst x) refl

  decide : Dec PT.∥ fiber (p .fst) true ∥₁ → PT.∥ At.Extension {A} {B} u χ ∥₁
  decide (yes found) = PT.rec PT.squash₁ (λ { (v , pv) → at-pivot v pv }) found
  decide (no absent) = extend {A} {B} n u χ finite tail (λ x tests → kills x
    λ { F.zero → off (p .fst x) (λ e → absent PT.∣ x , e ∣₁) ; (F.suc i) → tests i })

module Separate {A B : AbGroup ℓ-zero} (d : AbGroupHom A B) (χ : AbGroupHom A Scalars)
  (finiteA : isFinSet (A .fst)) (finiteB : isFinSet (B .fst)) where
  private module G = AbGroupStr (B .snd)
  Witness = Σ[ z ∈ fiber (d .fst) G.0g ] χ .fst (z .fst) ≡ true
  detect : (n : ℕ) (read : F.Fin n → AbGroupHom B Scalars)
    (separates : (x y : B .fst) → ((i : F.Fin n) → read i .fst x ≡ read i .fst y) → x ≡ y) →
    (At.Extension {A} {B} d χ → ⊥) → PT.∥ Witness ∥₁
  detect n read separates nonboundary = decide (isFinSet→Dec∥∥ finiteWitness)
    where
    finiteKer = isFinSetFiber (_ , finiteA) (_ , finiteB) (d .fst) G.0g
    finiteWitness = isFinSetFiber (_ , finiteKer) (Bool , isFinSetBool) (λ z → χ .fst (z .fst)) true
    decide : Dec PT.∥ Witness ∥₁ → PT.∥ Witness ∥₁
    decide (yes found) = found
    decide (no absent) = Empty.rec (PT.rec Empty.isProp⊥ nonboundary
      (extend {A} {B} n d χ finiteA read λ x all-zero → off (χ .fst x) λ hit →
        absent PT.∣ (x , separates (d .fst x) G.0g
          (λ i → all-zero i ∙ sym (IsGroupHom.pres1 (read i .snd)))) , hit ∣₁))

  finite-coordinates : (I : Type₀) (finite : isFinSet I) (read : I → AbGroupHom B Scalars)
    (separates : (x y : B .fst) → ((i : I) → read i .fst x ≡ read i .fst y) → x ≡ y) →
    (At.Extension {A} {B} d χ → ⊥) → PT.∥ Witness ∥₁
  finite-coordinates I finite read separates nonboundary =
    PT.rec PT.squash₁ (λ e → indexed (finite .fst , e)) (finite .snd)
    where
    indexed : isFinOrd I → PT.∥ Witness ∥₁
    indexed (n , order) = detect n (λ j → read (axis .fst j)) sep nonboundary
      where
      axis = compEquiv FinData≃SumFin (invEquiv order)
      sep : (x y : B .fst) → ((j : F.Fin n) → read (axis .fst j) .fst x ≡ read (axis .fst j) .fst y) → x ≡ y
      sep x y tests = separates x y λ i →
        cong (λ j → read j .fst x) (sym (secEq axis i)) ∙ tests (invEq axis i)
        ∙ cong (λ j → read j .fst y) (secEq axis i)
