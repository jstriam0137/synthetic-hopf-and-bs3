{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthConverses where

-- An enumeration of any one of these low groups orders the two
-- complements of b. For S⁵ and S⁶ a full chart additionally selects
-- an order-nine class. The reverse constructions are collected below.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; compIso; idIso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (prodIso; _×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import UnstableClient using (hopf)
open import SeventhDetection using (B; mono; lifted)
open import ThreeImage using (bottom; η₂; E₂)
open import TenthSuspensions using (A)
open import TenthDescent using (to-seven)
open import TenthRestrictions using (C)
open import TenthChoices using (Full; Live)
open import TenthComplete using (module Lower)
open import TenthCharts using (five-six)
open import NineDetector using (Choice)
open import NinthSelector using (choose)
open Lower using (P; Q; R)
import ThirdDoubleSuspension as Suspension
import TenthLow
import NextTargets

WithOdd = Choice × (Σ[ t ∈ fst (A 5) ] Live t)

private
  chart : {X Y : Type₀} {m n : ℕ} → Iso X (Fin m) → Iso Y (Fin n) → Iso (X × Y) (Fin (m · n))
  chart i j = compIso (prodIso i j) Iso-Fin×Fin-Fin·

  recover : {X : Type₀} {n : ℕ} (e : X ≃ Fin n) (f : fst B → X) →
    ((x y : fst B) → f x ≡ f y → fst lifted x ≡ fst lifted y) → Choice
  recover {n = n} e f cancel = choose (λ x → fst (fst e (f x)))
    (λ x y p → mono {fst x} {fst y} (cancel (fst x) (fst y)
      (sym (retEq e (f (fst x))) ∙ cong (invEq e)
        (toℕ-injective {k = n} {fj = fst e (f (fst x))} {fk = fst e (f (fst y))} p)
        ∙ retEq e (f (fst y)))))

  digits : {X Y : Type₀} {n : ℕ} → Iso X (Fin n) → X ≃ Y → Y ≃ Fin n
  digits i e = compEquiv (invEquiv e) (isoToEquiv i)

  r : Iso (fst R) (Fin 24)
  r = chart {m = 4} {n = 6} idIso (chart {m = 2} {n = 3} idIso idIso)

  p : Iso (fst P) (Fin 48)
  p = chart {m = 8} {n = 6} idIso (chart {m = 2} {n = 3} idIso idIso)

  w : Iso (fst Full) (Fin 144)
  w = chart {m = 16} {n = 9} (chart {m = 8} {n = 2} idIso idIso) idIso

  at-five : fst B → fst (A 5)
  at-five x = fst Suspension.double (fst bottom x)

  at-four : fst B → fst (A 4)
  at-four x = fst (fst NextTargets.fourteen-four) ((0 , tt) , fst bottom x)

  at-eight : fst B → fst (A 8)
  at-eight x = fst (fst NextTargets.eighteen-eight) ((0 , tt) , fst lifted x)

  cancel : {X Y : Type₀} (e : X ≃ Y) (x y : X) → fst e x ≡ fst e y → x ≡ y
  cancel e x y p₀ = sym (retEq e x) ∙ cong (invEq e) p₀ ∙ retEq e y

abstract
  twelve-two : GroupEquiv (DirProd (C 2) (C 2)) (A 2) → Choice
  twelve-two e = recover (digits (chart {m = 2} {n = 2} idIso idIso) (fst e))
    (fst η₂) (λ x y p₀ → cong (fst TenthLow.up) (cong (fst E₂) p₀))

  thirteen-three : GroupEquiv R (A 3) → Choice
  thirteen-three e = recover (digits r (fst e)) (fst bottom)
    (λ x y p₀ → cong (fst TenthLow.up) p₀)

  thirteen-two : GroupEquiv R (π'Gr 12 (S₊∙ 2)) → Choice
  thirteen-two e = thirteen-three (compGroupEquiv e (invGroupEquiv (hopf 10)))

  fourteen-four : GroupEquiv (DirProd (C 120) R) (A 4) → Choice
  fourteen-four e = recover (digits (chart {m = 120} {n = 24} idIso r) (fst e)) at-four
    (λ x y p₀ → cong (fst TenthLow.up) (cong snd
      (cancel (fst NextTargets.fourteen-four) ((0 , tt) , fst bottom x) ((0 , tt) , fst bottom y) p₀)))

  fifteen-five : GroupEquiv Full (A 5) → WithOdd
  fifteen-five e = recover (digits w (fst e)) at-five
    (λ x y p₀ → cong (fst to-seven) p₀) , TenthChoices.necessary e

  sixteen-six : GroupEquiv Full (A 6) → WithOdd
  sixteen-six e = fifteen-five (compGroupEquiv e (invGroupEquiv five-six))

  seventeen-seven : GroupEquiv P (A 7) → Choice
  seventeen-seven e = recover (digits p (fst e)) (fst lifted) (λ _ _ p₀ → p₀)

  eighteen-eight : GroupEquiv Q (A 8) → Choice
  eighteen-eight e = recover (digits (chart {m = 24} {n = 48} idIso p) (fst e)) at-eight
    (λ x y p₀ → cong snd
      (cancel (fst NextTargets.eighteen-eight) ((0 , tt) , fst lifted x) ((0 , tt) , fst lifted y) p₀))

module FromChoice (c : Choice) where
  open TenthLow.With (fst c) (fst (snd c)) (snd (snd c)) public
    using (on-three; thirteen-two; fourteen-four; formula)
  open TenthChoices.With (fst c) (fst (snd c)) (snd (snd c)) public
    using (seventeen-seven; eighteen-eight; at-two; split-five; split-six; module AtOdd)

module FromBoth (d : WithOdd) where
  open FromChoice (fst d) public
  open AtOdd (fst (snd d)) (snd (snd d)) public
