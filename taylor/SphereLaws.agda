{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereLaws where

-- Taylor's sphere theorem, with the obstruction supplied by Whitehead
-- squares and the H-space classification. No Hopf construction on an
-- arbitrary binary operation is required.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; _and_)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Int using (ℤ; _·_)
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr; _⊎?_)
open import Cubical.Relation.Nullary.Base using (¬_; yes; no; Discrete)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Degree using (degree)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
open import Taylor using (module Theory)
open import TaylorSphere using (module OnSphere)
open TaylorSphere.IntegerParity using (odd; odd-mul)
import WhiteheadDegrees
import SquareOrder
open import HopfInvariantOne.Continuation.SphericalHopfInvariantOne using (classification)
open import HopfInvariantOne.Continuation.SphericalDimensionReadback public using (Listed)
open import HopfInvariantOne.Continuation.SphericalDimensionReadback using (read)

-- A geometric theorem in its own right. On Sⁿ for n ≥ 2, the existence
-- of a binary operation of odd bidegree already implies H-space existence.
module Bidegree (r : ℕ) where
  open OnSphere (suc r) using (S; b; n; p)

  abstract
    odd-axes : (h : S → S → S)
      → p (λ x → h x b) ≡ true → p (h b) ≡ true
      → PT.∥ HSpace (S₊∙ n) ∥₁
    odd-axes h l s = SquareOrder.On.inhabit r (a · c)
      (odd-mul a c ∙ cong₂ _and_ l s) (WhiteheadDegrees.On.annihilates r h)
      where
      a c : ℤ
      a = degree n (λ x → h x b)
      c = degree n (h b)

    allowed : (h : S → S → S)
      → p (λ x → h x b) ≡ true → p (h b) ≡ true → Listed n
    allowed h l s = read n (PT.rec PT.squash₁ (classification n) (odd-axes h l s))

private
  must-be-false : (v : Bool) → ¬ (v ≡ true) → v ≡ false
  must-be-false false _ = refl
  must-be-false true h = Empty.rec (h refl)

binary-obstruction : (m : ℕ) → ¬ Listed (suc m) → OnSphere.BinaryObstruction m
binary-obstruction zero outside = Empty.rec (outside (inr (inl refl)))
binary-obstruction (suc r) outside h l = must-be-false _ λ s →
  outside (Bidegree.allowed r h l s)

module Equations {Symbol : Type₀} (arity : Symbol → ℕ) where
  open Theory arity public

  module System {I : Type₀} (V : I → Type₀) (l r : (i : I) → Term (V i)) where
    open Laws V l r public

    -- Each equation holds up to homotopy. The homotopies need not be
    -- chosen simultaneously, and the operations need not preserve a point.
    Models : {A : Type₀} → Algebra A → Type₀
    Models F = (i : I) → PT.∥ Valid F (l i) (r i) ∥₁

    taylor : (n : ℕ) → ¬ Listed n → (F : Algebra (S₊ n)) → Models F → Undemanding
    taylor zero outside = Empty.rec (outside (inl refl))
    taylor (suc m) outside =
      OnSphere.Classification.taylor m arity V l r (binary-obstruction m outside)

    -- A constructive form, with either an explicit exceptional dimension
    -- or explicit projections and a common constant on the Booleans.
    dichotomy : (n : ℕ) (F : Algebra (S₊ n)) → Models F → Listed n ⊎ Undemanding
    dichotomy n F sat with discreteℕ n 0 ⊎? (discreteℕ n 1 ⊎? (discreteℕ n 3 ⊎? discreteℕ n 7))
    ... | yes listed = inl listed
    ... | no outside = inr (taylor n outside F sat)

    demanding : (n : ℕ) → ¬ Undemanding → (F : Algebra (S₊ n)) → Models F → Listed n
    demanding n demand F sat with dichotomy n F sat
    ... | inl listed = listed
    ... | inr model′ = Empty.rec (demand model′)

    -- For ordinary variable contexts the same selectors give a model
    -- on any pointed type, even if its own equality is undecidable.
    transfer : ((i : I) → Discrete (V i)) → (n : ℕ) → ¬ Listed n
      → (F : Algebra (S₊ n)) → Models F
      → {A : Type₀} → A → Σ[ G ∈ Algebra A ] Satisfies G
    transfer d n outside F sat = universal d (taylor n outside F sat)
