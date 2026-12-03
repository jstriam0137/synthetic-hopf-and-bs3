{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductPolynomialWeight where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; invEq)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom; GroupEquiv→GroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.MilnorBigraded as Milnor
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorRowConcatenation as Row
import HopfInvariantOne.Algebra.MilnorPositiveGradedRows as Rows
import HopfInvariantOne.Geometry.ActualOperationWordBoundary as Words
import HopfInvariantOne.Geometry.GlobalOperationWordPolynomial as Polynomial
import HopfInvariantOne.Geometry.OrderedWordTensorEvaluation as E

private
  compare : (n : ℕ) (f g : F.Fin n → ℕ)
    → ((i : F.Fin n) → f i ≡ g i) ⊎ (Σ[ i ∈ F.Fin n ] ¬ (f i ≡ g i))
  compare zero f g = inl λ ()
  compare (suc n) f g with discreteℕ (f F.zero) (g F.zero)
  ... | no ne = inr (F.zero , ne)
  ... | yes e with compare n (λ i → f (F.suc i)) (λ i → g (F.suc i))
  ...   | inl eq = inl λ { F.zero → e ; (F.suc i) → eq i }
  ...   | inr (i , ne) = inr (F.suc i , ne)

module At (n d : ℕ) (p : Words.Profile n) (w : Words.Tuple n p)
  (wrong : ¬ (Weight.sumFin n (λ s → suc (p s)) ≡ d)) where
  private
    module G = Rows.At n d
    χ = E.read n (Polynomial.letters w)
    read = compGroupHom (compGroupHom (Milnor.include d n) (MN.include n)) χ
    test = compGroupHom (GroupEquiv→GroupHom G.basis) read
    module On (r : G.Rows) where
      slots = Polynomial.degree (r .fst)
      on-row : (((s : F.Fin n) → suc (p s) ≡ slots s) ⊎ (Σ[ s ∈ F.Fin n ] ¬ (suc (p s) ≡ slots s)))
        → χ .fst (Row.At.polynomial n (r .fst)) ≡ false
      on-row (inl eq) = Empty.rec (wrong (cong (Weight.sumFin n) (funExt eq) ∙ r .snd .snd))
      on-row (inr (s , ne)) = Polynomial.off n p w (r .fst) s ne
    axis : (r : G.Rows) (b : Scalars .fst) → test .fst (G.Free.basis r .fst b) ≡ false
    axis r false = IsGroupHom.pres1 (compGroupHom (G.Free.basis r) test .snd)
    axis r true = cong (χ .fst) (G.representative r) ∙ On.on-row r (compare n (λ s → suc (p s)) (On.slots r))

  vanishes : (α : Milnor.N d n .fst) → χ .fst (α .fst .fst) ≡ false
  vanishes α = cong (read .fst) (sym (secEq (G.basis .fst) α))
    ∙ G.Free.hom-agreement Scalars test trivGroupHom axis (invEq (G.basis .fst) α)
