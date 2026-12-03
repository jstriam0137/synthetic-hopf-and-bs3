{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveExternalCartanConvolution where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; _∸_)
open import Cubical.Data.Bool using (Bool; _and_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word; Admissible; excess)
import HopfInvariantOne.Algebra.ProjectiveCartanFunctionals as F
import HopfInvariantOne.Geometry.TaggedExternalRead as R
import HopfInvariantOne.Serre.BorelEMMonomialValues as M
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan
import HopfInvariantOne.Geometry.UniversalProjectiveWordReadback as Universal
open import HopfInvariantOne.Geometry.ProjectivePairingDefinition using (pair)
import HopfInvariantOne.Geometry.ProjectivePairingProductLaw as K
open import HopfInvariantOne.Geometry.ProjectivePowerCoordinates using (Product)

sq : (X : Type₀) → ℕ → R.Class X → R.Class X
sq X i (p , x) = p + i , Cartan.Construction.SqH⁺ X p i x
private
  natural : {X Y : Type₀} (f : X → Y) (p i : ℕ) (x : coHom p ℤ/2 Y) →
    Cartan.Construction.SqH⁺ X p i (coHomFun p f x) ≡ coHomFun (p + i) f (Cartan.Construction.SqH⁺ Y p i x)
  natural f p i = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

module At (A B : Type₀) where
  X = A × B
  module T = R.At A B using (cross)
  module C = Cartan.Construction X using (cupH⁺; cupH⁺-source; SqH⁺)
  module Q = F.At X using (square; cartan)
  plus-cross : R.Class A → R.Class B → R.Class X
  plus-cross (p , u) (q , v) = p + q , C.cupH⁺ p q (coHomFun p fst u) (coHomFun q snd v)
  converts : ∀ x y → T.cross x y ≡ plus-cross x y
  converts (p , u) (q , v) = M.At.convert X _ _ ∙ cong (p + q ,_) (sym (C.cupH⁺-source p q _ _))

  convolution : ℕ → (R.Class A → R.Class B → Bool) → R.Class A → R.Class B → Bool
  convolution i f x y = F.total i (λ j → f (sq A (i ∸ j) x) (sq B j y))
  abstract
    one-square : (ρ : R.Read X) (i : ℕ) (x : R.Class A) (y : R.Class B) →
      R.read X (Q.square ρ i) (T.cross x y) ≡ convolution i (λ a b → R.read X ρ (T.cross a b)) x y
    one-square ρ i x@(p , u) y@(q , v) = cong (R.read X (Q.square ρ i)) (converts x y)
      ∙ Q.cartan ρ p q i (coHomFun p fst u) (coHomFun q snd v)
      ∙ F.congruent i _ _ (λ j le → cong (ρ ((p + (i ∸ j)) + (q + j)) .fst)
          (cong₂ (C.cupH⁺ (p + (i ∸ j)) (q + j)) (natural fst p (i ∸ j) u) (natural snd q j v))
        ∙ cong (R.read X ρ) (sym (converts (sq A (i ∸ j) x) (sq B j y))))

  splits : Word → (R.Class A → R.Class B → Bool) → R.Class A → R.Class B → Bool
  splits [] f = f
  splits (i ∷ w) f = splits w (convolution i f)
  word : (ρ : R.Read X) (w : Word) (x : R.Class A) (y : R.Class B) →
    R.read X (Universal.At.reader X ρ w) (T.cross x y) ≡ splits w (λ a b → R.read X ρ (T.cross a b)) x y
  word ρ [] x y = refl
  word ρ (i ∷ w) x y = word (Q.square ρ i) w x y
    ∙ cong (λ f → splits w f x y) (funExt λ a → funExt (one-square ρ i a))

module Pair (A : Type₀) (r : ℕ) (α : R.Read A) (β : R.Read (Product r)) where
  B = Product r
  module S = At A B using (word; splits; module T)
  ρ = pair r A α β
  actual : (w : Word) (x : R.Class A) (y : R.Class B) →
    R.read (A × B) (Universal.At.reader (A × B) ρ w) (S.T.cross x y) ≡
    S.splits w (λ a b → R.read A α a and R.read B β b) x y
  actual w x y = S.word ρ w x y ∙ cong (λ f → S.splits w f x y) (funExt λ a → funExt (K.law r A α β a))
  module U = Universal.At (A × B) using (module C; limited; observe; reader)
  on-operation : (w : Word) (x : R.Class A) (y : R.Class B) → Admissible w → excess w ≤ S.T.cross x y .fst →
    U.observe ρ (U.C.homogeneous-word w (S.T.cross x y)) ≡
    S.splits w (λ a b → R.read A α a and R.read B β b) x y
  on-operation w x y good fits = U.limited ρ (S.T.cross x y .fst) (S.T.cross x y .snd) w good fits ∙ actual w x y
