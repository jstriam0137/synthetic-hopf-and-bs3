{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaPrimarySpan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
open import LayerWords using (H; module Layer)

open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective; isInjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (pullback)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural; module Connecting)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import LayerWords using (module A)
open import OperationSpan using (K; u; tested; module Data; module Span)
open import KappaResolution
open IsGroupHom

-- Every primary class needed to evaluate a tertiary relation
-- comes from the first observations, except for Sq² on the bottom.
fund : P.Generators (CohomologySquares (K 18))
fund _ = u
primary : E.Generators (CohomologySquares (K 18))
primary (0 , _) = P.evaluate (CohomologySquares (K 18)) fund e₁
primary (1 , _) = P.evaluate (CohomologySquares (K 18)) fund e₃
primary (2 , _) = P.evaluate (CohomologySquares (K 18)) fund e₄
primary (3 , _) = P.evaluate (CohomologySquares (K 18)) fund e₆
primary (suc (suc (suc (suc _))) , _) = P.evaluate (CohomologySquares (K 18)) fund e₈

module All {Z : Pointed₀} (j : K 18 →∙ Z)
  (z : E.Generators (CohomologySquares Z))
  (reads : (i : Fin 5) → coHomFun∙ (e i) j (z i) ≡ primary i) where
  open E using (generator) renaming (sum to _⊕_; square to sq)
  private
    module At (k : ℕ) where
      h = coHomHom∙ {G = ℤ/2} k j
      Hit = isInIm h
      lemma : (a : E.Term k) (v : H k (K 18)) → E.evaluate (CohomologySquares (K 18)) primary a ≡ v → Hit v
      lemma a v p = PT.∣ E.evaluate (CohomologySquares Z) z a , E.map-evaluation (pullback j) z a
        ∙ E.generators-evaluation (CohomologySquares (K 18)) _ primary reads a ∙ p ∣₁

      add : {x y : H k (K 18)} → Hit x → Hit y → Hit (A._+_ (K 18) k x y)
      add = PT.map2 (λ { (v , p) (w , q) → A._+_ Z k v w ,
        pres· (snd h) v w ∙ cong₂ (A._+_ (K 18) k) p q })

  abstract
    onto₂₂ : isSurjective (At.h 22)
    onto₂₂ = Span.whole 17 4 (13 , refl) (At.Hit 22) (λ _ → PT.squash₁)
      PT.∣ 0ₕ∙ 22 , pres1 (snd (At.h 22)) ∣₁ (At.add 22)
      ( tested (At.Hit 22) _ (At.lemma 22 (sq 3 (generator (0 , tt))) _
          (P.At.equal (K 18) (P.square 3 e₁) (P.square 3 (P.square 1 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 22) _ (At.lemma 22 (generator (2 , tt)) _
          (P.At.equal (K 18) e₄ (P.square 4 (P.generator (0 , tt))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tt )
  abstract
    onto₂₅ : isSurjective (At.h 25)
    onto₂₅ = Span.whole 17 7 (10 , refl) (At.Hit 25) (λ _ → PT.squash₁)
      PT.∣ 0ₕ∙ 25 , pres1 (snd (At.h 25)) ∣₁ (At.add 25)
      ( tested (At.Hit 25) _ (At.lemma 25 (sq 4 (sq 2 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 4 (P.square 2 e₁)) (P.square 4 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 25) _ (At.lemma 25 (sq 4 (generator (1 , tt))) _
          (P.At.equal (K 18) (P.square 4 e₃) (P.square 5 (P.square 2 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 25) _ (At.lemma 25 (sq 6 (generator (0 , tt))) _
          (P.At.equal (K 18) (P.square 6 e₁) (P.square 6 (P.square 1 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 25) _ (At.lemma 25 (sq 3 (generator (2 , tt))) _
          (P.At.equal (K 18) (P.square 3 e₄) (P.square 7 (P.generator (0 , tt))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tt )
  abstract
    onto₂₇ : isSurjective (At.h 27)
    onto₂₇ = Span.whole 17 9 (8 , refl) (At.Hit 27) (λ _ → PT.squash₁)
      PT.∣ 0ₕ∙ 27 , pres1 (snd (At.h 27)) ∣₁ (At.add 27)
      ( tested (At.Hit 27) _ (At.lemma 27 (sq 6 (sq 2 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 6 (P.square 2 e₁)) (P.square 6 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 27) _ (At.lemma 27 (sq 6 (generator (1 , tt))) _
          (P.At.equal (K 18) (P.square 6 e₃) (P.square 6 (P.square 3 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 27) _ (At.lemma 27 (sq 5 (generator (2 , tt))) _
          (P.At.equal (K 18) (P.square 5 e₄) (P.square 7 (P.square 2 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 27) _ (At.lemma 27 (sq 8 (generator (0 , tt))) _
          (P.At.equal (K 18) (P.square 8 e₁) (P.square 8 (P.square 1 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 27) _ (At.lemma 27 ((sq 5 (generator (2 , tt))) ⊕ ((sq 4 (sq 2 (generator (1 , tt)))) ⊕ ((sq 8 (generator (0 , tt))) ⊕ (sq 6 (sq 2 (generator (0 , tt))))))) _
          (P.At.equal (K 18) (P.sum (P.square 5 e₄) (P.sum (P.square 4 (P.square 2 e₃)) (P.sum (P.square 8 e₁) (P.square 6 (P.square 2 e₁))))) (P.square 9 (P.generator (0 , tt))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tt )
  abstract
    onto₂₈ : isSurjective (At.h 28)
    onto₂₈ = Span.whole 17 10 (7 , refl) (At.Hit 28) (λ _ → PT.squash₁)
      PT.∣ 0ₕ∙ 28 , pres1 (snd (At.h 28)) ∣₁ (At.add 28)
      ( tested (At.Hit 28) _ (At.lemma 28 (sq 6 (sq 3 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 6 (P.square 3 e₁)) (P.square 6 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 28) _ (At.lemma 28 (sq 7 (sq 2 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 7 (P.square 2 e₁)) (P.square 7 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 28) _ (At.lemma 28 (sq 7 (generator (1 , tt))) _
          (P.At.equal (K 18) (P.square 7 e₃) (P.square 7 (P.square 3 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 28) _ (At.lemma 28 ((sq 2 (generator (4 , tt))) ⊕ ((sq 4 (sq 2 (generator (2 , tt)))) ⊕ (sq 7 (sq 2 (generator (0 , tt)))))) _
          (P.At.equal (K 18) (P.sum (P.square 2 e₈) (P.sum (P.square 4 (P.square 2 e₄)) (P.square 7 (P.square 2 e₁)))) (P.square 8 (P.square 2 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 28) _ (At.lemma 28 (sq 9 (generator (0 , tt))) _
          (P.At.equal (K 18) (P.square 9 e₁) (P.square 9 (P.square 1 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 28) _ (At.lemma 28 ((sq 2 (generator (4 , tt))) ⊕ (sq 9 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.sum (P.square 2 e₈) (P.square 9 e₁)) (P.square 10 (P.generator (0 , tt))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tt )
  abstract
    onto₃₁ : isSurjective (At.h 31)
    onto₃₁ = Span.whole 17 13 (4 , refl) (At.Hit 31) (λ _ → PT.squash₁)
      PT.∣ 0ₕ∙ 31 , pres1 (snd (At.h 31)) ∣₁ (At.add 31)
      ( tested (At.Hit 31) _ (At.lemma 31 (sq 8 (sq 4 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 8 (P.square 4 e₁)) (P.square 8 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 31) _ (At.lemma 31 (sq 9 (sq 3 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 9 (P.square 3 e₁)) (P.square 9 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 31) _ (At.lemma 31 ((sq 8 (sq 2 (generator (1 , tt)))) ⊕ (sq 8 (sq 4 (generator (0 , tt))))) _
          (P.At.equal (K 18) (P.sum (P.square 8 (P.square 2 e₃)) (P.square 8 (P.square 4 e₁))) (P.square 9 (P.square 4 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 31) _ (At.lemma 31 (sq 10 (sq 2 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 10 (P.square 2 e₁)) (P.square 10 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 31) _ (At.lemma 31 (sq 10 (generator (1 , tt))) _
          (P.At.equal (K 18) (P.square 10 e₃) (P.square 10 (P.square 3 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 31) _ (At.lemma 31 ((sq 7 (sq 2 (generator (2 , tt)))) ⊕ (sq 9 (sq 3 (generator (0 , tt))))) _
          (P.At.equal (K 18) (P.sum (P.square 7 (P.square 2 e₄)) (P.square 9 (P.square 3 e₁))) (P.square 11 (P.square 2 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 31) _ (At.lemma 31 (sq 12 (generator (0 , tt))) _
          (P.At.equal (K 18) (P.square 12 e₁) (P.square 12 (P.square 1 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 31) _ (At.lemma 31 ((sq 6 (sq 3 (generator (2 , tt)))) ⊕ ((sq 10 (generator (1 , tt))) ⊕ (sq 12 (generator (0 , tt))))) _
          (P.At.equal (K 18) (P.sum (P.square 6 (P.square 3 e₄)) (P.sum (P.square 10 e₃) (P.square 12 e₁))) (P.square 13 (P.generator (0 , tt))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tt )
  abstract
    onto₃₅ : isSurjective (At.h 35)
    onto₃₅ = Span.whole 17 17 (0 , refl) (At.Hit 35) (λ _ → PT.squash₁)
      PT.∣ 0ₕ∙ 35 , pres1 (snd (At.h 35)) ∣₁ (At.add 35)
      ( tested (At.Hit 35) _ (At.lemma 35 (sq 10 (sq 4 (sq 2 (generator (0 , tt))))) _
          (P.At.equal (K 18) (P.square 10 (P.square 4 (P.square 2 e₁))) (P.square 10 (P.square 4 (P.square 2 (P.square 1 (P.generator (0 , tt)))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 35) _ (At.lemma 35 (sq 10 (sq 4 (generator (1 , tt)))) _
          (P.At.equal (K 18) (P.square 10 (P.square 4 e₃)) (P.square 10 (P.square 5 (P.square 2 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 35) _ (At.lemma 35 ((sq 9 (sq 4 (generator (2 , tt)))) ⊕ (sq 13 (sq 3 (generator (0 , tt))))) _
          (P.At.equal (K 18) (P.sum (P.square 9 (P.square 4 e₄)) (P.square 13 (P.square 3 e₁))) (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 35) _ (At.lemma 35 (sq 11 (sq 5 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 11 (P.square 5 e₁)) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 35) _ (At.lemma 35 (sq 12 (sq 4 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 12 (P.square 4 e₁)) (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 35) _ (At.lemma 35 ((sq 12 (sq 2 (generator (1 , tt)))) ⊕ (sq 12 (sq 4 (generator (0 , tt))))) _
          (P.At.equal (K 18) (P.sum (P.square 12 (P.square 2 e₃)) (P.square 12 (P.square 4 e₁))) (P.square 12 (P.square 5 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 35) _ (At.lemma 35 (sq 13 (sq 3 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 13 (P.square 3 e₁)) (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 35) _ (At.lemma 35 ((sq 10 (sq 3 (generator (2 , tt)))) ⊕ ((sq 12 (sq 2 (generator (1 , tt)))) ⊕ (sq 12 (sq 4 (generator (0 , tt)))))) _
          (P.At.equal (K 18) (P.sum (P.square 10 (P.square 3 e₄)) (P.sum (P.square 12 (P.square 2 e₃)) (P.square 12 (P.square 4 e₁)))) (P.square 13 (P.square 4 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 35) _ (At.lemma 35 (sq 14 (sq 2 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 14 (P.square 2 e₁)) (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 35) _ (At.lemma 35 (sq 14 (generator (1 , tt))) _
          (P.At.equal (K 18) (P.square 14 e₃) (P.square 14 (P.square 3 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 35) _ (At.lemma 35 ((sq 7 (sq 2 (generator (4 , tt)))) ⊕ (sq 13 (sq 3 (generator (0 , tt))))) _
          (P.At.equal (K 18) (P.sum (P.square 7 (P.square 2 e₈)) (P.square 13 (P.square 3 e₁))) (P.square 15 (P.square 2 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 35) _ (At.lemma 35 (sq 16 (generator (0 , tt))) _
          (P.At.equal (K 18) (P.square 16 e₁) (P.square 16 (P.square 1 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested (At.Hit 35) _ (At.lemma 35 ((sq 7 (sq 2 (generator (4 , tt)))) ⊕ ((sq 10 (sq 3 (generator (2 , tt)))) ⊕ ((sq 9 (sq 4 (generator (2 , tt)))) ⊕ ((sq 12 (sq 2 (generator (1 , tt)))) ⊕ ((sq 8 (sq 4 (sq 2 (generator (1 , tt))))) ⊕ ((sq 16 (generator (0 , tt))) ⊕ ((sq 14 (sq 2 (generator (0 , tt)))) ⊕ ((sq 13 (sq 3 (generator (0 , tt)))) ⊕ (sq 10 (sq 4 (sq 2 (generator (0 , tt))))))))))))) _
          (P.At.equal (K 18) (P.sum (P.square 7 (P.square 2 e₈)) (P.sum (P.square 10 (P.square 3 e₄)) (P.sum (P.square 9 (P.square 4 e₄)) (P.sum (P.square 12 (P.square 2 e₃)) (P.sum (P.square 8 (P.square 4 (P.square 2 e₃))) (P.sum (P.square 16 e₁) (P.sum (P.square 14 (P.square 2 e₁)) (P.sum (P.square 13 (P.square 3 e₁)) (P.square 10 (P.square 4 (P.square 2 e₁))))))))))) (P.square 17 (P.generator (0 , tt))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tt )
