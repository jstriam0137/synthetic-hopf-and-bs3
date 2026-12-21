{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaPrimaryLine where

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

-- Only the indecomposable Sq¹⁶ can contribute in degree 34.
import Cubical.Data.Empty
open import KappaFirstLayer
open import KappaPrimarySpan using (fund; primary)
import StemSeven.TenTools as Tools
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open E using (generator) renaming (sum to _⊕_; square to sq)
module At {X : Pointed₀} (x : X →∙ K 18) (l : Initial.Choice x) where
  module B = Initial x
  module L = B.At l
  private
    h = coHomHom∙ {G = ℤ/2} 34 x
    m = fst h
    s = P.evaluate (CohomologySquares (K 18)) fund (P.square 16 (P.generator (0 , tt)))
    InLine : H 34 (K 18) → Type₀
    InLine y = PT.∥ (m y ≡ 0ₕ∙ 34) ⊎ (m y ≡ m s) ∥₁
    plus = A._+_ X 34
    add : {a b : H 34 (K 18)} → InLine a → InLine b → InLine (A._+_ (K 18) 34 a b)
    add {a} {b} = PT.map2 (λ { (inl p) (inl q) → inl (pres· (snd h) a b ∙ plus-zero p q)
                     ; (inl p) (inr q) → inr (pres· (snd h) a b ∙ cong₂ plus p q ∙ A.+IdL X 34 _)
                     ; (inr p) (inl q) → inr (pres· (snd h) a b ∙ cong₂ plus p q ∙ A.+IdR X 34 _)
                     ; (inr p) (inr q) → inl (pres· (snd h) a b ∙ cong₂ plus p q ∙ Tools.RedGroup.twice X 34 (m s)) })
    kill : (a : E.Term 34) (v : H 34 (K 18)) → E.evaluate (CohomologySquares (K 18)) primary a ≡ v → InLine v
    kill a v p = PT.∣ inl (cong m (sym (E.map-evaluation (pullback B.j) L.z a
      ∙ E.generators-evaluation (CohomologySquares (K 18)) _ primary L.reads a ∙ p))
      ∙ Exact.Exact.composite-zero x ℤ/2 34 (L.eval a)) ∣₁

  abstract
    line : (v : H 34 (K 18)) → InLine v
    line = Span.whole 17 16 (1 , refl) InLine (λ _ → PT.squash₁)
      PT.∣ inl (pres1 (snd h)) ∣₁ add
      ( tested InLine _ (kill (sq 9 (sq 4 (sq 2 (generator (0 , tt))))) _
          (P.At.equal (K 18) (P.square 9 (P.square 4 (P.square 2 e₁))) (P.square 9 (P.square 4 (P.square 2 (P.square 1 (P.generator (0 , tt)))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested InLine _ (kill ((sq 8 (sq 4 (generator (2 , tt)))) ⊕ ((sq 13 (sq 2 (generator (0 , tt)))) ⊕ ((sq 12 (sq 3 (generator (0 , tt)))) ⊕ (sq 11 (sq 4 (generator (0 , tt))))))) _
          (P.At.equal (K 18) (P.sum (P.square 8 (P.square 4 e₄)) (P.sum (P.square 13 (P.square 2 e₁)) (P.sum (P.square 12 (P.square 3 e₁)) (P.square 11 (P.square 4 e₁))))) (P.square 10 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested InLine _ (kill (sq 10 (sq 5 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 10 (P.square 5 e₁)) (P.square 10 (P.square 5 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested InLine _ (kill (sq 11 (sq 4 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 11 (P.square 4 e₁)) (P.square 11 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested InLine _ (kill ((sq 11 (sq 2 (generator (1 , tt)))) ⊕ (sq 11 (sq 4 (generator (0 , tt))))) _
          (P.At.equal (K 18) (P.sum (P.square 11 (P.square 2 e₃)) (P.square 11 (P.square 4 e₁))) (P.square 11 (P.square 5 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested InLine _ (kill (sq 12 (sq 3 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 12 (P.square 3 e₁)) (P.square 12 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested InLine _ (kill (sq 12 (generator (2 , tt))) _
          (P.At.equal (K 18) (P.square 12 e₄) (P.square 12 (P.square 4 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested InLine _ (kill (sq 13 (sq 2 (generator (0 , tt)))) _
          (P.At.equal (K 18) (P.square 13 (P.square 2 e₁)) (P.square 13 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested InLine _ (kill (sq 13 (generator (1 , tt))) _
          (P.At.equal (K 18) (P.square 13 e₃) (P.square 13 (P.square 3 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested InLine _ (kill ((sq 6 (sq 2 (generator (4 , tt)))) ⊕ ((sq 13 (generator (1 , tt))) ⊕ ((sq 13 (sq 2 (generator (0 , tt)))) ⊕ (sq 12 (sq 3 (generator (0 , tt))))))) _
          (P.At.equal (K 18) (P.sum (P.square 6 (P.square 2 e₈)) (P.sum (P.square 13 e₃) (P.sum (P.square 13 (P.square 2 e₁)) (P.square 12 (P.square 3 e₁))))) (P.square 14 (P.square 2 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested InLine _ (kill (sq 15 (generator (0 , tt))) _
          (P.At.equal (K 18) (P.square 15 e₁) (P.square 15 (P.square 1 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
      , tested InLine s PT.∣ inr refl ∣₁
      , tt )

    separate : {D : Pointed₀} (b : D →∙ X) (v : H 34 (K 18)) →
      coHomFun∙ 34 b (m v) ≡ 0ₕ∙ 34 →
      (((w : H 34 (K 18)) → coHomFun∙ 34 (x ∘∙ b) w ≡ 0ₕ∙ 34) → Cubical.Data.Empty.⊥)
      → m v ≡ 0ₕ∙ 34
    separate b v p nz = PT.rec (ST.squash₂ _ _) (λ { (inl q) → q
      ; (inr q) → Cubical.Data.Empty.rec (nz λ w → sym (F.compose 34 b x w) ∙
        PT.rec (ST.squash₂ _ _) (λ { (inl t) → cong (coHomFun∙ 34 b) t ∙ pres1 (snd (coHomHom∙ 34 b))
          ; (inr t) → cong (coHomFun∙ 34 b) (t ∙ sym q) ∙ p }) (line w)) }) (line v)
