{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeComparisonRanks where

-- One- and two-letter spans in the first few degrees of K(𝔽₂,51)
-- and K(𝔽₂,53). No independence or decidability assumptions are needed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Sigma
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)
open import ProbeComparisonBasis using (module Two; module Three; module One; module First; module Unit53)
open import SuspendedProjectiveClass using (K)

Line : {X : Pointed₀} {d : ℕ} → fst (H X d) → fst (H X d) → Type
Line {d = d} a x = T.∥ (x ≡ 0ₕ∙ d) ⊎ (x ≡ a) ∥₁

module Span {X : Pointed₀} {d : ℕ} (a : fst (H X d)) where
  private module G = AbGroupStr (snd (H X d))
  abstract
    zero : Line a (0ₕ∙ d)
    zero = T.∣ inl refl ∣₁

    plus : (x y : fst (H X d)) → Line a x → Line a y → Line a (x G.+ y)
    plus x y = T.rec2 T.squash₁ λ
      { (inl p) t → subst (Line a) (sym (cong (G._+ y) p ∙ G.+IdL y)) T.∣ t ∣₁
      ; (inr p) (inl q) → T.∣ inr (cong₂ G._+_ p q ∙ G.+IdR _) ∣₁
      ; (inr p) (inr q) → T.∣ inl (cong₂ G._+_ p q ∙ At.red-two X d a) ∣₁ }

module Plane {X : Pointed₀} {d : ℕ} (a b : fst (H X d)) where
  private module G = AbGroupStr (snd (H X d))
  Form : fst (H X d) → Type
  Form x = T.∥ (x ≡ 0ₕ∙ d) ⊎ ((x ≡ a) ⊎ ((x ≡ b) ⊎ (x ≡ a G.+ b))) ∥₁

  private
    Lines : fst (H X d) → Type
    Lines x = T.∥ Σ[ u ∈ fst (H X d) ] Σ[ v ∈ fst (H X d) ]
      (Line a u) Cubical.Data.Sigma.× (Line b v) Cubical.Data.Sigma.× (x ≡ u G.+ v) ∥₁

    split : (x : fst (H X d)) → Form x → Lines x
    split x = T.rec T.squash₁ λ
      { (inl p) → T.∣ 0ₕ∙ d , 0ₕ∙ d , Span.zero a , Span.zero b , p ∙ sym (G.+IdL _) ∣₁
      ; (inr (inl p)) → T.∣ a , 0ₕ∙ d , T.∣ inr refl ∣₁ , Span.zero b , p ∙ sym (G.+IdR _) ∣₁
      ; (inr (inr (inl p))) → T.∣ 0ₕ∙ d , b , Span.zero a , T.∣ inr refl ∣₁ , p ∙ sym (G.+IdL _) ∣₁
      ; (inr (inr (inr p))) → T.∣ a , b , T.∣ inr refl ∣₁ , T.∣ inr refl ∣₁ , p ∣₁ }

    join : (x u v : fst (H X d)) → x ≡ u G.+ v → Line a u → Line b v → Form x
    join x u v h = T.map2 λ
      { (inl p) (inl q) → inl (h ∙ cong₂ G._+_ p q ∙ G.+IdL _)
      ; (inr p) (inl q) → inr (inl (h ∙ cong₂ G._+_ p q ∙ G.+IdR _))
      ; (inl p) (inr q) → inr (inr (inl (h ∙ cong₂ G._+_ p q ∙ G.+IdL _)))
      ; (inr p) (inr q) → inr (inr (inr (h ∙ cong₂ G._+_ p q))) }

  abstract
    plus : (x y : fst (H X d)) → Form x → Form y → Form (x G.+ y)
    plus x y p q = T.rec2 T.squash₁
      (λ { (u , v , t , r , h) (s , w , l , k , e) →
        join _ (u G.+ s) (v G.+ w) (cong₂ G._+_ h e ∙ AbGroupTheory.comm-4 (H X d) _ _ _ _)
          (Span.plus a u s t l) (Span.plus b v w r k) }) (split x p) (split y q)

abstract
  one : One.Basis.Generate → (x : fst (H (K 51) 52)) →
    Line (SqRed⁺ 51 1 One.u) x
  one gen = One.all gen (Line (SqRed⁺ 51 1 One.u))
    (λ _ → T.squash₁) (Span.zero _) (Span.plus _) (T.∣ inr One.w1 ∣₁ , tt)

  two : Two.Basis.Generate → (x : fst (H (K 51) 53)) →
    Line (SqRed⁺ 51 2 Two.u) x
  two gen = Two.all gen (Line (SqRed⁺ 51 2 Two.u))
    (λ _ → T.squash₁) (Span.zero _) (Span.plus _) (T.∣ inr Two.w2 ∣₁ , tt)

  unit : Unit53.Basis.Generate → (x : fst (H (K 53) 53)) →
    Line Unit53.u x
  unit gen = Unit53.all gen (Line Unit53.u)
    (λ _ → T.squash₁) (Span.zero _) (Span.plus _) (T.∣ inr Unit53.unit ∣₁ , tt)

  first : First.Basis.Generate → (x : fst (H (K 53) 54)) →
    Line (SqRed⁺ 53 1 First.u) x
  first gen = First.all gen (Line (SqRed⁺ 53 1 First.u))
    (λ _ → T.squash₁) (Span.zero _) (Span.plus _) (T.∣ inr First.w1 ∣₁ , tt)

  three : Three.Basis.Generate → (x : fst (H (K 51) 54)) →
    Plane.Form (SqRed⁺ 52 2 (SqRed⁺ 51 1 Three.u)) (SqRed⁺ 51 3 Three.u) x
  three gen = Three.all gen (Plane.Form (SqRed⁺ 52 2 (SqRed⁺ 51 1 Three.u)) (SqRed⁺ 51 3 Three.u))
    (λ _ → T.squash₁) T.∣ inl refl ∣₁ (Plane.plus _ _)
    (T.∣ inr (inl Three.w21) ∣₁ , T.∣ inr (inr (inl Three.w3)) ∣₁ , tt)
