{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.Degree32PolynomialLabels where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ; isSetΣ)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Embedding using (injEmbedding; isEmbedding→hasPropFibers)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.AdmissiblePolynomialWindow as Window
import HopfInvariantOne.Algebra.Degree16AdmissibleList as List16
import HopfInvariantOne.Algebra.PolynomialCoefficients as Poly
open import HopfInvariantOne.Geometry.Degree16TwelveWordRead using (Index)
open Index

private
  weight : W.Strict 16 → ℕ
  weight v = 16 + W.degree (v .fst)
  module L = Window.Low (W.Strict 16) (Window.discrete-strict 16) weight 16 zero-<suc (λ _ → ≤SumLeft)
    using (M; deg; identify-single; zero-degree-unit; positive-lower)
  root = List16.variable-at w16
  root-square = FCM.⟦ root ⟧ FCM.· FCM.⟦ root ⟧
  monomial : Index → L.M
  monomial w9-4-2-1 = FCM.⟦ List16.variable-at w9-4-2-1 ⟧
  monomial w10-4-2 = FCM.⟦ List16.variable-at w10-4-2 ⟧
  monomial w10-5-1 = FCM.⟦ List16.variable-at w10-5-1 ⟧
  monomial w11-4-1 = FCM.⟦ List16.variable-at w11-4-1 ⟧
  monomial w11-5 = FCM.⟦ List16.variable-at w11-5 ⟧
  monomial w12-3-1 = FCM.⟦ List16.variable-at w12-3-1 ⟧
  monomial w12-4 = FCM.⟦ List16.variable-at w12-4 ⟧
  monomial w13-2-1 = FCM.⟦ List16.variable-at w13-2-1 ⟧
  monomial w13-3 = FCM.⟦ List16.variable-at w13-3 ⟧
  monomial w14-2 = FCM.⟦ List16.variable-at w14-2 ⟧
  monomial w15-1 = FCM.⟦ List16.variable-at w15-1 ⟧
  monomial w16 = root-square
  sized : ∀ i → L.deg (monomial i) ≡ 32
  sized w9-4-2-1 = refl
  sized w10-4-2 = refl
  sized w10-5-1 = refl
  sized w11-4-1 = refl
  sized w11-5 = refl
  sized w12-3-1 = refl
  sized w12-4 = refl
  sized w13-2-1 = refl
  sized w13-3 = refl
  sized w14-2 = refl
  sized w15-1 = refl
  sized w16 = refl


Source = Σ[ x ∈ L.M ] L.deg x ≡ 32
private
  encode : Index → Source
  encode i = monomial i , sized i
  value = Poly.Degree.value (W.Strict 16) (λ w → List16.code (w .fst))
  read-code : ℕ → Index
  read-code 0 = w16
  read-code 1 = w9-4-2-1
  read-code 2 = w10-4-2
  read-code 3 = w10-5-1
  read-code 4 = w11-4-1
  read-code 5 = w11-5
  read-code 6 = w12-3-1
  read-code 7 = w12-4
  read-code 8 = w13-2-1
  read-code 9 = w13-3
  read-code 10 = w14-2
  read-code 11 = w15-1
  read-code _ = w16
  restores : ∀ i → read-code (value (monomial i)) ≡ i
  restores w9-4-2-1 = refl
  restores w10-4-2 = refl
  restores w10-5-1 = refl
  restores w11-4-1 = refl
  restores w11-5 = refl
  restores w12-3-1 = refl
  restores w12-4 = refl
  restores w13-2-1 = refl
  restores w13-3 = refl
  restores w14-2 = refl
  restores w15-1 = refl
  restores w16 = refl

  injective : ∀ {i j} → encode i ≡ encode j → i ≡ j
  injective {i} {j} e = sym (restores i) ∙ cong (λ z → read-code (value (z .fst))) e ∙ restores j
  Cover : L.M → Type₀
  Cover x = PT.∥ Σ[ i ∈ Index ] monomial i ≡ x ∥₁
  found : (v : W.Strict 16) (i : Index) → List16.literal i ≡ v .fst → Cover FCM.⟦ v ⟧
  found v w9-4-2-1 p = PT.∣ w9-4-2-1 , cong FCM.⟦_⟧ (W.strict-ext p) ∣₁
  found v w10-4-2 p = PT.∣ w10-4-2 , cong FCM.⟦_⟧ (W.strict-ext p) ∣₁
  found v w10-5-1 p = PT.∣ w10-5-1 , cong FCM.⟦_⟧ (W.strict-ext p) ∣₁
  found v w11-4-1 p = PT.∣ w11-4-1 , cong FCM.⟦_⟧ (W.strict-ext p) ∣₁
  found v w11-5 p = PT.∣ w11-5 , cong FCM.⟦_⟧ (W.strict-ext p) ∣₁
  found v w12-3-1 p = PT.∣ w12-3-1 , cong FCM.⟦_⟧ (W.strict-ext p) ∣₁
  found v w12-4 p = PT.∣ w12-4 , cong FCM.⟦_⟧ (W.strict-ext p) ∣₁
  found v w13-2-1 p = PT.∣ w13-2-1 , cong FCM.⟦_⟧ (W.strict-ext p) ∣₁
  found v w13-3 p = PT.∣ w13-3 , cong FCM.⟦_⟧ (W.strict-ext p) ∣₁
  found v w14-2 p = PT.∣ w14-2 , cong FCM.⟦_⟧ (W.strict-ext p) ∣₁
  found v w15-1 p = PT.∣ w15-1 , cong FCM.⟦_⟧ (W.strict-ext p) ∣₁
  found v w16 p = Empty.rec (<-irrefl (subst (_< 16) (sym (cong W.excess p)) (v .snd .snd)))

  generator : ∀ v → L.deg FCM.⟦ v ⟧ ≡ 32 → Cover FCM.⟦ v ⟧
  generator v p = found v (c .fst) (c .snd)
    where c = List16.classify (v .fst) (v .snd .fst) (inj-m+ {m = 16} p)
  zero-word : ∀ w → W.Admissible w → W.degree w ≡ 0 → w ≡ []
  zero-word [] h p = refl
  zero-word (a ∷ w) h p = Empty.rec (¬-<-zero (subst (0 <_) (m+n≡0→m≡0×n≡0 {m = a} {n = W.degree w} p .fst) (h .fst)))
  at-minimum : ∀ x → L.deg x ≡ 16 → x ≡ FCM.⟦ root ⟧
  at-minimum x p = sym (pair .snd) ∙ cong FCM.⟦_⟧ (W.strict-ext (zero-word (v .fst) (v .snd .fst)
    (inj-m+ {m = 16} (cong L.deg (pair .snd) ∙ p ∙ sym (+-zero 16)))))
    where
    pair = L.identify-single x (subst (0 <_) (sym p) zero-<suc) (subst (_< 32) (sym p) (15 , refl))
    v = pair .fst
  combine : ∀ x y → (L.deg x ≡ 32 → Cover x) → (L.deg y ≡ 32 → Cover y)
    → L.deg x + L.deg y ≡ 32 → Cover (x FCM.· y)
  combine x y hx hy p with splitℕ-< 0 (L.deg x) | splitℕ-< 0 (L.deg y)
  ... | inr zero-x | _ = PT.map (λ { (i , q) → i , q ∙ sym (FCM.identityₗ y) ∙ cong (FCM._· y) (sym (L.zero-degree-unit x zx)) })
    (hy (sym (cong (_+ L.deg y) zx) ∙ p))
    where zx = ≤0→≡0 zero-x
  ... | inl pos-x | inr zero-y = PT.map (λ { (i , q) → i , q ∙ sym (FCM.identityᵣ x) ∙ cong (x FCM.·_) (sym (L.zero-degree-unit y zy)) })
    (hx (sym (+-zero (L.deg x)) ∙ sym (cong (L.deg x +_) zy) ∙ p))
    where zy = ≤0→≡0 zero-y
  ... | inl pos-x | inl pos-y = PT.∣ w16 , sym (cong₂ FCM._·_ (at-minimum x dx) (at-minimum y dy)) ∣₁
    where
    lo-x = L.positive-lower x pos-x
    lo-y = L.positive-lower y pos-y
    dx : L.deg x ≡ 16
    dx = ≤-antisym (≤-+-cancelʳ {k = 16} (subst (L.deg x + 16 ≤_) p (≤-+ˡ {k = L.deg x} lo-y))) lo-x
    dy : L.deg y ≡ 16
    dy = inj-m+ {m = 16} (sym (cong (_+ L.deg y) dx) ∙ p)
  cover : ∀ x → L.deg x ≡ 32 → Cover x
  cover = FCM.ElimProp.f {B = λ x → L.deg x ≡ 32 → Cover x} (isPropΠ λ _ → PT.squash₁)
    generator (λ p → Empty.rec (znots p)) (λ {x} {y} → combine x y)
  selected : ∀ z → fiber encode z
  selected (x , p) = PT.rec (isEmbedding→hasPropFibers (injEmbedding (isSetΣ FCM.trunc (λ _ → isProp→isSet (isSetℕ _ _))) injective) (x , p))
    (λ { (i , q) → i , Σ≡Prop (λ _ → isSetℕ _ _) q }) (cover x p)

labels : Iso Index Source
Iso.fun labels = encode
Iso.inv labels z = selected z .fst
Iso.sec labels z = selected z .snd
Iso.ret labels i = injective (selected (encode i) .snd)

