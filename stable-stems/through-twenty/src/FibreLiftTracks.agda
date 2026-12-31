{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreLiftTracks where

-- Strictify the underlying function of a lift through a pointed
-- fibre while retaining the pointwise nullhomotopy. The only
-- connectivity needed for a prescribed null is on the target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedPathP)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
import Cubical.HITs.PropositionalTruncation as T

module At {U Y L : Pointed₀} (q : Y →∙ L) (g : U →∙ Y) where
  proj : fiber∙ q →∙ Y
  proj = fst , refl
  Null = (s : typ U) → fst q (fst g s) ≡ pt L
  Base : Null → Type
  Base h = PathP (λ i → fst q (snd g i) ≡ pt L) (h (pt U)) (snd q)
  Section = Σ[ h ∈ Null ] Base h

  map : Section → U →∙ fiber∙ q
  fst (map l) s = fst g s , fst l s
  snd (map l) = ΣPathP (snd g , snd l)

  extract : (j : U →∙ fiber∙ q) → proj ∘∙ j ≡ g → Null
  extract j p s = cong (fst q) (sym (cong (λ b → fst b s) p)) ∙ snd (fst j s)

  abstract
    base : isConnected 3 (typ L) → (h : Null) → T.∥ Base h ∥₁
    base c h = inhabited (isConnectedPathP 1 {A = λ i → fst q (snd g i) ≡ pt L}
        (isConnectedPath 2 c _ _) (h (pt U)) (snd q))
    over : (l : Section) → proj ∘∙ map l ≡ g
    over l = ΣPathP (refl , sym (rUnit (snd g)))
    compute : (l : Section) (s : typ U) → cong (λ z → fst z s) (over l) ≡ refl
    compute l s = refl

module Compare {U Y L L′ : Pointed₀} (q : Y →∙ L) (q′ : Y →∙ L′) (g h : U →∙ Y)
    (θ : Y →∙ Y) (e : h ≡ θ ∘∙ g) (a : At.Section q g) (b : At.Section q′ h) where
  module A = At q g
  module B = At q′ h
  abstract
    square : B.proj ∘∙ B.map b ≡ θ ∘∙ (A.proj ∘∙ A.map a)
    square = B.over b ∙ e ∙ cong (θ ∘∙_) (sym (A.over a))
    compute : (s : typ U) → cong (λ z → fst z s) square ≡ cong (λ z → fst z s) e
    compute s = cong-∙ ev (B.over b) (e ∙ cong (θ ∘∙_) (sym (A.over a)))
      ∙ cong (_∙ cong ev (e ∙ cong (θ ∘∙_) (sym (A.over a)))) (B.compute b s) ∙ sym (lUnit _)
      ∙ cong-∙ ev e (cong (θ ∘∙_) (sym (A.over a)))
      ∙ cong (cong ev e ∙_) (cong (λ p → cong (fst θ) (sym p)) (A.compute a s)) ∙ sym (rUnit _)
      where
      ev : (U →∙ Y) → typ Y
      ev z = fst z s
