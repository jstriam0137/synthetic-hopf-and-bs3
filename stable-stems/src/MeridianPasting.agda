{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MeridianPasting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv

module _ {ℓ ℓ' : Level} {X : I → Type ℓ} {Y : I → Type ℓ'}
  (R : (i : I) → X i ≃ Y i) {x : X i0} {y : X i1} where
  abstract
    reflect : (p q : PathP X x y) →
      Path (PathP Y (fst (R i0) x) (fst (R i1) y))
        (λ i → fst (R i) (p i)) (λ i → fst (R i) (q i)) → p ≡ q
    reflect p q h k i = hcomp (λ j → λ
      { (i = i0) → retEq (R i0) x j
      ; (i = i1) → retEq (R i1) y j
      ; (k = i0) → retEq (R i) (p i) j
      ; (k = i1) → retEq (R i) (q i) j }) (invEq (R i) (h k i))

module _ {ℓ : Level} (Y : I → Type ℓ)
  {a b c : Y i0} {d e f : Y i1}
  {p : PathP Y a d} {q : PathP Y b e} {r : PathP Y c f}
  {l : a ≡ b} {l' : b ≡ c} {u : d ≡ e} {u' : e ≡ f} where
  abstract
    paste : SquareP (λ _ i → Y i) p q l u → SquareP (λ _ i → Y i) q r l' u' →
      SquareP (λ _ i → Y i) p r (l ∙ l') (u ∙ u')
    paste s t k i = hcomp (λ j → λ
      { (k = i0) → p i
      ; (k = i1) → t j i
      ; (i = i0) → compPath-filler l l' j k
      ; (i = i1) → compPath-filler u u' j k }) (s k i)

    match : {r' : PathP Y c f} {v : a ≡ c} {w : d ≡ f} →
      SquareP (λ _ i → Y i) p q l u → SquareP (λ _ i → Y i) q r l' u' →
      SquareP (λ _ i → Y i) p r' v w →
      l ∙ l' ≡ v → u ∙ u' ≡ w → r' ≡ r
    match {r' = r'} {v} {w} s t a b c =
      sym (fromPathP {A = λ k → PathP Y (v k) (w k)} a)
      ∙ fromPathP {A = λ k → PathP Y (v k) (w k)}
        (transport (λ j → SquareP (λ _ i → Y i) p r (b j) (c j)) (paste s t))

module _ {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'} (E : A ≃ B) where
  private
    push : {x : A} {v : B} (p : v ≡ fst E x) →
      cong (fst E) (cong (invEq E) p ∙ retEq E x) ≡ secEq E v ∙ p
    push {x} p = J (λ v p →
      cong (fst E) (cong (invEq E) (sym p) ∙ retEq E x) ≡ secEq E v ∙ sym p)
      (cong (cong (fst E)) (sym (lUnit _)) ∙ sym (commPathIsEq (snd E) x) ∙ rUnit _) (sym p)

  abstract
    endpoint : {C : Type ℓ'} (g : B → C) {v w : B} (p : v ≡ w) {x : A} (q : w ≡ fst E x) →
      (cong g (secEq E v) ∙ refl) ∙ cong g (p ∙ q) ≡
      cong (λ z → g (fst E z)) (cong (invEq E) p ∙ cong (invEq E) q ∙ retEq E x)
    endpoint g {v} p {x} q =
      cong (_∙ cong g (p ∙ q)) (sym (rUnit _))
      ∙ sym (cong-∙ g (secEq E v) (p ∙ q))
      ∙ cong (cong g) (sym (push {x = x} (p ∙ q)))
      ∙ cong (cong (λ z → g (fst E z)))
        (cong (_∙ retEq E x) (cong-∙ (invEq E) p q) ∙ sym (assoc _ _ _))
