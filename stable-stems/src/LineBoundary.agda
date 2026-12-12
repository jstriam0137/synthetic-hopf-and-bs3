{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module LineBoundary where

-- A boundary map on the marked S⁷ fibre extends over CP⁴ if its
-- restriction along CP³ is constant there. On a diagonal of four
-- variables, subtract the diagonal from the sum of the four axes.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; lCancel; assoc)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereToPropElim)
import Cubical.HITs.Join as Jn
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import DiagonalTorus using (T; Line; o)
open import StemSeven.ProjectiveExtension using (module CP; total)
open import CrossPower using (power)
import FourDiagonal as Four

Q = CP.coordinates 3 o
u₀ = CP.coordinate-point 3
L = typ (Ω (S₊∙ 16))

module Row (X : T → Type₀) where
  Family : Type₀
  Family = (z : CP.HP 3) → X (fst z)

  Covers : (Q → X o) → Type₀
  Covers f = PT.∥ Σ[ G ∈ Family ] ((u : Q) → G (o , u) ≡ f u) ∥₁

  Given : X o → Type₀
  Given h = PT.∥ Σ[ F ∈ ((z : CP.HP 4) → X (fst z)) ] F (pt (CP.HP∙ 4)) ≡ h ∥₁

  module Fill (h : X o) (G : Family) (p : (u : Q) → G (o , u) ≡ h) where
    private
      tip : (x : T) → Line x → X x
      tip x q = subst X q h
      edge : (x : T) (q : Line x) (u : CP.coordinates 3 x) → G (x , u) ≡ tip x q
      edge x = J (λ y q → (u : CP.coordinates 3 y) → G (y , u) ≡ tip y q)
        (λ u → p u ∙ sym (substRefl {B = X} h))

    extend : (z : CP.HP 4) → X (fst z)
    extend (x , Jn.inl u) = G (x , u)
    extend (x , Jn.inr q) = tip x q
    extend (x , Jn.push u q i) = edge x q u i

  abstract
    lift : (h : X o) → Covers (λ _ → h) → Given h
    lift h = PT.map λ { (G , p) → Fill.extend h G p , p u₀ }

private
  e : Q ≃ S₊ 7
  e = compEquiv (invEquiv (CP.total-coordinates 3)) (total 3)

  abstract
    base : PT.∥ invEq e (ptSn 7) ≡ u₀ ∥₁
    base = PT.map (λ p → cong (invEq e) (sym p) ∙ retEq e u₀)
      (sphereToPropElim 6 {A = λ x → PT.∥ x ≡ ptSn 7 ∥₁} (λ _ → PT.squash₁)
        PT.∣ refl ∣₁ (fst e u₀))

    cancel : (p q : L) → sym p ∙ (p ∙ q) ≡ q
    cancel p q = assoc (sym p) p q ∙ cong (_∙ q) (lCancel p) ∙ sym (lUnit q)

    triple : (p : L) → p ∙ p ∙ p ≡ power 3 p
    triple p = cong (p ∙_) (cong (p ∙_) (rUnit p))

module On (X : T → Type₀) (a : X o ≃ S₊ 15) where
  open Row (λ x → X x → L) public using (Covers; Given; lift)
  D = X o → L
  Quad = Q → Q → Q → Q → D

  private
    abstract
      add : (f g : Q → D) → Covers f → Covers g → Covers (λ z x → f z x ∙ g z x)
      add f g = PT.map2 (λ { (F , p) (G , q) → (λ z x → F z x ∙ G z x) ,
        λ z → funExt λ x → cong₂ _∙_ (funExt⁻ (p z) x) (funExt⁻ (q z) x) })

      subtract : (f g : Q → D) → Covers f → Covers g → Covers (λ z x → sym (f z x) ∙ g z x)
      subtract f g = PT.map2 (λ { (F , p) (G , q) → (λ z x → sym (F z x) ∙ G z x) ,
        λ z → funExt λ x → cong₂ _∙_ (cong sym (funExt⁻ (p z) x)) (funExt⁻ (q z) x) })

  module Combine (f : Quad) where
    diag A B C D₄ sum : Q → D
    diag = λ z → f z z z z
    A = λ z → f z u₀ u₀ u₀
    B = λ z → f u₀ z u₀ u₀
    C = λ z → f u₀ u₀ z u₀
    D₄ = λ z → f u₀ u₀ u₀ z
    sum = λ z x → A z x ∙ B z x ∙ (C z x ∙ D₄ z x)
    fixed : D
    fixed = λ x → power 3 (diag u₀ x)

    private
      F : Four.Family
      F i j k l y = f (invEq e i) (invEq e j) (invEq e k) (invEq e l) (invEq a y)
      Law : Q → Q → X o → Type₀
      Law u z x = f z z z z x ∙ f u u u u x ∙ (f u u u u x ∙ f u u u u x) ≡
        f z u u u x ∙ f u z u u x ∙ (f u u z u x ∙ f u u u z x)

      abstract
        algebra : PT.∥ ((z : Q) (x : X o) → sym (diag z x) ∙ sum z x ≡ fixed x) ∥₁
        algebra = PT.map2 (λ p h z x → cong (sym (diag z x) ∙_) (sym
          (subst {A = Σ[ _ ∈ Q ] Σ[ _ ∈ Q ] X o} (λ w → Law (fst w) (fst (snd w)) (snd (snd w)))
            (λ i → p i , retEq e z i , retEq a x i) (h (fst e z) (fst a x))))
          ∙ cancel (diag z x) _ ∙ triple (diag u₀ x)) base (Four.diagonal F)

    abstract
      complete : Covers diag → Covers A → Covers B → Covers C → Covers D₄ → Given fixed
      complete v a₁ a₂ a₃ a₄ = lift fixed (PT.rec PT.squash₁
        (λ p → subst {x = λ z x → sym (diag z x) ∙ sum z x} {y = λ _ → fixed} Covers (funExt (λ z → funExt (p z)))
          (subtract diag sum v (add A (λ z x → B z x ∙ (C z x ∙ D₄ z x)) a₁
            (add B (λ z x → C z x ∙ D₄ z x) a₂ (add C D₄ a₃ a₄))))) algebra)
