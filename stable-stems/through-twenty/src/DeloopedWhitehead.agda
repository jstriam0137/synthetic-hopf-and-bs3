{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DeloopedWhitehead where

-- A Whitehead product becomes null after mapping into a delooping
-- whenever the corresponding join on the right arm is null.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; cong-∙∙)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (north; merid; Susp; Susp∙; suspFun; toSusp)
open import Cubical.HITs.Wedge using (_⋁_)
open import Cubical.Homotopy.Whitehead using (joinTo⋁)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Join as J
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import DeloopedLine

V : Pointed₀ → Pointed₀ → Type₀
V A B = Susp∙ (typ A) ⋁ Susp∙ (typ B)
w : (A B : Pointed₀) → J.join (typ A) (typ B) → V A B
w A B = joinTo⋁ {A = A} {B = B}

Null : {ℓ : Level} {U : Type₀} {D : Type ℓ} → (U → D) → Type ℓ
Null {D = D} f = T.∥ Σ[ x ∈ D ] f ≡ (λ _ → x) ∥₁

Vanishing : (A B X : Pointed₀) → Type₀
Vanishing A B X = (g : B →∙ X) → Null (J.join→ (idfun (typ A)) (fst g))

private
  module Natural (A B X : Pointed₀) (g : B →∙ X) where
    u = J.join→ (idfun (typ A)) (fst g)
    act : V A B → V A X
    act (P.inl x) = P.inl x
    act (P.inr y) = P.inr (suspFun (fst g) y)
    act (P.push tt i) = P.push tt i

    abstract
      square : (t : J.join (typ A) (typ B)) → act (w A B t) ≡ w A X (u t)
      square (J.inl x) = refl
      square (J.inr y) = refl
      square (J.push x y i) l = edge l i
        where
        law : cong (suspFun (fst g)) (toSusp B y) ≡ toSusp X (fst g y)
        law = cong-∙ (suspFun (fst g)) (merid y) (sym (merid (pt B)))
          ∙ cong (λ z → merid (fst g y) ∙ sym (merid z)) (snd g)
        hook : Path (Susp (typ X)) north north → Path (V A X) (P.inr north) (P.inl north)
        hook q = (λ i → P.inr (q i)) ∙∙ sym (P.push tt) ∙∙ (λ i → P.inl (toSusp A x i))
        edge : cong (act ∘ w A B) (J.push x y) ≡ cong (w A X ∘ u) (J.push x y)
        edge = cong-∙∙ act (λ i → P.inr (toSusp B y i)) (sym (P.push tt)) (λ i → P.inl (toSusp A x i))
          ∙ cong hook law

    module Over {ℓ : Level} {D : Type ℓ} (h : V A B → D) (j : Susp (typ X) → D)
        (eq : j ∘ suspFun (fst g) ≡ h ∘ P.inr) where
      t : V A X → D
      t (P.inl x) = h (P.inl x)
      t (P.inr y) = j y
      t (P.push tt i) = (cong h (P.push tt) ∙ sym (funExt⁻ eq north)) i

      compare : (x : V A B) → t (act x) ≡ h x
      compare (P.inl x) = refl
      compare (P.inr y) = funExt⁻ eq y
      compare (P.push tt i) k = compPath-filler (cong h (P.push tt)) (sym (funExt⁻ eq north)) (~ k) i

      abstract
        vanishes : Null u → Null (h ∘ w A B)
        vanishes = T.map λ { (z , p) → t (w A X z) , funExt λ x →
          sym (compare (w A B x)) ∙ cong t (square x ∙ cong (w A X) (funExt⁻ p x)) }

module At {ℓ : Level} (A B X : Pointed₀) (D : Pointed ℓ) (e : X ≃∙ Ω D) where
  module L = DeloopedLine.At D (fst e)
  abstract
    vanish : Vanishing A B X → (h : V A B → typ D) → h (P.inl north) ≡ pt D → Null (h ∘ w A B)
    vanish kill h p = Natural.Over.vanishes A B X g h L.j eq (kill g)
      where
      r : Susp∙ (typ B) →∙ D
      r = h ∘ P.inr , sym (cong h (P.push tt)) ∙ p
      g : B →∙ X
      g = fst (L.factor B r) , fst (snd (L.factor B r)) ∙ cong (invEq (fst e)) (sym (snd e))
        ∙ retEq (fst e) (pt X)
      eq : L.j ∘ suspFun (fst g) ≡ h ∘ P.inr
      eq = snd (snd (L.factor B r))
