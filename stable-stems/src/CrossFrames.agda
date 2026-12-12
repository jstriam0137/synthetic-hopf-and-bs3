{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module CrossFrames where

-- Small charts for all path spaces in a possibly larger delooping.
-- The equivalence, inverse translation and the specified sign homotopy
-- are part of the chart. This lets the marked fiber use the literal
-- quaternionic operations of the Cayley–Dickson construction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (ua; ua-unglue)
open import Cubical.Foundations.HLevels using (isPropΣ; isPropΠ)
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _≃∙_)
open import Cubical.Foundations.GroupoidLaws using (assoc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
import Cubical.HITs.Truncation as Tr
open import Cubical.HITs.Sn using (S₊∙)
import SyntheticGeometry.BS3.LoopMultiplication as L
import SyntheticGeometry.BS3.QuaternionicImaginaries as I₃
open import CrossLow using (Q∙; Q; o)

module On {ℓ : Level} (P : Pointed ℓ) (e : Q∙ ≃∙ Ω P) where
  T = typ P
  p = pt P
  X = L.multiply P Q∙ e
  module Imag = I₃.Construction P e X (L.unit-left P Q∙ e)
    (L.unit-right P Q∙ e) (L.preserves P Q∙ e)

  Chart : T → T → Type (ℓ-max (ℓ-suc ℓ-zero) ℓ)
  Chart x y = Σ[ U ∈ Type₀ ] U ≃ (x ≡ y)

  private
    variable x y z w : T

  marked : Chart p p
  marked = Q , fst e
  U : Chart x y → Type₀
  U = fst
  read : (A : Chart x y) → U A → x ≡ y
  read A = fst (snd A)

  Neg : Type₀ → Type₀
  Neg V = (v : V) → Σ[ u ∈ V ] u ≡ v

  Inverse : (A : Chart x y) (R : Chart y x) → Type ℓ
  Inverse A R = (a : U A) → fiber (read R) (sym (read A a))

  WithInverse : (x y : T) → Type (ℓ-max (ℓ-suc ℓ-zero) ℓ)
  WithInverse x y = Σ[ A ∈ Chart x y ] Σ[ R ∈ Chart y x ] Inverse A R
  WithUnit : (x : T) → Type (ℓ-max (ℓ-suc ℓ-zero) ℓ)
  WithUnit x = Σ[ A ∈ Chart x x ] fiber (read A) refl

  center : WithUnit p
  center = marked , o , snd e
  conjugation : WithInverse p p
  conjugation = marked , marked , (λ a → Imag.conjugate a , Imag.conjugation a)
  sign : Neg Q
  sign v = Imag.negative v , Imag.negation v

  Data : (x y : T) → Type (ℓ-max (ℓ-suc ℓ-zero) ℓ)
  Data x y = Σ[ l ∈ WithUnit x ] Σ[ r ∈ WithUnit y ]
    Σ[ a ∈ WithInverse x p ] Σ[ b ∈ WithInverse p y ]
    Σ[ d ∈ Chart x y ] Σ[ n ∈ Neg (U (fst a)) ] Neg (U d)

  model : Data p p
  model = center , center , conjugation , conjugation , marked , sign , sign

  private
    unique : isProp (Chart x y)
    unique (A , a) (B , b) = ΣPathP (refl , convert)
      ∙ ΣPathP (ua t , equivPathP (λ i v → fst b (ua-unglue t i v)))
      where
      t = compEquiv a (invEquiv b)
      convert : a ≡ compEquiv t b
      convert = equivEq (funExt λ s → sym (secEq b (fst a s)))

    unit-prop : isProp (WithUnit x)
    unit-prop = isPropΣ unique (λ a → isContr→isProp (equiv-proof (snd (snd a)) refl))

    inverse-prop : isProp (WithInverse x y)
    inverse-prop = isPropΣ unique (λ _ → isPropΣ unique (λ r → isPropΠ
      (λ _ → isContr→isProp (equiv-proof (snd (snd r)) _))))

    neg-prop : {V : Type₀} → isProp (Neg V)
    neg-prop = isPropΠ (λ v → isContr→isProp ((v , refl) ,
      λ { (u , h) i → h (~ i) , λ j → h (~ i ∨ j) }))

  abstract
    unique-data : isProp (Data x y)
    unique-data = isPropΣ unit-prop λ _ → isPropΣ unit-prop λ _ →
      isPropΣ inverse-prop λ _ → isPropΣ inverse-prop λ _ →
      isPropΣ unique λ _ → isPropΣ neg-prop λ _ → neg-prop

    choose : isConnected 2 T → (x y : T) → Data x y
    choose c x y = Tr.rec unique-data (λ a → Tr.rec unique-data
      (λ b → subst2 Data a b model) (fst (isConnectedPath 1 c p y)))
      (fst (isConnectedPath 1 c p x))

  mul : (A : Chart x y) (B : Chart y z) (C : Chart x z) → U A → U B → U C
  mul A B C a b = invEq (snd C) (read A a ∙ read B b)

  law : (A : Chart x y) (B : Chart y z) (C : Chart x z) (a : U A) (b : U B) →
    read C (mul A B C a b) ≡ read A a ∙ read B b
  law A B C a b = secEq (snd C) _

  -- This reassociation specializes definitionally to sym (L.associator ...).
  rebracket : (A : Chart x y) (B : Chart y z) (C : Chart z w)
    (D : Chart x z) (E : Chart y w) (F : Chart x w) (a : U A) (b : U B) (c : U C) →
      mul D C F (mul A B D a b) c ≡ mul A E F a (mul B C E b c)
  rebracket A B C D E F a b c = sym (cong (invEq (snd F))
    (cong (read A a ∙_) (law B C E b c)
      ∙ assoc (read A a) (read B b) (read C c)
      ∙ cong (_∙ read C c) (sym (law A B D a b))))
