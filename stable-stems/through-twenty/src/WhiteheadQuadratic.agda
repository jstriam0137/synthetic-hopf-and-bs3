{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiteheadQuadratic where

-- For a desuspended Whitehead square a family of operations on a
-- small sphere acts both by precomposition and by postcomposition.
-- The latter acts quadratically on the two Whitehead inputs.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module ReducedCupNull where
  -- Nullity after restriction to the product implies nullity on the
  -- smash, for arbitrary targets. Normalize a given contraction on
  -- the two axes by postcomposing it with loops at the endpoint.
  open import Cubical.Foundations.GroupoidLaws using (lCancel; lUnit; rUnit; assoc)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.Path using (compPathl-cancel)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Pushout.Base using (inl; inr; push)
  open import Cubical.HITs.SmashProduct.Base using (_⋀_; ⋀-fun≡)
  open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
  open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso; ⋀S; _⌣S_)

  private
    abstract
      square : {Z : Type₀} {u v z : Z} (p : u ≡ v) (q : v ≡ z) (r : u ≡ z) →
        p ∙ q ≡ r → PathP (λ i → p i ≡ z) r q
      square {z = z} p q r e = subst (λ t → PathP (λ i → p i ≡ z) t q) e
        (λ i → compPath-filler' p q (~ i))

  module At {A B : Pointed₀} {Z : Type₀} (f : A ⋀ B → Z) (z : Z)
    (h : (a : typ A) (b : typ B) → f (inr (a , b)) ≡ z) where
    private
      u = pt A
      v = pt B
      l : (a : typ A) → f (inl tt) ≡ f (inr (a , v))
      l a = cong f (push (inl a))
      r : (b : typ B) → f (inl tt) ≡ f (inr (u , b))
      r b = cong f (push (inr b))
      L : typ A → f (inl tt) ≡ z
      L a = l a ∙ h a v
      R : typ B → f (inl tt) ≡ z
      R b = r b ∙ h u b
      adjust : (a : typ A) (b : typ B) → f (inr (a , b)) ≡ z
      adjust a b = h a b ∙ (sym (L a) ∙ L u) ∙ (sym (R b) ∙ R v)

      abstract
        left : (a : typ A) → l a ∙ adjust a v ≡ L u
        left a = assoc (l a) (h a v) _
          ∙ cong (L a ∙_) (cong ((sym (L a) ∙ L u) ∙_) (lCancel (R v)) ∙ sym (rUnit _))
          ∙ compPathl-cancel (L a) (L u)

        right : (b : typ B) → r b ∙ adjust u b ≡ L u
        right b = assoc (r b) (h u b) _
          ∙ cong (R b ∙_) (cong (_∙ (sym (R b) ∙ R v)) (lCancel (L u)) ∙ sym (lUnit _))
          ∙ compPathl-cancel (R b) (R v)
          ∙ cong (_∙ h u v) (λ i → cong f (push (push tt (~ i))))

    abstract
      null : (x : A ⋀ B) → f x ≡ z
      null = ⋀-fun≡ {A = A} {B = B} f (λ _ → z) (L u)
        (λ { (a , b) → adjust a b }) (λ a → square (l a) _ _ (left a))
        (λ b → square (r b) _ _ (right b))

  abstract
    detect : (m n : ℕ) {Z : Type₀} (f : S₊ (m + n) → Z) (z : Z) →
      ((a : S₊ m) (b : S₊ n) → f (a ⌣S b) ≡ z) → (x : S₊ (m + n)) → f x ≡ z
    detect m n f z h x = cong f (sym (Iso.sec (SphereSmashIso m n) x))
      ∙ At.null {A = S₊∙ m} {B = S₊∙ n} (λ y → f (⋀S m n y)) z h
        (Iso.inv (SphereSmashIso m n) x)

open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_)
open import Cubical.HITs.Susp using (suspFun∙; suspFunComp)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import SuspensionSmash using (module On; even-swap)
open ReducedCupNull using (detect)
import SuspendedWhiteheadSquare as Square
import WhiteheadCommutes

module A = WhiteheadCommutes.At 17
open A public using (W)

module OnThree (x : S₊∙ 3 →∙ S₊∙ 3) where
  module X = On x
  pre = X.rise 33
  post = X.rise 15
  private
    q = X.rise 14
    module S = Square.At q
    v = X.rise 32
    u = v ∘∙ v
    module V = On q

    abstract
      smash : (a b : S₊ 18) → fst u (a ⌣S b) ≡ fst q a ⌣S fst q b
      smash a b = cong (fst v)
        (V.natural 17 a b ∙ even-swap 18 18 162 refl refl a (fst q b))
        ∙ V.natural 17 (fst q b) a ∙ even-swap 18 18 162 refl refl (fst q b) (fst q a)

  abstract
    quadratic : W ∘∙ (pre ∘∙ pre) ≡ const∙ _ _ → post ∘∙ W ≡ const∙ _ _
    quadratic z = S.reflect u smash
      (cong (W ∘∙_) (ΣPathP (suspFunComp (fst v) (fst v) , rUnit refl)) ∙ z)

  module Descent (g : S₊∙ 34 →∙ S₊∙ 16) (e : W ≡ On.rise g 2) where
    private
      module G = On g
      abstract
        interchange : (a : S₊ 3) (b : S₊ 34) → fst W (fst pre (a ⌣S b))
          ≡ fst post (fst W (a ⌣S b))
        interchange a b = cong (λ z → fst z (fst pre (a ⌣S b))) e
          ∙ cong (fst (G.rise 2)) (cong (fst pre) (even-swap 3 34 51 refl refl a b)
            ∙ X.natural 33 b a ∙ even-swap 34 3 51 refl refl b (fst x a))
          ∙ G.natural 2 (fst x a) b
          ∙ sym (cong (fst post) (cong (λ z → fst z (a ⌣S b)) e
            ∙ G.natural 2 a b ∙ even-swap 3 16 24 refl refl a (fst g b))
            ∙ X.natural 15 (fst g b) a ∙ even-swap 16 3 24 refl refl (fst g b) (fst x a))

    abstract
      linear : W ∘∙ (pre ∘∙ pre) ≡ const∙ _ _ → W ∘∙ pre ≡ const∙ _ _
      linear z = constantPointed≡ _ (funExt (detect 3 34 (fst (W ∘∙ pre)) (ptSn 19) λ a b →
        interchange a b ∙ cong (λ t → fst t (a ⌣S b)) (quadratic z)))
