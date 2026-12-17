{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicSections where

-- A family of changes of coefficients may kill individual classes
-- without a single change killing all of them. Carry the witness
-- down to the fibre over each point.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Functions.Embedding
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.PropositionalTruncation as T
open import FibrewiseEmbedding using (sections; descend)
import SectionDescent as D

open import TorsionSections using (Loops)

Equalized : {I A : Type₀} {A' : I → Type₀} (d : (i : I) → A → A' i) (x y : A) → Type₀
Equalized {I} d x y = T.∥ Σ[ i ∈ I ] d i x ≡ d i y ∥₁

Kills : {I A B : Type₀} {A' : I → Type₀} (f : A → B) (d : (i : I) → A → A' i) → Type₀
Kills {I} {A} f d = (a b : A) → f a ≡ f b → Equalized d a b

private
  set-fibre : {A B : Type₀} (f : A → B)
    → ((a : A) → isEmbedding (cong {x = a} {y = a} f))
    → (y : B) → isSet (fiber f y)
  set-fibre f e y (a , p) z r = J (λ w t → (s : (a , p) ≡ w) → t ≡ s)
    (J (λ b q → isProp (Path (fiber f b) (a , q) (a , q)))
      (subst isProp (sym (PathP≡fibCong {w = a} {x = a} {f = f} refl))
        (isEmbedding→hasPropFibers (e a) refl)) p refl) r

  adjust : {A B : Type₀} (f : A → B) → Loops f → {b : B}
    → (u v : fiber f b) → fst u ≡ fst v → u ≡ v
  adjust f e {b} (x , p) (y , q) h =
    fst t ,p snd t
    where
    lifts : isEquiv (cong {x = x} {y = y} f)
    lifts = subst (λ z → isEquiv (cong {x = x} {y = z} f)) h (e x)
    t : fiber (cong f) (p ∙ sym q)
    t = fst (equiv-proof lifts _)

    _,p_ : (k : x ≡ y) → cong f k ≡ p ∙ sym q → Path (fiber f b) (x , p) (y , q)
    _,p_ k r i = k i , compPath→Square
      {p = cong f k} {q = refl} {r = p} {s = q}
      (cong (_∙ q) r ∙ sym (assoc p (sym q) q) ∙ cong (p ∙_) (lCancel q)) i
      where
      open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel)
      open import Cubical.Foundations.Path using (compPath→Square)

  reflect : {A B C : Type₀} (f : A → B) (r : B → C) → isEmbedding (r ∘ f)
    → (a : A) (b : B) (p : f a ≡ b) (u v : b ≡ b) → cong r u ≡ cong r v
    → Path (fiber f b) (a , p ∙ u) (a , p ∙ v) → u ≡ v
  reflect {A} {B} {C} f r e a b p = J (λ z t → (u v : z ≡ z) → cong r u ≡ cong r v
    → Path (fiber f z) (a , t ∙ u) (a , t ∙ v) → u ≡ v) at-base p
    where
    close : (u v : f a ≡ f a) → cong r u ≡ cong r v
      → Path (fiber f (f a)) (a , u) (a , v) → u ≡ v
    close u v eq h = rUnit u ∙ sym w ∙ cong (_∙ v) (cong (cong f) zero) ∙ sym (lUnit v)
      where
      open import Cubical.Foundations.GroupoidLaws using (cong-∙; rCancel; assoc)
      k = cong fst h
      w : cong f k ∙ v ≡ u ∙ refl
      w = Square→compPath (λ i → snd (h i))
      s : cong (r ∘ f) k ∙ cong r v ≡ refl ∙ cong r v
      s = sym (cong-∙ r _ v) ∙ cong (cong r) (w ∙ sym (rUnit u)) ∙ eq ∙ lUnit _
      cancel : (x y z : r (f a) ≡ r (f a)) → x ∙ z ≡ y ∙ z → x ≡ y
      cancel x y z d = rUnit x ∙ cong (x ∙_) (sym (rCancel z)) ∙ assoc x z (sym z)
        ∙ cong (_∙ sym z) d ∙ sym (assoc y z (sym z)) ∙ cong (y ∙_) (rCancel z) ∙ sym (rUnit y)
      zero : k ≡ refl
      zero = isoFunInjective (equivToIso (cong (r ∘ f) , e a a)) _ _ (cancel _ _ _ s)

    at-base : (u v : f a ≡ f a) → cong r u ≡ cong r v
      → Path (fiber f (f a)) (a , refl ∙ u) (a , refl ∙ v) → u ≡ v
    at-base u v eq h = close u v eq (cong (a ,_) (lUnit u) ∙ h ∙ cong (a ,_) (sym (lUnit v)))

module Over (n : ℕ) {X A : Type₀} (B : X → Type₀) (c : isConnected 3 X)
  (ax : isOfHLevel (suc (suc n)) A) (bx : (x : X) → isOfHLevel (suc (suc n)) (B x))
  (f : (x : X) → A → B x) (e : Loops (sections f))
  (I : Type₀) (A' : I → Type₀) (B' : I → X → Type₀)
  (f' : (i : I) (x : X) → A' i → B' i x) (e' : (i : I) → Loops (sections (f' i)))
  (d : (i : I) → A → A' i) (g : (i : I) (x : X) → B x → B' i x)
  (nat : (i : I) (x : X) (a : A) → f' i x (d i a) ≡ g i x (f x a))
  (ann : Kills (sections f) (λ i → d i ∘_)) where
  private
    s = sections f

    loops : (a : A) → isEquiv (sections {B = λ x → f x a ≡ f x a}
      (λ x → cong {x = a} {y = a} (f x)))
    loops a = isoToIsEquiv (compIso start (compIso middle end))
      where
      t : X → A
      t _ = a
      start : Iso (X → a ≡ a) (t ≡ t)
      start = iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)
      middle : Iso (t ≡ t) (s t ≡ s t)
      middle = equivToIso (cong s , e t)
      end : Iso (s t ≡ s t) ((x : X) → f x a ≡ f x a)
      end = iso funExt⁻ funExt (λ _ → refl) (λ _ → refl)

    local : (a : A) (x : X) → isEmbedding (cong {x = a} {y = a} (f x))
    local a = descend n {B = λ x → f x a ≡ f x a} c (ax a a)
      (λ x → bx x _ _) (λ x → cong (f x)) (isEquiv→isEmbedding (loops a))

    module At (a : A) where
      P : X → Type₀
      P x = fiber (f x) (f x a)
      sets : (x : X) → isSet (P x)
      sets x = set-fibre (f x) (λ b → local b x) _
      act : (x : X) (i : I) → P x → fiber (f' i x) (g i x (f x a))
      act x i (b , p) = d i b , nat i x b ∙ cong (g i x) p
      total : (i : I) → ((x : X) → P x) → fiber (sections (f' i)) (λ x → g i x (f x a))
      total i t = (λ x → d i (fst (t x))) , funExt λ x → snd (act x i (t x))
      equal : (u v : (x : X) → P x) → Equalized total u v
      equal u v = T.map (λ { (i , p) → i , adjust (sections (f' i)) (e' i) (total i u) (total i v) p })
        (ann (λ x → fst (u x)) (λ x → fst (v x))
          (funExt λ x → snd (u x) ∙ sym (snd (v x))))

      equal-here : (x : X) (u v : P x) → Equalized (act x) u v
      equal-here x u v = T.map (λ { (i , h) → i , (sym (cong (act x i) (D.at-point c P sets x u))
        ∙ cong (λ z → fst z x , funExt⁻ (snd z) x) h
        ∙ cong (act x i) (D.at-point c P sets x v)) })
        (equal (D.extend c P sets x u) (D.extend c P sets x v))

  abstract
    reduce : (x : X) (a : A) {C : I → Type₀} (r : (i : I) → B' i x → C i)
      → ((i : I) → isEmbedding (r i ∘ f' i x))
      → (u v : f x a ≡ f x a) → ((i : I) → cong (r i ∘ g i x) u ≡ cong (r i ∘ g i x) v)
      → Equalized (λ i → cong (g i x)) u v
    reduce x a r emb u v eq = T.map (λ { (i , p) → i ,
      reflect (f' i x) (r i) (emb i) (d i a) _ (nat i x a) _ _ (eq i) p })
      (At.equal-here a x (a , u) (a , v))
