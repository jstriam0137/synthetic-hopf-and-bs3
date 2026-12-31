{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspensionTracks where

-- An annihilation statement on a suspension gives uniqueness of
-- nullhomotopies, after precomposition and postcomposition. For maps
-- into loop spaces it gives uniqueness of arbitrary homotopies too.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; lCancel; cong-∙)
open import Cubical.Foundations.Path using (compPathlEquiv; compPathr-cancel; Square→compPath)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)

private
  variable X Y A B : Type₀

Null : {X A : Type₀} → (X → A) → Type₀
Null {X} {A} m = T.∥ Σ[ a ∈ A ] ((x : X) → m x ≡ a) ∥₁

Kills : {X Y A B : Type₀} → (Y → X) → (A → B) → Type₀
Kills {X} {A = A} q f = (h : Susp X → A) → Null (f ∘ h ∘ suspFun q)

Tracks : {X Y A B : Type₀} → (Y → X) → (A → B) → Type₀
Tracks {X} {Y} {A} q f = (u v : X → A) (p r : (x : X) → u x ≡ v x) →
  T.∥ ((y : Y) → cong f (p (q y)) ≡ cong f (r (q y))) ∥₁

Fixed : {X Y A B : Type₀} → (Y → X) → (A → B) → Type₀
Fixed {X} {Y} {A} q f = (a : A) (u : X → A) (p r : (x : X) → u x ≡ a) →
  T.∥ ((y : Y) → cong f (p (q y)) ≡ cong f (r (q y))) ∥₁

loop : (a : A) → (X → a ≡ a) → Susp X → A
loop a l north = a
loop a l south = a
loop a l (merid x i) = l x i

private
  abstract
    read : {a b : A} (p r : a ≡ b) → sym p ∙ r ≡ refl → p ≡ r
    read p r t = sym (retEq (compPathlEquiv (sym p)) p)
      ∙ cong (invEq (compPathlEquiv (sym p))) (lCancel p ∙ sym t)
      ∙ retEq (compPathlEquiv (sym p)) r

    cap : {a b : A} (p r : a ≡ b) (s : a ≡ a) →
      Square p r s refl → p ≡ r → s ≡ refl
    cap p r s h t = sym (compPathr-cancel (sym r) s)
      ∙ cong (_∙ sym r) (Square→compPath h ∙ sym (rUnit p) ∙ t)
      ∙ Cubical.Foundations.GroupoidLaws.rCancel r

abstract
  vanishes : {a : A} (l : X → a ≡ a) → isConnected 3 A → Null (loop a l) →
    T.∥ ((x : X) → l x ≡ refl) ∥₁
  vanishes {a = a} l c = T.rec T.squash₁ λ { (b , t) →
    Tr.rec T.squash₁ (λ p → T.∣ (λ x → cap (t north) (t south) (l x)
      (λ i → t (merid x i)) p) ∣₁)
      (fst (isConnectedPath 1 (isConnectedPath 2 c a b) (t north) (t south))) }

  contract : (q : Y → X) (f : A → B) → isConnected 3 B → Kills q f →
    (a : A) (l : X → a ≡ a) → T.∥ ((y : Y) → cong f (l (q y)) ≡ refl) ∥₁
  contract q f c kill a l = vanishes (λ y → cong f (l (q y))) c
    (subst Null (funExt (λ { north → refl ; south → refl ; (merid z i) → refl })) (kill (loop a l)))

  fixed : (q : Y → X) (f : A → B) → isConnected 3 B → Kills q f → Fixed q f
  fixed q f c kill a u p r = T.map (λ h y → read (cong f (p (q y))) (cong f (r (q y)))
    (sym (cong-∙ f (sym (p (q y))) (r (q y))) ∙ h y))
    (contract q f c kill a (λ x → sym (p x) ∙ r x))

open import Cubical.Foundations.Equiv.Properties using (congEquiv)

private
  change : {u v : A} (p : u ≡ v) → u ≡ u → v ≡ v
  change p r = sym p ∙ r ∙ p

  abstract
    unchange : (f : A → B) {u v : A} (p : u ≡ v) (r : u ≡ u) →
      cong f (change p r) ≡ refl → cong f r ≡ refl
    unchange f {u} p = J (λ v p → (r : u ≡ u) →
        cong f (change p r) ≡ refl → cong f r ≡ refl)
      (λ r t → cong (cong f) (rUnit r ∙ lUnit _) ∙ t) p

    opposite : {u v : A} {p : u ≡ u} {r : v ≡ v} (h : u ≡ v) →
      Square h h p r → p ≡ refl → r ≡ refl
    opposite h s e = sym (retEq (compPathlEquiv h) _)
      ∙ cong (invEq (compPathlEquiv h)) (sym (Square→compPath s)
        ∙ cong (_∙ h) e ∙ sym (lUnit h) ∙ rUnit h) ∙ retEq (compPathlEquiv h) _

  encode : {a : A} (z : a ≡ a) → z ≡ z → Path (a ≡ a) refl refl
  encode z r = change (lCancel z) (cong (sym z ∙_) r)

  abstract
    decode : {a : A} (d : A → B) (z : a ≡ a) (r : z ≡ z) →
      cong (cong d) (encode z r) ≡ refl → cong (cong d) r ≡ refl
    decode d z r h = let e = congEquiv {x = cong d z} {y = cong d z} (compPathlEquiv (sym (cong d z))) in
      sym (retEq e (cong (cong d) r))
      ∙ cong (invEq e)
        (opposite (cong-∙ d (sym z) z) (λ i → cong-∙ d (sym z) (r i))
          (unchange (cong d) (lCancel z) (cong (sym z ∙_) r) h))
      ∙ retEq e refl

-- Translations in a loop space reduce all components to the identity.
abstract
  moving : (q : Y → X) {a : A} (d : A → B) → isConnected 3 (d a ≡ d a) →
    Kills q (λ (r : a ≡ a) → cong d r) → Tracks q (λ (r : a ≡ a) → cong d r)
  moving q {a} d c k u v p r = T.map (λ h y → let x = q y in
    read (cong (cong d) (p x)) (cong (cong d) (r x))
      (sym (cong-∙ (cong d) (sym (p x)) (r x)) ∙ decode d (v x) _ (h y)))
    (contract q (cong d) c k refl (λ x → encode (v x) (sym (p x) ∙ r x)))
