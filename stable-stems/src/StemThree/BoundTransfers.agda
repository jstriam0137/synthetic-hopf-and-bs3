{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.BoundTransfers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Bool-Fin2)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension)

fin-bound : (m : ℕ) → Bound m (Fin m)
fin-bound m l f = PT.∣ f , (λ i j p → p) ∣₁

equivalence-bound : {A B : Type₀} {m : ℕ} → A ≃ B → Bound m A → Bound m B
equivalence-bound e = surjection-bound (fst e) (isEquiv→isSurjection (snd e))

isomorphism-bound : {A B : Type₀} {m : ℕ} → Iso A B → Bound m A → Bound m B
isomorphism-bound e = equivalence-bound (isoToEquiv e)

bool-bound : Bound 2 Bool
bool-bound = isomorphism-bound (invIso Iso-Bool-Fin2) (fin-bound 2)

finite-cover-bound : {X : Type₀} {m : ℕ} (e : Fin m → X) →
  ((x : X) → PT.∥ Σ[ i ∈ Fin m ] e i ≡ x ∥₁) → Bound m X
finite-cover-bound e onto = surjection-bound e onto (fin-bound _)

image-precompose : {A B C : Type₀} {m : ℕ} (h : A → B) (e : C → A) →
  ImageBound m h → ImageBound m (h ∘ e)
image-precompose h e bounded l f = bounded l (e ∘ f)

image-two-candidates : {A B : Type₀} (h : A → B) (a b : B) →
  ((x : A) → PT.∥ (h x ≡ a) ⊎ (h x ≡ b) ∥₁) → ImageBound 2 h
image-two-candidates h a b alternatives = image-via h select cover (source-bound select bool-bound)
  where
  select : Bool → _
  select false = a
  select true = b
  cover : (x : _) → PT.∥ Σ[ i ∈ Bool ] select i ≡ h x ∥₁
  cover x = PT.map (λ { (inl p) → false , sym p ; (inr p) → true , sym p }) (alternatives x)

two-candidates-bound : {X : Type₀} (a b : X) →
  ((x : X) → PT.∥ (x ≡ a) ⊎ (x ≡ b) ∥₁) → Bound 2 X
two-candidates-bound {X} = image-two-candidates (idfun X)

group-equiv-bound : {G H : Group₀} {m : ℕ} → GroupEquiv G H → Bound m (fst G) → Bound m (fst H)
group-equiv-bound e = equivalence-bound (fst e)

group-surjection-bound : {G H : Group₀} {m : ℕ} (h : GroupHom G H) →
  isSurjective h → Bound m (fst G) → Bound m (fst H)
group-surjection-bound h = surjection-bound (fst h)

group-image-surjection : {G H : Group₀} {m : ℕ} (h : GroupHom G H) →
  isSurjective h → ImageBound m (fst h) → Bound m (fst H)
group-image-surjection h = image-surjection (fst h)

group-extension : {G Q : Group₀} {m n : ℕ} (q : GroupHom G Q) →
  ImageBound m (fst q) → Bound n (Ker q) → Bound (m · n) (fst G)
group-extension q image-q kernel = extension idGroupHom q image-q (source-bound fst kernel)
