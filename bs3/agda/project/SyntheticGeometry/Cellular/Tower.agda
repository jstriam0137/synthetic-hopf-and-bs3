{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.Tower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
open import Cubical.Data.Nat
open import Cubical.HITs.Pushout.Base
open import SyntheticGeometry.Cellular.Realization

private
  variable
    ℓ ℓT ℓU : Level

-- The height is an ordinary natural number in the same fibrant theory as
-- the realizations. No strict dimension sort or proof uniqueness is used.
mutual
  Presentation : (ℓ : Level) → ℕ → Type (ℓ-suc ℓ)
  Presentation ℓ zero = Type ℓ
  Presentation ℓ (suc n) = Σ[ K ∈ Presentation ℓ n ] Attachment (Realize K)

  Realize : {n : ℕ} → Presentation ℓ n → Type ℓ
  Realize {n = zero} X = X
  Realize {n = suc n} (K , D) = Stage.Realization D

-- A section at each successive stage retains its entire matching homotopy.
-- The recursive equivalence makes all those data equivalent to a map out
-- of the rankwise pushout realization.
mutual
  Sections : {n : ℕ} → Presentation ℓ n → Type ℓT → Type (ℓ-max ℓ ℓT)
  Sections {n = zero} X T = X → T
  Sections {n = suc n} (K , D) T =
    Σ[ s ∈ Sections K T ] Stage.Matching D (Iso.fun (section-Iso K) s)

  section-Iso : {n : ℕ} (K : Presentation ℓ n) {T : Type ℓT}
    → Iso (Sections K T) (Realize K → T)
  section-Iso {n = zero} X = idIso
  section-Iso {n = suc n} (K , D) =
    compIso (Σ-cong-iso-fst (section-Iso K)) (invIso (Stage.mapping-out-Iso D))

sections≃maps : {n : ℕ} (K : Presentation ℓ n) {T : Type ℓT}
  → Sections K T ≃ (Realize K → T)
sections≃maps K = isoToEquiv (section-Iso K)

decode : {n : ℕ} (K : Presentation ℓ n) {T : Type ℓT}
  → Sections K T → Realize K → T
decode K = Iso.fun (section-Iso K)

encode : {n : ℕ} (K : Presentation ℓ n) {T : Type ℓT}
  → (Realize K → T) → Sections K T
encode K = Iso.inv (section-Iso K)

decode-encode : {n : ℕ} (K : Presentation ℓ n) {T : Type ℓT}
  (f : Realize K → T) → decode K (encode K f) ≡ f
decode-encode K = Iso.sec (section-Iso K)

encode-decode : {n : ℕ} (K : Presentation ℓ n) {T : Type ℓT}
  (s : Sections K T) → encode K (decode K s) ≡ s
encode-decode K = Iso.ret (section-Iso K)

restriction : {n : ℕ} (K : Presentation ℓ n) (D : Attachment (Realize K))
  {T : Type ℓT} (s : Sections (K , D) T)
  → decode (K , D) s ∘ inl ≡ decode K (fst s)
restriction K D s = refl

postcompose : {n : ℕ} (K : Presentation ℓ n) {T : Type ℓT} {U : Type ℓU}
  → (T → U) → Sections K T → Sections K U
postcompose K h s = encode K (h ∘ decode K s)

decode-natural : {n : ℕ} (K : Presentation ℓ n) {T : Type ℓT} {U : Type ℓU}
  (h : T → U) (s : Sections K T)
  → decode K (postcompose K h s) ≡ h ∘ decode K s
decode-natural K h s = decode-encode K (h ∘ decode K s)

constant : {n : ℕ} (K : Presentation ℓ n) {T : Type ℓT} → T → Sections K T
constant K t = encode K (λ _ → t)

decode-constant : {n : ℕ} (K : Presentation ℓ n) {T : Type ℓT}
  (t : T) → decode K (constant K t) ≡ (λ _ → t)
decode-constant K t = decode-encode K (λ _ → t)

postcompose-identity : {n : ℕ} (K : Presentation ℓ n) {T : Type ℓT}
  (s : Sections K T) → postcompose K (idfun T) s ≡ s
postcompose-identity K s = encode-decode K s

postcompose-composition : ∀ {ℓV} {n : ℕ} (K : Presentation ℓ n)
  {T : Type ℓT} {U : Type ℓU} {V : Type ℓV}
  (f : T → U) (g : U → V) (s : Sections K T)
  → postcompose K g (postcompose K f s) ≡ postcompose K (g ∘ f) s
postcompose-composition K f g s =
  cong (λ h → encode K (g ∘ h)) (decode-natural K f s)

-- All coefficient products are available, without a loop-triviality or
-- H-space hypothesis on either coefficient type.
maps-product-Iso : {X : Type ℓ} {T : Type ℓT} {U : Type ℓU}
  → Iso (X → T × U) ((X → T) × (X → U))
Iso.fun maps-product-Iso f = (fst ∘ f) , (snd ∘ f)
Iso.inv maps-product-Iso (f , g) x = f x , g x
Iso.sec maps-product-Iso (f , g) = refl
Iso.ret maps-product-Iso f = refl

sections-product-Iso : {n : ℕ} (K : Presentation ℓ n)
  {T : Type ℓT} {U : Type ℓU}
  → Iso (Sections K (T × U)) (Sections K T × Sections K U)
sections-product-Iso K = compIso (section-Iso K)
  (compIso maps-product-Iso (prodIso (invIso (section-Iso K)) (invIso (section-Iso K))))

sections-product : {n : ℕ} (K : Presentation ℓ n)
  {T : Type ℓT} {U : Type ℓU}
  → Sections K (T × U) ≃ (Sections K T × Sections K U)
sections-product K = isoToEquiv (sections-product-Iso K)

product-first : {n : ℕ} (K : Presentation ℓ n)
  {T : Type ℓT} {U : Type ℓU} (s : Sections K (T × U))
  → fst (Iso.fun (sections-product-Iso K) s) ≡ postcompose K fst s
product-first K s = refl

product-second : {n : ℕ} (K : Presentation ℓ n)
  {T : Type ℓT} {U : Type ℓU} (s : Sections K (T × U))
  → snd (Iso.fun (sections-product-Iso K) s) ≡ postcompose K snd s
product-second K s = refl
