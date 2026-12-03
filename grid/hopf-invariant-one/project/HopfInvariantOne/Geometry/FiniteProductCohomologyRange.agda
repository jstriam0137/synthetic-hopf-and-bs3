{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteProductCohomologyRange where

-- The finite product comparison is proved by finite induction from the
-- actual binary wedge-to-product comparison.  Its coordinates are actual
-- pointed restrictions, not an abstract vector-space dimension count.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Data.Fin.Properties using (Iso-FinSuc→-Fin→×)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupEquiv; makeIsGroupHom; idGroupEquiv)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRedGr; coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.ProductCohomologyRange
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (finite-product-connected)
import HopfInvariantOne.Geometry.ConnectedCohomology as CH

private
  variable
    ℓ ℓ' : Level

FiniteProduct∙ : {count : ℕ} → (Fin count → Pointed ℓ) → Pointed ℓ
FiniteProduct∙ A = ((j : _) → typ (A j)) , (λ j → pt (A j))

join-product : (n : ℕ) (A : Fin (suc n) → Pointed ℓ)
  → Product∙ (FiniteProduct∙ (λ j → A (fsuc j))) (A fzero) →∙ FiniteProduct∙ A
join-product n A .fst = Iso.inv (Iso-FinSuc→-Fin→× n)
join-product n A .snd = Iso.ret (Iso-FinSuc→-Fin→× n) (λ j → pt (A j))

coordinate-inclusion : {count : ℕ} (A : Fin count → Pointed ℓ)
  → (j : Fin count) → A j →∙ FiniteProduct∙ A
coordinate-inclusion {count = zero} A ()
coordinate-inclusion {count = suc n} A (zero , tt) =
  join-product n A ∘∙ right-inclusion (FiniteProduct∙ (λ j → A (fsuc j))) (A fzero)
coordinate-inclusion {count = suc (suc n)} A (suc j , p) =
  join-product (suc n) A ∘∙
    (left-inclusion (FiniteProduct∙ (λ j → A (fsuc j))) (A fzero)
      ∘∙ coordinate-inclusion (λ j → A (fsuc j)) (j , p))

coordinate-at-self : {count : ℕ} (A : Fin count → Pointed ℓ)
  (j : Fin count) (x : typ (A j))
  → coordinate-inclusion A j .fst x j ≡ x
coordinate-at-self {count = zero} A ()
coordinate-at-self {count = suc n} A (zero , tt) x = refl
coordinate-at-self {count = suc (suc n)} A (suc j , p) x =
  coordinate-at-self (λ j → A (fsuc j)) (j , p) x

coordinate-away : {count : ℕ} (A : Fin count → Pointed ℓ)
  (j l : Fin count) (different : j ≡ l → Empty.⊥) (x : typ (A j))
  → coordinate-inclusion A j .fst x l ≡ pt (A l)
coordinate-away {count = zero} A ()
coordinate-away {count = suc n} A (zero , tt) (zero , tt) different x = Empty.rec (different refl)
coordinate-away {count = suc (suc n)} A (zero , tt) (suc l , q) different x = refl
coordinate-away {count = suc (suc n)} A (suc j , p) (zero , tt) different x = refl
coordinate-away {count = suc (suc n)} A (suc j , p) (suc l , q) different x =
  coordinate-away (λ j → A (fsuc j)) (j , p) (l , q)
    (λ equal → different (cong fsuc equal)) x

private
  product-group-equivalence : {G H G' H' : AbGroup ℓ'}
    → AbGroupEquiv G H → AbGroupEquiv G' H'
    → AbGroupEquiv (dirProdAb G G') (dirProdAb H H')
  product-group-equivalence e f .fst = ≃-× (e .fst) (f .fst)
  product-group-equivalence e f .snd = makeIsGroupHom (λ x y → ΣPathP
    (IsGroupHom.pres· (e .snd) (x .fst) (y .fst) ,
     IsGroupHom.pres· (f .snd) (x .snd) (y .snd)))

  join-group : (n : ℕ) (H : Fin (suc n) → AbGroup ℓ')
    → AbGroupEquiv (dirProdAb (ΠAbGroup (λ j → H (fsuc j))) (H fzero)) (ΠAbGroup H)
  join-group n H .fst = isoToEquiv (invIso (Iso-FinSuc→-Fin→× n {A = λ j → H j .fst}))
  join-group n H .snd = makeIsGroupHom (λ x y → funExt (pres n H x y))
    where
    pres : (n : ℕ) (H : Fin (suc n) → AbGroup ℓ')
      (x y : ((j : Fin n) → H (fsuc j) .fst) × H fzero .fst)
      → (j : Fin (suc n))
      → Iso.inv (Iso-FinSuc→-Fin→× n {A = λ j → H j .fst}) (AbGroupStr._+_ (dirProdAb (ΠAbGroup (λ j → H (fsuc j))) (H fzero) .snd) x y) j
        ≡ AbGroupStr._+_ (H j .snd) (Iso.inv (Iso-FinSuc→-Fin→× n {A = λ j → H j .fst}) x j)
          (Iso.inv (Iso-FinSuc→-Fin→× n {A = λ j → H j .fst}) y j)
    pres zero H x y (zero , tt) = refl
    pres (suc n) H x y (zero , tt) = refl
    pres (suc n) H x y (suc j , p) = refl

module Comparison (G : AbGroup ℓ') (d k : ℕ)
  (bound : 2 + d ≤ suc k + suc k) where

  finite-cohomology-equivalence : (count : ℕ) (A : Fin count → Pointed ℓ)
    → ((j : Fin count) → isConnected (2 + k) (typ (A j)))
    → AbGroupEquiv (coHomRedGr d G (FiniteProduct∙ A))
      (ΠAbGroup (λ j → coHomRedGr d G (A j)))
  finite-cohomology-equivalence zero A connected .fst = isoToEquiv
    (iso (λ _ → λ ()) (λ _ → 0ₕ∙ d) (λ f → funExt λ ())
      (ST.elim (λ _ → ST.isSetPathImplicit)
        (λ h → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d)
          (funExt λ x → sym (h .snd) ∙ cong (h .fst) (funExt λ ()))))))
  finite-cohomology-equivalence zero A connected .snd = makeIsGroupHom (λ _ _ → funExt λ ())
  finite-cohomology-equivalence (suc n) A connected =
    compGroupEquiv J.cohomology-equivalence
      (compGroupEquiv B.equivalence
        (compGroupEquiv
          (product-group-equivalence
            (finite-cohomology-equivalence n (λ j → A (fsuc j)) (λ j → connected (fsuc j)))
            idGroupEquiv)
          (join-group n (λ j → coHomRedGr d G (A j)))))
    where
    module J = CH.Pullback G d (join-product n A)
      (isEquiv→isConnected _ (isoToIsEquiv (invIso (Iso-FinSuc→-Fin→× n))) (2 + d))
    module B = Binary G d (FiniteProduct∙ (λ j → A (fsuc j))) (A fzero) k k
      (finite-product-connected (2 + k) (λ j → typ (A (fsuc j))) (λ j → connected (fsuc j)))
      (connected fzero) bound

  representative-computation : (count : ℕ) (A : Fin count → Pointed ℓ)
    (connected : (j : Fin count) → isConnected (2 + k) (typ (A j)))
    (h : FiniteProduct∙ A →∙ EM∙ G d) (j : Fin count)
    → finite-cohomology-equivalence count A connected .fst .fst ST.∣ h ∣₂ j
      ≡ ST.∣ h ∘∙ coordinate-inclusion A j ∣₂
  representative-computation zero A connected h ()
  representative-computation (suc n) A connected h (zero , tt) =
    cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) refl)
  representative-computation (suc (suc n)) A connected h (suc j , p) =
    representative-computation (suc n) (λ j → A (fsuc j)) (λ j → connected (fsuc j))
      ((h ∘∙ join-product (suc n) A) ∘∙
        left-inclusion (FiniteProduct∙ (λ j → A (fsuc j))) (A fzero)) (j , p)
    ∙ cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) refl)

  coordinate-computation : (count : ℕ) (A : Fin count → Pointed ℓ)
    (connected : (j : Fin count) → isConnected (2 + k) (typ (A j)))
    (x : coHomRed d G (FiniteProduct∙ A)) (j : Fin count)
    → finite-cohomology-equivalence count A connected .fst .fst x j
      ≡ coHomFun∙ d (coordinate-inclusion A j) x
  coordinate-computation count A connected = ST.elim
    (λ _ → isSetΠ λ _ → ST.isSetPathImplicit)
    (representative-computation count A connected)
