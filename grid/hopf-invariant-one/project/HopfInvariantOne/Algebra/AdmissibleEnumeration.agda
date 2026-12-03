{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.AdmissibleEnumeration where

-- A specified, untruncated finite ordering of every homogeneous word
-- index: we filter a genuinely finite enumeration of bounded literal lists.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (≤→≤ᵗ)
open import Cubical.Data.List using ([]; _∷_; length; ¬nil≡cons; cons-inj₁; cons-inj₂)
open import Cubical.Data.Fin as Bounded using ()
import Cubical.Data.SumFin as SumFin
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinOrd; isFinOrdFin; isFinOrdUnit)
open import Cubical.Data.FinSet.Constructors using (isFinOrd⊎; isFinOrd×; isFinOrdΣ)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Relation.Nullary.DecidablePropositions using (DecProp→isFinOrd)
open import HopfInvariantOne.Algebra.AdmissibleWords
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord; Redex; remove-zero; replace-pair; under; scan)

Codes : ℕ → ℕ → Type
Codes d zero = Unit
Codes d (suc k) = Unit ⊎ (Bounded.Fin (suc d) × Codes d k)

finite-codes : ∀ d k → isFinOrd (Codes d k)
finite-codes d zero = isFinOrdUnit
finite-codes d (suc k) = isFinOrd⊎ Unit isFinOrdUnit _
  (isFinOrd× (Bounded.Fin (suc d)) (EquivPresIsFinOrd (SumFin.SumFin≃Fin (suc d)) isFinOrdFin)
    (Codes d k) (finite-codes d k))

read-code : ∀ d k → Codes d k → Word
read-code d zero _ = []
read-code d (suc k) (inl _) = []
read-code d (suc k) (inr (a , xs)) = a .fst ∷ read-code d k xs

code-injective : ∀ d k (s t : Codes d k) → read-code d k s ≡ read-code d k t → s ≡ t
code-injective d zero s t p = isPropUnit s t
code-injective d (suc k) (inl u) (inl v) p = cong inl (isPropUnit u v)
code-injective d (suc k) (inl u) (inr v) p = Empty.rec (¬nil≡cons p)
code-injective d (suc k) (inr u) (inl v) p = Empty.rec (¬nil≡cons (sym p))
code-injective d (suc k) (inr (a , xs)) (inr (b , ys)) p i = inr
  (Bounded.toℕ-injective {k = suc d} {fj = a} {fk = b} (cons-inj₁ p) i ,
   code-injective d k xs ys (cons-inj₂ p) i)

length-bounded : ∀ w → Admissible w → length w ≤ degree w
length-bounded [] h = ≤-refl
length-bounded (a ∷ w) h = ≤-+-≤ {m = 1} (h .fst) (length-bounded w (h .snd .snd))

write-code : ∀ d k w → length w ≤ k → degree w ≤ d
  → Σ[ c ∈ Codes d k ] read-code d k c ≡ w
write-code d zero [] len gd = tt , refl
write-code d (suc k) [] len gd = inl tt , refl
write-code d zero (a ∷ w) len gd = Empty.rec (¬-<-zero len)
write-code d (suc k) (a ∷ w) len gd =
  let hd = ≤-trans (≤SumLeft {n = a} {k = degree w}) gd
      tl = write-code d k w (pred-≤-pred len) (≤-trans ≤SumRight gd)
  in inr ((a , ≤→≤ᵗ {n = a} {m = d} hd) , tl .fst) , cong (a ∷_) (tl .snd)

redex-excluded : ∀ {w} → Redex w → Admissible w → ⊥
redex-excluded (remove-zero w) good = ¬-<-zero (good .fst)
redex-excluded (replace-pair a b w bad) good = <-asym bad (good .snd .fst)
redex-excluded (under a r) good = redex-excluded r (good .snd .snd)

dec-admissible : ∀ w → Dec (Admissible w)
dec-admissible w with scan w
... | inl h = yes h
... | inr r = no (redex-excluded r)

module InDegree (d : ℕ) where
  Valid : Word → Type
  Valid w = Admissible w × (degree w ≡ d)

  valid-prop : ∀ w → isProp (Valid w)
  valid-prop w = isProp× (admissible-prop w) (isSetℕ _ _)

  dec-valid : ∀ w → Dec (Valid w)
  dec-valid w with dec-admissible w | discreteℕ (degree w) d
  ... | yes h | yes p = yes (h , p)
  ... | no bad | _ = no (λ s → bad (s .fst))
  ... | yes _ | no bad = no (λ s → bad (s .snd))

  Index = Σ[ c ∈ Codes d d ] Valid (read-code d d c)

  finite-index : isFinOrd Index
  finite-index = isFinOrdΣ _ (finite-codes d d) _ (λ c → DecProp→isFinOrd
    ((Valid (read-code d d c) , valid-prop (read-code d d c)) , dec-valid (read-code d d c)))

  decode : Index → BasisWord d
  decode (c , h) = read-code d d c , h

  represent : (t : BasisWord d) → Σ[ c ∈ Codes d d ] read-code d d c ≡ t .fst
  represent (w , h , e) = write-code d d w (subst (length w ≤_) e (length-bounded w h))
    (≤-reflexive e)

  encode : BasisWord d → Index
  encode t = represent t .fst , subst Valid (sym (represent t .snd)) (t .snd)

  code-iso : Iso Index (BasisWord d)
  Iso.fun code-iso = decode
  Iso.inv code-iso = encode
  Iso.sec code-iso t = Σ≡Prop valid-prop (represent t .snd)
  Iso.ret code-iso (c , h) = Σ≡Prop (λ j → valid-prop (read-code d d j))
    (code-injective d d _ c (represent (decode (c , h)) .snd))

  enumeration : isFinOrd (BasisWord d)
  enumeration = EquivPresIsFinOrd (isoToEquiv code-iso) finite-index

  -- Explicit finite ordinals also for either excess threshold in a given
  -- degree, via the actual decidable order on the literal words.
  strict-enumeration : ∀ n → isFinOrd (Σ[ t ∈ BasisWord d ] excess (t .fst) < n)
  strict-enumeration n = isFinOrdΣ _ enumeration _ (λ t → DecProp→isFinOrd
    (((excess (t .fst) < n) , isProp≤) , <Dec (excess (t .fst)) n))

  limited-enumeration : ∀ n → isFinOrd (Σ[ t ∈ BasisWord d ] excess (t .fst) ≤ n)
  limited-enumeration n = isFinOrdΣ _ enumeration _ (λ t → DecProp→isFinOrd
    (((excess (t .fst) ≤ n) , isProp≤) , ≤Dec (excess (t .fst)) n))
