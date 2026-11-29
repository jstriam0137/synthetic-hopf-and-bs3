{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.CapLabels where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Functions.Fibration using (totalEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (Unit; Unit*; tt; tt*; isSetUnit)
open import Cubical.Data.Empty using (⊥*)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Relation.Nullary using (Discrete; yes; no)

private
  variable
    ℓ ℓ' : Level

cap_label : (S : Type ℓ) → Type ℓ
cap_label S = S ⊎ Unit

compatible : {S : Type ℓ} → cap_label S → cap_label S → Type ℓ
compatible (inl s) (inl t) = s ≡ t
compatible (inl s) (inr tt) = Unit*
compatible (inr tt) y = Unit*

meets_cap : {S : Type ℓ} → cap_label S → cap_label S → cap_label S → Type ℓ
meets_cap (inr tt) (inr tt) (inr tt) = ⊥*
meets_cap (inr tt) (inr tt) (inl s) = Unit*
meets_cap (inr tt) (inl s) z = Unit*
meets_cap (inl s) y z = Unit*

keep : {S : Type ℓ} {V : Type ℓ'}
  → Discrete S → (V → cap_label S) → S → V → Bool
keep decide color s v with color v
... | inr tt = true
... | inl t with decide s t
... | yes _ = true
... | no _ = false

fits : {S : Type ℓ} → cap_label S → cap_label S → Type ℓ
fits p (inr tt) = Unit*
fits p (inl s) = p ≡ inl s

union : {S : Type ℓ} → cap_label S → cap_label S → cap_label S
union (inl s) y = inl s
union (inr tt) y = y

covers-left : {S : Type ℓ} (x y : cap_label S) → fits (union x y) x
covers-left (inl s) y = refl
covers-left (inr tt) y = tt*

covers-right : {S : Type ℓ} (x y : cap_label S)
  → compatible x y → fits (union x y) y
covers-right (inl s) (inl t) q = cong inl q
covers-right (inl s) (inr tt) q = tt*
covers-right (inr tt) (inl t) q = refl
covers-right (inr tt) (inr tt) q = tt*

fits-trans : {S : Type ℓ} (x y z : cap_label S)
  → fits x y → fits y z → fits x z
fits-trans x y (inl s) h k = subst (fits x) k h
fits-trans x y (inr tt) h k = tt*

covers : {S : Type ℓ} (p x y : cap_label S)
  → fits p x → fits p y → fits p (union x y)
covers p (inl s) y h k = h
covers p (inr tt) y h k = k

eq-root : {S : Type ℓ} (x : cap_label S)
  → fits (inr tt) x → x ≡ inr tt
eq-root (inl s) p = Empty.rec (Sum.⊎Path.inl≢inr s tt (sym p))
eq-root (inr tt) p = refl

same-side : {S : Type ℓ} (s t : S) → Path (cap_label S) (inl s) (inl t) → s ≡ t
same-side s t p = cong (λ { (inl u) → u ; (inr tt) → s }) p

choose : {S : Type ℓ} (x y z : cap_label S)
  → compatible x y → compatible x z → compatible y z → meets_cap x y z
  → Σ[ s ∈ S ] (fits (inl s) x × (fits (inl s) y × fits (inl s) z))
choose (inl s) (inl t) (inl r) h k w n = s , refl , cong inl h , cong inl k
choose (inl s) (inl t) (inr tt) h k w n = s , refl , cong inl h , tt*
choose (inl s) (inr tt) (inl r) h k w n = s , refl , tt* , cong inl k
choose (inl s) (inr tt) (inr tt) h k w n = s , refl , tt* , tt*
choose (inr tt) (inl t) (inl r) h k w n = t , tt* , refl , cong inl w
choose (inr tt) (inl t) (inr tt) h k w n = t , tt* , refl , tt*
choose (inr tt) (inr tt) (inl r) h k w n = r , tt* , tt* , refl
choose (inr tt) (inr tt) (inr tt) h k w n = Empty.rec* n

unique-side : {S : Type ℓ} (s t : S) (x y z : cap_label S)
  → meets_cap x y z
  → fits (inl s) x → fits (inl s) y → fits (inl s) z
  → fits (inl t) x → fits (inl t) y → fits (inl t) z → s ≡ t
unique-side s t (inl k) y z n sx sy sz tx ty tz = same-side s t (sx ∙ sym tx)
unique-side s t (inr tt) (inl k) z n sx sy sz tx ty tz = same-side s t (sy ∙ sym ty)
unique-side s t (inr tt) (inr tt) (inl k) n sx sy sz tx ty tz = same-side s t (sz ∙ sym tz)
unique-side s t (inr tt) (inr tt) (inr tt) n sx sy sz tx ty tz = Empty.rec* n

module Partition {S : Type ℓ} (set-S : isSet S) {A : Type ℓ'}
  (label : A → cap_label S) where

  label-set : isSet (cap_label S)
  label-set = Sum.isSet⊎ set-S isSetUnit

  zero : Type (ℓ-max ℓ ℓ')
  zero = fiber label (inr tt)

  disk : S → Type (ℓ-max ℓ ℓ')
  disk s = fiber label (inl s)

  erase : (s : S) → zero ⊎ disk s → A
  erase s (inl v) = v .fst
  erase s (inr v) = v .fst

  enter-partial : (s : S) (v : A) (x : cap_label S)
    → label v ≡ x → fits (inl s) x → zero ⊎ disk s
  enter-partial s v (inl t) p h = inr (v , p ∙ sym h)
  enter-partial s v (inr tt) p h = inl (v , p)

  enter : (s : S) (v : A) → fits (inl s) (label v) → zero ⊎ disk s
  enter s v h = enter-partial s v (label v) refl h

  erase-enter-partial : (s : S) (v : A) (x : cap_label S)
    (p : label v ≡ x) (h : fits (inl s) x) → erase s (enter-partial s v x p h) ≡ v
  erase-enter-partial s v (inl t) p h = refl
  erase-enter-partial s v (inr tt) p h = refl

  erase-enter : (s : S) (v : A) (h : fits (inl s) (label v))
    → erase s (enter s v h) ≡ v
  erase-enter s v h = erase-enter-partial s v (label v) refl h

  erase-injective : (s : S) (v w : zero ⊎ disk s) → erase s v ≡ erase s w → v ≡ w
  erase-injective s (inl (v , p)) (inl (w , q)) u =
    cong inl (Σ≡Prop (λ v → label-set (label v) (inr tt)) u)
  erase-injective s (inl (v , p)) (inr (w , q)) u =
    Empty.rec (Sum.⊎Path.inl≢inr s tt (sym (sym p ∙ cong label u ∙ q)))
  erase-injective s (inr (v , p)) (inl (w , q)) u =
    Empty.rec (Sum.⊎Path.inl≢inr s tt (sym p ∙ cong label u ∙ q))
  erase-injective s (inr (v , p)) (inr (w , q)) u =
    cong inr (Σ≡Prop (λ v → label-set (label v) (inl s)) u)

  private
    repartition : Iso (zero ⊎ Σ S disk) (Σ (cap_label S) (fiber label))
    Iso.fun repartition (inl v) = inr tt , v
    Iso.fun repartition (inr (s , v)) = inl s , v
    Iso.inv repartition (inl s , v) = inr (s , v)
    Iso.inv repartition (inr tt , v) = inl v
    Iso.sec repartition (inl s , v) = refl
    Iso.sec repartition (inr tt , v) = refl
    Iso.ret repartition (inl v) = refl
    Iso.ret repartition (inr (s , v)) = refl

  all-labels : (zero ⊎ Σ S disk) ≃ A
  all-labels = compEquiv (isoToEquiv repartition) (invEquiv (totalEquiv label))

  fit-erase : (s : S) (v : zero ⊎ disk s) → fits (inl s) (label (erase s v))
  fit-erase s (inl (v , p)) = subst (fits (inl s)) (sym p) tt*
  fit-erase s (inr (v , p)) = subst (fits (inl s)) (sym p) refl

  closed-labels : ∀ {ℓB} (s : S) (B : A → Type ℓB)
    (prop-B : (v : A) → isProp (B v))
    (spec : (v : A) → (fits (inl s) (label v) → B v) × (B v → fits (inl s) (label v)))
    → (zero ⊎ disk s) ≃ Σ A B
  closed-labels s B prop-B spec = isoToEquiv isom
    where
    isom : Iso (zero ⊎ disk s) (Σ A B)
    Iso.fun isom x = erase s x , spec (erase s x) .fst (fit-erase s x)
    Iso.inv isom (v , h) = enter s v (spec v .snd h)
    Iso.sec isom (v , h) = Σ≡Prop prop-B (erase-enter s v (spec v .snd h))
    Iso.ret isom x = erase-injective s _ _ (erase-enter s (erase s x)
      (spec (erase s x) .snd (spec (erase s x) .fst (fit-erase s x))))

keep-spec : {S : Type ℓ} {V : Type ℓ'} (decide : Discrete S)
  (color : V → cap_label S) (s : S) (v : V)
  → (fits (inl s) (color v) → keep decide color s v ≡ true)
    × (keep decide color s v ≡ true → fits (inl s) (color v))
keep-spec decide color s v with color v
... | inr tt = (λ _ → refl) , (λ _ → tt*)
... | inl t with decide s t
... | yes p = (λ _ → refl) , (λ _ → cong inl p)
... | no n = (λ h → Empty.rec (n (same-side s t h))) , (λ h → Empty.rec (false≢true h))

