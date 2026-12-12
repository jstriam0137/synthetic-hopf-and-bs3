{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.SectionPullback where

-- Homotopy pullback descent for dependent records and dependent functions.
-- Every commuting square includes its actual path; dependent fields use
-- PathP over that path, never a judgmental identification of the composites.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma

private
  variable
    ℓA ℓL ℓR ℓB ℓE ℓEL ℓER ℓEB ℓP : Level

Pullback : {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  → (L → B) → (R → B) → Type (ℓ-max ℓL (ℓ-max ℓR ℓB))
Pullback {L = L} {R = R} lb rb =
  Σ L (λ l → Σ R (λ r → lb l ≡ rb r))

pullbackMap : {A : Type ℓA} {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  {lb : L → B} {rb : R → B}
  (al : A → L) (ar : A → R)
  → ((a : A) → lb (al a) ≡ rb (ar a))
  → A → Pullback lb rb
pullbackMap {lb = lb} {rb = rb} al ar h a = al a , ar a , h a

IsPullback : {A : Type ℓA} {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  {lb : L → B} {rb : R → B}
  (al : A → L) (ar : A → R)
  → ((a : A) → lb (al a) ≡ rb (ar a))
  → Type (ℓ-max ℓA (ℓ-max ℓL (ℓ-max ℓR ℓB)))
IsPullback {lb = lb} {rb = rb} al ar h = isEquiv (pullbackMap {lb = lb} {rb = rb} al ar h)

pullbackSwapIso : {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  (lb : L → B) (rb : R → B)
  → Iso (Pullback lb rb) (Pullback rb lb)
Iso.fun (pullbackSwapIso lb rb) (l , r , p) = r , l , sym p
Iso.inv (pullbackSwapIso lb rb) (r , l , p) = l , r , sym p
Iso.sec (pullbackSwapIso lb rb) _ = refl
Iso.ret (pullbackSwapIso lb rb) _ = refl

-- If the two parallel vertical maps are equivalences, the square is a
-- pullback for any specified commuting path.
pullbackAlongEquivalences :
  {A : Type ℓA} {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  {lb : L → B} {rb : R → B}
  (al : A → L) (ar : A → R)
  (h : (a : A) → lb (al a) ≡ rb (ar a))
  → isEquiv al → isEquiv rb → IsPullback {lb = lb} {rb = rb} al ar h
pullbackAlongEquivalences {L = L} {R = R} {lb = lb} {rb = rb}
  al ar h ea eb =
  isEquiv[equivFunA≃B∘f]→isEquiv[f]
    (pullbackMap {lb = lb} {rb = rb} al ar h) projectionEquiv ea
  where
  reverseFiber : (l : L)
    → Iso (Σ R (λ r → lb l ≡ rb r)) (fiber rb (lb l))
  Iso.fun (reverseFiber l) (r , p) = r , sym p
  Iso.inv (reverseFiber l) (r , p) = r , sym p
  Iso.sec (reverseFiber l) _ = refl
  Iso.ret (reverseFiber l) _ = refl

  projectionEquiv : Pullback lb rb ≃ L
  projectionEquiv = Σ-contractSnd λ l →
    isOfHLevelRetractFromIso 0 (reverseFiber l) (eb .equiv-proof (lb l))

pullbackAlongOtherEquivalences :
  {A : Type ℓA} {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  {lb : L → B} {rb : R → B}
  (al : A → L) (ar : A → R)
  (h : (a : A) → lb (al a) ≡ rb (ar a))
  → isEquiv ar → isEquiv lb → IsPullback {lb = lb} {rb = rb} al ar h
pullbackAlongOtherEquivalences {lb = lb} {rb = rb} al ar h ea eb =
  snd (compEquiv
    (pullbackMap {lb = rb} {rb = lb} ar al (λ a → sym (h a)) ,
      pullbackAlongEquivalences {lb = rb} {rb = lb} ar al (λ a → sym (h a)) ea eb)
    (isoToEquiv (pullbackSwapIso rb lb)))

module TotalSquare
  {A : Type ℓA} {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  (al : A → L) (ar : A → R) (lb : L → B) (rb : R → B)
  (baseSquare : (a : A) → lb (al a) ≡ rb (ar a))
  (E : A → Type ℓE) (EL : L → Type ℓEL)
  (ER : R → Type ℓER) (EB : B → Type ℓEB)
  (el : (a : A) → E a → EL (al a))
  (er : (a : A) → E a → ER (ar a))
  (bl : (l : L) → EL l → EB (lb l))
  (br : (r : R) → ER r → EB (rb r))
  (square : (a : A) (x : E a)
    → PathP (λ i → EB (baseSquare a i))
        (bl (al a) (el a x)) (br (ar a) (er a x)))
  where

  MatchedData : Pullback lb rb → Type (ℓ-max ℓEL (ℓ-max ℓER ℓEB))
  MatchedData (l , r , p) =
    Σ (EL l) (λ x → Σ (ER r) (λ y →
      PathP (λ i → EB (p i)) (bl l x) (br r y)))

  totalLeft : Σ A E → Σ L EL
  totalLeft (a , x) = al a , el a x

  totalRight : Σ A E → Σ R ER
  totalRight (a , x) = ar a , er a x

  totalBottomLeft : Σ L EL → Σ B EB
  totalBottomLeft (l , x) = lb l , bl l x

  totalBottomRight : Σ R ER → Σ B EB
  totalBottomRight (r , y) = rb r , br r y

  totalSquare : (z : Σ A E)
    → totalBottomLeft (totalLeft z) ≡ totalBottomRight (totalRight z)
  totalSquare (a , x) i = baseSquare a i , square a x i

  fiberMatch : (a : A) → E a → MatchedData (pullbackMap {lb = lb} {rb = rb} al ar baseSquare a)
  fiberMatch a x = el a x , er a x , square a x

  unpackMatchIso : Iso (Σ (Pullback lb rb) MatchedData)
    (Pullback totalBottomLeft totalBottomRight)
  Iso.fun unpackMatchIso ((l , r , p) , x , y , m) =
    (l , x) , (r , y) , (λ i → p i , m i)
  Iso.inv unpackMatchIso ((l , x) , (r , y) , p) =
    (l , r , (λ i → p i .fst)) , x , y , (λ i → p i .snd)
  Iso.sec unpackMatchIso _ = refl
  Iso.ret unpackMatchIso _ = refl

  sectionTotalPullback : IsPullback {lb = lb} {rb = rb} al ar baseSquare
    → ((a : A) → isEquiv (fiberMatch a))
    → IsPullback {lb = totalBottomLeft} {rb = totalBottomRight} totalLeft totalRight totalSquare
  sectionTotalPullback pb fib = snd
    (compEquiv
      (Σ-cong-equiv (pullbackMap {lb = lb} {rb = rb} al ar baseSquare , pb)
        (λ a → fiberMatch a , fib a))
      (isoToEquiv unpackMatchIso))

module PointwiseSquare
  {P : Type ℓP}
  {A : P → Type ℓA} {L : P → Type ℓL}
  {R : P → Type ℓR} {B : P → Type ℓB}
  (al : (p : P) → A p → L p) (ar : (p : P) → A p → R p)
  (lb : (p : P) → L p → B p) (rb : (p : P) → R p → B p)
  where

  allLeft : ((p : P) → A p) → ((p : P) → L p)
  allLeft s p = al p (s p)

  allRight : ((p : P) → A p) → ((p : P) → R p)
  allRight s p = ar p (s p)

  allBottomLeft : ((p : P) → L p) → ((p : P) → B p)
  allBottomLeft s p = lb p (s p)

  allBottomRight : ((p : P) → R p) → ((p : P) → B p)
  allBottomRight s p = rb p (s p)

  pointwisePullbackIso :
    Iso (Pullback allBottomLeft allBottomRight)
      ((p : P) → Pullback (lb p) (rb p))
  Iso.fun pointwisePullbackIso (l , r , h) p =
    l p , r p , (λ i → h i p)
  Iso.inv pointwisePullbackIso s =
    (λ p → s p .fst) , (λ p → s p .snd .fst) ,
    (λ i p → s p .snd .snd i)
  Iso.sec pointwisePullbackIso _ = refl
  Iso.ret pointwisePullbackIso _ = refl

  sectionΠPullback :
    (h : (p : P) (a : A p) → lb p (al p a) ≡ rb p (ar p a))
    → ((p : P) → IsPullback {lb = lb p} {rb = rb p} (al p) (ar p) (h p))
    → IsPullback {lb = allBottomLeft} {rb = allBottomRight} allLeft allRight (λ s i p → h p (s p) i)
  sectionΠPullback h pb = snd
    (compEquiv
      (equivΠCod (λ p → pullbackMap {lb = lb p} {rb = rb p} (al p) (ar p) (h p) , pb p))
      (isoToEquiv (invIso pointwisePullbackIso)))

  -- A caller may retain a different explicitly coherent square.  The
  -- comparison of square paths is part of the theorem's input.
  sectionΠPullbackWithSquare :
    (h : (p : P) (a : A p) → lb p (al p a) ≡ rb p (ar p a))
    → ((p : P) → IsPullback {lb = lb p} {rb = rb p} (al p) (ar p) (h p))
    → (k : (s : (p : P) → A p)
      → allBottomLeft (allLeft s) ≡ allBottomRight (allRight s))
    → ((s : (p : P) → A p) (p : P)
      → h p (s p) ≡ (λ i → k s i p))
    → IsPullback {lb = allBottomLeft} {rb = allBottomRight} allLeft allRight k
  sectionΠPullbackWithSquare h pb k ok =
    subst isEquiv
      (funExt (λ s j → allLeft s , allRight s , (λ i p → ok s p j i)))
      (sectionΠPullback h pb)

