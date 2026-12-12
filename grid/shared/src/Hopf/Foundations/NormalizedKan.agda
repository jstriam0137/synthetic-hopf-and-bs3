{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedKan where

-- Chosen Kan fillers for complete normalized maps. They are evaluated
-- at each fixed input, so input precomposition preserves every filler
-- literally. This is ordinary relevant cubical composition.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)

private
  variable ℓX ℓS ℓT ℓB : Level

module Structure {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X → S) (constant : X → B) where

  Map = NormalizedMap unit constant

  fillMap : {φ : I} (tube : I → Partial φ Map) (bottom : Map [ φ ↦ tube i0 ]) →
    (k : I) → Map [ (φ ∨ ~ k) ↦ (λ { (φ = i1) → tube k 1=1
                                    ; (k = i0) → outS bottom }) ]
  fillMap {φ = φ} tube bottom k = inS
    ((λ s → hfill (λ i o → fst (tube i o) s) (inS (fst (outS bottom) s)) k) ,
     (λ x j → hfill
       (λ i → λ { (φ = i1) → snd (tube i 1=1) x j
                   ; (j = i0) → constant x })
       (inS (snd (outS bottom) x j)) k))

  compose : {φ : I} (tube : I → Partial φ Map) (bottom : Map [ φ ↦ tube i0 ]) →
    Map [ φ ↦ tube i1 ]
  compose tube bottom = inS (outS (fillMap tube bottom i1))

  concatenate : {a b c : Map} → a ≡ b → b ≡ c → a ≡ c
  concatenate {a = a} p q i = outS (compose {φ = i ∨ ~ i}
    (λ k → λ { (i = i0) → a ; (i = i1) → q k }) (inS (p i)))

  concatenateFill : {a b c : Map} (p : a ≡ b) (q : b ≡ c) →
    PathP (λ k → a ≡ q k) p (concatenate p q)
  concatenateFill {a = a} p q k i = outS (fillMap {φ = i ∨ ~ i}
    (λ j → λ { (i = i0) → a ; (i = i1) → q j }) (inS (p i)) k)

  concatenateSquare : {a b : Map} {p q r : a ≡ b} →
    p ≡ q → q ≡ r → p ≡ r
  concatenateSquare {a = a} {b = b} {p = p} α β j i = outS (compose
    {φ = j ∨ ~ j ∨ i ∨ ~ i}
    (λ k → λ { (j = i0) → p i ; (j = i1) → β k i
               ; (i = i0) → a ; (i = i1) → b })
    (inS (α j i)))

  concatenateSquareFill : {a b : Map} {p q r : a ≡ b}
    (α : p ≡ q) (β : q ≡ r) →
    PathP (λ k → p ≡ β k) α (concatenateSquare α β)
  concatenateSquareFill {a = a} {b = b} {p = p} α β k j i = outS (fillMap
    {φ = j ∨ ~ j ∨ i ∨ ~ i}
    (λ l → λ { (j = i0) → p i ; (j = i1) → β l i
               ; (i = i0) → a ; (i = i1) → b })
    (inS (α j i)) k)

  leftUnitFill : {a b : Map} (p : a ≡ b) → I → I → I → Map
  leftUnitFill {a = a} p j k i = outS (fillMap
    {φ = i ∨ ~ i ∨ ~ k}
    (λ l → λ { (i = i0) → a
               ; (i = i1) → p (~ k ∨ l)
               ; (k = i0) → p i })
    (inS (p (~ k ∧ i))) j)

  leftUnit : {a b : Map} (p : a ≡ b) → p ≡ concatenate refl p
  leftUnit p j i = leftUnitFill p i1 j i

  fillersPath : {φ : I} (tube : I → Partial φ Map)
    (bottom : Map [ φ ↦ tube i0 ])
    (first second : (k : I) → Map [ (φ ∨ ~ k) ↦
      (λ { (φ = i1) → tube k 1=1 ; (k = i0) → outS bottom }) ]) →
    Path (I → Map) (λ k → outS (first k)) (λ k → outS (second k))
  fillersPath {φ = φ} tube bottom first second j k =
    outS (fillMap {φ = φ ∨ j ∨ ~ j}
      (λ l → λ { (φ = i1) → tube l 1=1
                 ; (j = i0) → outS (first l)
                 ; (j = i1) → outS (second l) }) (inS (outS bottom)) k)

  abstract
    concatenateSquareAgrees : {a b : Map} {p q r : a ≡ b}
      (α : p ≡ q) (β : q ≡ r) → α ∙ β ≡ concatenateSquare α β
    concatenateSquareAgrees α β = cong fst (compPath-unique refl α β
      (α ∙ β , compPath-filler α β)
      (concatenateSquare α β , concatenateSquareFill α β))

  abstract
    concatenateAgrees : {a b c : Map} (p : a ≡ b) (q : b ≡ c) →
      p ∙ q ≡ concatenate p q
    concatenateAgrees p q = cong fst (compPath-unique refl p q
      (p ∙ q , compPath-filler p q) (concatenate p q , concatenateFill p q))

module Precompose {X : Type ℓX} {S : Type ℓS} {T : Type ℓT} {B : Type ℓB}
  (unit : X → S) (pre : S → T) (constant : X → B) where

  module Before = Structure (λ x → pre (unit x)) constant
  module After = Structure unit constant

  map : Before.Map → After.Map
  map = strictPrecomposeNormalized unit pre constant

  fillNatural : {φ : I} (tube : I → Partial φ Before.Map)
    (bottom : Before.Map [ φ ↦ tube i0 ]) (k : I) →
    map (outS (Before.fillMap tube bottom k))
    ≡ outS (After.fillMap (λ i o → map (tube i o)) (inS (map (outS bottom))) k)
  fillNatural tube bottom k = refl

  concatenateNatural : {a b c : Before.Map} (p : a ≡ b) (q : b ≡ c) →
    cong map (Before.concatenate p q)
      ≡ After.concatenate (cong map p) (cong map q)
  concatenateNatural p q = refl
