{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesAdemOperation where

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as PT
open import StemSeven.JamesThirdCell using (Nonzero)

private
  module JamesAdemAxis where
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Data.Empty using (⊥; isProp⊥)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
    import Cubical.HITs.SetTruncation as ST
    open import StemSeven.JamesAdemObstruction
    open import StemSeven.JamesAdemPair using (Relation)
    open import StemSeven.JamesInteger using (G; u; axis)
    import StemSeven.JamesReading as J
    import StemSeven.JamesMixedCup as M
    import StemSeven.JamesBottomCollapse as C
    import StemSeven.JamesBottomCover as K
    import StemSeven.JamesPairing as X

    module Obstruct (d : Detector) (R : Relation) (tr : Truncated R) (s : OnStage R)
      (null : Test.Null d R) where
      open Detector d
      module L = Test.Low d R tr s null
      private
        conflict : (f : S₊∙ 11 →∙ J.Q.fib) →
          C.quote-bottom ∘∙ f ≡ K.spherical-cover →
          (Σ[ h ∈ M.Trivialization ] M.Extension h) → ⊥
        conflict f eq (h , ext) = PT.rec2 isProp⊥ (λ a p → detect λ w →
          cong ρ (sym (cong (λ g → g w) p)) ∙
          Test.null-susp d g c (same a) (X.coordinates w)) (L.agree h) (X.product h ext)
          where
          m = fst (fst ext)
          g : S₊ 11 → typ M.K
          g t = m (fst K.spherical-cover t)
          c = L.loop (L.project (fst f (ptSn 11)))
          same : L.Agreement h → (t : S₊ 11) → cong ρ (g t) ≡ c
          same a t = cong (cong ρ)
            (cong m (sym (cong (λ j → fst j t) eq)) ∙ snd ext (fst f t))
            ∙ L.factor h a (fst f t) ∙ cong L.loop (L.constant (fst f) t)
        no-lift : (x : fst G) → fst axis x ≡ u → ⊥
        no-lift = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → isProp⊥))) λ f q →
          PT.rec2 isProp⊥ (conflict f) (Iso.fun ST.PathIdTrunc₀Iso q) M.relative-mixed-map

      nonzero : Nonzero
      nonzero p = PT.rec isProp⊥ (λ { (v , q) → no-lift v q }) (C.L.Ker-B→fib⊂Im-A→B 9 u p)

private
  module JamesAdem where
    -- Universal relation criterion for the order-three boundary.
    -- Its hypotheses mention only Eilenberg–Mac Lane types, ordinary
    -- spherical products and the candidate operation, with no James spaces.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Empty using (⊥; isProp⊥)
    open import Cubical.Data.Sum.Base using (inl; inr; _⊎_)
    open import Cubical.HITs.Truncation using (∣_∣ₕ)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import StemSeven.JamesAdemObstruction public using (Detector)
    open import StemSeven.JamesAdemObstruction using (Truncated; OnStage; module Test)
    open import StemSeven.JamesAdemPair using (Relation; Connected; Spherical; module Extend)
    open JamesAdemAxis using (module Obstruct)
    import StemSeven.JamesQuadratic as Q
    import StemSeven.JamesReading as J
    import StemSeven.JamesMixedCup as M

    module Apply (d : Detector) (R : Relation) (tr : Truncated R) (conn : Connected R)
      (pair : PT.∥ Spherical R ∥₁) (positive : Test.Null d R)
      (negative : Test.Null d (λ x y → R x (-ₖ_ {n = 8} y))) where
      private
        S : Relation
        S x y = R x ((-ₖ_ {n = 8} y))
        T = (w : typ J.stage) → R (M.linear w) (Q.quadratic₂ w)
        top : typ J.stage → coHomK 8
        top w = ∣ fst J.collapse w ∣ₕ
        sub : (b c : typ J.stage → coHomK 8) (p : b ≡ c) →
          ((w : typ J.stage) → R (M.linear w) (b w)) → (w : typ J.stage) → R (M.linear w) (c w)
        sub b c p h = subst (λ k → (w : typ J.stage) → R (M.linear w) (k w)) p h
        pos-case : T → Q.quadratic₂ ≡ top → Nonzero
        pos-case h eq = Obstruct.nonzero d R tr
          (sub Q.quadratic₂ top eq h) positive
        neg-case : T → Q.quadratic₂ ≡ (λ w → (-ₖ_ {n = 8} (top w))) → Nonzero
        neg-case h eq = Obstruct.nonzero d S (λ x y → tr x ((-ₖ_ {n = 8} y)))
          (sub Q.quadratic₂ (λ w → -ₖ_ {n = 8} (top w)) eq h) negative
        either : (ST.∣ Q.quadratic₂ ∣₂ ≡ ST.∣ top ∣₂) ⊎
          (ST.∣ Q.quadratic₂ ∣₂ ≡ ST.∣ (λ w → (-ₖ_ {n = 8} (top w))) ∣₂) → T → Nonzero
        either (inl eq) h p = PT.rec isProp⊥ (λ r → pos-case h r p) (Iso.fun ST.PathIdTrunc₀Iso eq)
        either (inr eq) h p = PT.rec isProp⊥ (λ r → neg-case h r p) (Iso.fun ST.PathIdTrunc₀Iso eq)
      nonzero : Nonzero
      nonzero p = PT.rec isProp⊥ (λ s → PT.rec isProp⊥ (λ h → either Q.collapse-calibration h p)
        (Extend.section R conn s)) pair

-- Only the value of the primary operation on sums of spherical
-- classes and its universal consequence for a signed half-square enter.
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr; _⊎_)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import StemSeven.JamesAdemObstruction using (Detector; Truncated; module Test)
open import StemSeven.JamesAdemPair using (Relation; Connected; Spherical; u)
open import StemSeven.JamesAdemSquare using (pair-square)

private
  product : {X Y : Type₀} → isConnected 6 X → isConnected 6 Y → isConnected 6 (X × Y)
  product {X} {Y} (x , cx) (y , cy) = f x y ,
    Tr.elim (λ _ → isOfHLevelPath 6 (Tr.isOfHLevelTrunc 6) _ _) λ { (a , b) →
      cong₂ f (cx Tr.∣ a ∣ₕ) (cy Tr.∣ b ∣ₕ) }
    where
    f : Tr.∥ X ∥ 6 → Tr.∥ Y ∥ 6 → Tr.∥ X × Y ∥ 6
    f = Tr.rec (isOfHLevelΠ 6 (λ _ → Tr.isOfHLevelTrunc 6)) (λ a →
      Tr.rec (Tr.isOfHLevelTrunc 6) (λ b → Tr.∣ a , b ∣ₕ))

Half : coHomK 4 → coHomK 8 → Type₀
Half x y = x ⌣ₖ x ≡ y +ₖ y

OnPairs : {V : Type₀} → (coHomK 4 → V) → Type₀
OnPairs φ = (a b : S₊ 4) → φ (u a +ₖ u b) ≡ φ (0ₖ 4)

Consequence : {V : Type₀} → (coHomK 4 → V) → Detector → Type₀
Consequence φ d = (x : coHomK 4) (y : coHomK 8) → φ x ≡ φ (0ₖ 4) →
  (Half x y ⊎ Half x (-ₖ_ {n = 8} y)) → Test.red d x y ≡ Test.z d

module Use (V : Type₀) (conn : isConnected 7 V) (tr : isOfHLevel 10 V)
  (φ : coHomK 4 → V) (pair : PT.∥ OnPairs φ ∥₁) (d : Detector) (law : Consequence φ d) where
  private
    R : Relation
    R x y = (φ x ≡ φ (0ₖ 4)) × Half x y
    levelR : Truncated R
    levelR x y = isOfHLevel× 10 (isOfHLevelPath 10 tr _ _)
      (isOfHLevelPath 10 (Tr.isOfHLevelTrunc 10) _ _)
    connR : Connected R
    connR x y = product (isConnectedPath 6 conn _ _)
      (isConnectedSubtr 6 2 (isConnectedPath 8 (isConnectedKn 7) _ _))
    pairR : PT.∥ Spherical R ∥₁
    pairR = PT.map (λ p a b → p a b , pair-square a b) pair

  nonzero : Nonzero
  nonzero = JamesAdem.Apply.nonzero d R levelR connR pairR
    (λ x y p → law x y (fst p) (inl (snd p)))
    (λ x y p → law x y (fst p) (inr (snd p)))
