{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡)
open import Cubical.Foundations.HLevels using (isProp→isSet)
open import Cubical.Data.Nat using (ℕ; suc; zero; module PlusBis)
import Cubical.Data.FinData.Base as F
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Ring.Base
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; lUnitₖ; rUnitₖ)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; 0ₕ)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.IteratedCoefficientSquare as Loop

module Product {n : ℕ} (X : F.Fin n → Pointed₀) where
  P : Pointed₀
  P = ((i : F.Fin n) → typ (X i)) , (λ i → pt (X i))
  projection : (i : F.Fin n) → P →∙ X i
  projection i .fst x = x i
  projection i .snd = refl

put : {n : ℕ} (X : F.Fin n → Pointed₀) (i : F.Fin n) → typ (X i) → typ (Product.P X)
put X F.zero a F.zero = a
put X F.zero a (F.suc j) = pt (X (F.suc j))
put X (F.suc i) a F.zero = pt (X F.zero)
put X (F.suc i) a (F.suc j) = put (λ k → X (F.suc k)) i a j

put-point : {n : ℕ} (X : F.Fin n → Pointed₀) (i j : F.Fin n) → put X i (pt (X i)) j ≡ pt (X j)
put-point X F.zero F.zero = refl
put-point X F.zero (F.suc j) = refl
put-point X (F.suc i) F.zero = refl
put-point X (F.suc i) (F.suc j) = put-point (λ k → X (F.suc k)) i j

axis : {n : ℕ} (X : F.Fin n → Pointed₀) (i : F.Fin n) → X i →∙ Product.P X
axis X i = put X i , funExt (put-point X i)

module Sum (Y : Type₀) (G : AbGroup ℓ-zero) (d : ℕ) where
  W : Pointed₀
  W = (Y → EM G d) , (λ _ → 0ₖ d)
  plus : typ W → typ W → typ W
  plus f g y = _+ₖ_ {G = G} {n = d} (f y) (g y)
  private
    left : (f : typ W) → plus (pt W) f ≡ f
    left f = funExt λ y → lUnitₖ d (f y)
    right : (f : typ W) → plus f (pt W) ≡ f
    right f = funExt λ y → rUnitₖ d (f y)
    homogeneous : isHomogeneous W
    homogeneous f i = ((y : Y) → isHomogeneousEM {G = G} d (f y) i .fst) , λ y → isHomogeneousEM d (f y) i .snd
  total : (n : ℕ) → (F.Fin n → typ W) → typ W
  total zero f = pt W
  total (suc n) f = plus (f F.zero) (total n (λ j → f (F.suc j)))
  zero-sum : (n : ℕ) (f : F.Fin n → typ W) → ((i : F.Fin n) → f i ≡ pt W) → total n f ≡ pt W
  zero-sum zero f e = refl
  zero-sum (suc n) f e = cong₂ plus (e F.zero) (zero-sum n _ (λ j → e (F.suc j))) ∙ left _
  unroll : {n : ℕ} (X : F.Fin n → Pointed₀) (c : (i : F.Fin n) → X i →∙ W)
    (i : F.Fin n) (a : typ (X i)) → total n (λ j → c j .fst (put X i a j)) ≡ c i .fst a
  unroll {suc n} X c F.zero a = cong (plus (c F.zero .fst a)) (zero-sum n _ (λ j → c (F.suc j) .snd)) ∙ right _
  unroll {suc n} X c (F.suc i) a = cong₂ plus (c F.zero .snd)
    (unroll (λ j → X (F.suc j)) (λ j → c (F.suc j)) i a) ∙ left _

  module From {n : ℕ} (X : F.Fin n → Pointed₀) (c : (i : F.Fin n) → X i →∙ W) where
    Φ : Product.P X →∙ W
    Φ .fst a = total n (λ i → c i .fst (a i))
    Φ .snd = zero-sum n _ (λ i → c i .snd)
    on-axis : (i : F.Fin n) → Φ ∘∙ axis X i ≡ c i
    on-axis i = →∙Homogeneous≡ homogeneous (funExt (unroll X c i))
    on-loop-axis : (k : ℕ) (i : F.Fin n) →
      Loop.lift-map k Φ ∘∙ Loop.lift-map k (axis X i) ≡ Loop.lift-map k (c i)
    on-loop-axis k i = sym (Loop.lift-map-comp k Φ (axis X i)) ∙ cong (Loop.lift-map k) (on-axis i)

  total-class : (n : ℕ) → (F.Fin n → coHom d G Y) → coHom d G Y
  total-class zero f = 0ₕ d
  total-class (suc n) f = AbGroupStr._+_ (coHomGr d G Y .snd) (f F.zero) (total-class n (λ i → f (F.suc i)))
  on-functions : (n : ℕ) (f : F.Fin n → typ W) → ST.∣ total n f ∣₂ ≡ total-class n (λ i → ST.∣ f i ∣₂)
  on-functions zero f = refl
  on-functions (suc n) f = cong (AbGroupStr._+_ (coHomGr d G Y .snd) ST.∣ f F.zero ∣₂) (on-functions n _)
  components : {n : ℕ} (X : F.Fin n → Pointed₀) (c : (i : F.Fin n) → X i →∙ W) (v : ST.∥ typ (Product.P X) ∥₂) →
    ST.map (From.Φ X c .fst) v ≡ total-class n (λ i → ST.map (c i .fst) (ST.map (Product.projection X i .fst) v))
  components {n} X c = ST.elim (λ _ → ST.isSetPathImplicit) λ f → on-functions n _

module At (Y : Type₀) (R : Ring ℓ-zero) (d n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → (p i PlusBis.+' q i) ≡ d)
  (basis : (i : F.Fin n) → Y → EM (Ring→AbGroup R) (q i)) where
  G = Ring→AbGroup R
  X : F.Fin n → Pointed₀
  X = λ i → EM∙ G (p i)
  module S = Sum Y G d
  private
    zero-change : {k l : ℕ} (a : k ≡ l) → subst (EM G) a (0ₖ k) ≡ 0ₖ l
    zero-change a = fromPathP (λ j → 0ₖ (a j))
  column : (i : F.Fin n) → X i →∙ S.W
  column i .fst a y = subst (EM G) (degree i) (Cup._⌣ₖ_ {G'' = R} {n = p i} {m = q i} a (basis i y))
  column i .snd = funExt λ y → cong (subst (EM G) (degree i)) (Cup.0ₖ-⌣ₖ {G'' = R} (p i) (q i) (basis i y)) ∙ zero-change (degree i)
  module Comparison = S.From X column
  Φ = Comparison.Φ
  π₀ = S.components X column
