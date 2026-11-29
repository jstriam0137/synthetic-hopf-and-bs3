{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Polar.PlaneDoubleCofiber where

-- The literal triple-join plane is the cofiber of the degree-two circle
-- map.  The degree is computed on all four edges of its actual cover;
-- no truncation of the plane to a groupoid is used.
open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not; notnot; isSetBool; _≟_)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Relation.Nullary
import Cubical.HITs.Join as J
import Cubical.HITs.Pushout as P
import Cubical.HITs.Susp as S
import Cubical.HITs.S1 as C
import Cubical.HITs.PropositionalTruncation as PT
open import SyntheticGeometry.BS3.ProjectivePlane
open import SyntheticGeometry.BS3.Polar.PlaneCofiber
open import SyntheticGeometry.SigmaConstructions using (module SigmaJoin)
import SyntheticGeometry.BS3.CircleDoubleCover as Double

private
  decide : (T : TwoPointSets) → Discrete (T .fst)
  decide T = PT.rec
    (isPropΠ2 (λ a b → isPropDec (carrier-set T a b)))
    (λ e → EquivPresDiscrete (invEquiv e) _≟_) (T .snd)

  bit : ∀ {ℓ} {A : Type ℓ} → Dec A → Bool
  bit (yes _) = true
  bit (no _) = false

  label : (T : TwoPointSets) → T .fst → T .fst → Bool
  label T a b = bit (decide T a b)

  origin-label : (a b : Bool) → label two-point-origin a b ≡ bit (a ≟ b)
  origin-label a b = cong bit
    (isPropDec (isSetBool a b) (decide two-point-origin a b) (a ≟ b))

  module Pairs = Product (λ (T : TwoPointSets) → T .fst)
  module Flat = SigmaJoin {B = TwoPointSets}
    (λ T → T .fst) (λ T → T .fst)

  edge-label : Flat.pairs → Bool
  edge-label (T , a , b) = label T a b

  true-label : (b : Bool) → edge-label (Pairs.marked-product .fst b) ≡ b
  true-label false = origin-label true false
  true-label true = origin-label true true

  edge-equivalence : Flat.pairs ≃ Bool
  edge-equivalence = edge-label , rCancelIsEquiv edge-label (Pairs.marked-product .fst)
    (subst isEquiv (sym (funExt true-label)) (idEquiv Bool .snd))
    (Pairs.marked-product .snd)

  SuspPushout = P.Pushout {A = Bool} {B = Unit} {C = Unit} (λ _ → tt) (λ _ → tt)
  suspension-iso : Iso SuspPushout (S.Susp Bool)
  Iso.fun suspension-iso (P.inl _) = S.north
  Iso.fun suspension-iso (P.inr _) = S.south
  Iso.fun suspension-iso (P.push b i) = S.merid b i
  Iso.inv suspension-iso S.north = P.inl tt
  Iso.inv suspension-iso S.south = P.inr tt
  Iso.inv suspension-iso (S.merid b i) = P.push b i
  Iso.sec suspension-iso S.north = refl
  Iso.sec suspension-iso S.south = refl
  Iso.sec suspension-iso (S.merid _ _) = refl
  Iso.ret suspension-iso (P.inl _) = refl
  Iso.ret suspension-iso (P.inr _) = refl
  Iso.ret suspension-iso (P.push _ _) = refl

  collapsed : P.Pushout Flat.left Flat.right ≃ S.Susp Bool
  collapsed = compEquiv
    (P.pushoutEquiv Flat.left Flat.right (λ _ → tt) (λ _ → tt)
      edge-equivalence (isContr→≃Unit marked-contractible)
      (isContr→≃Unit marked-contractible) refl refl)
    (isoToEquiv suspension-iso)

  collapse : P.Pushout Flat.left Flat.right → S.Susp Bool
  collapse (P.inl _) = S.north
  collapse (P.inr _) = S.south
  collapse (P.push e i) = S.merid (edge-label e) i

  collapse-computes : (x : P.Pushout Flat.left Flat.right)
    → collapsed .fst x ≡ collapse x
  collapse-computes (P.inl _) = refl
  collapse-computes (P.inr _) = refl
  collapse-computes (P.push e i) j =
    (cong-∙∙ (Iso.fun suspension-iso) refl (P.push (edge-label e)) refl
      ∙ doubleCompPath-elim refl (S.merid (edge-label e)) refl
      ∙ cong (_∙ refl) (sym (lUnit (S.merid (edge-label e))))
      ∙ sym (rUnit (S.merid (edge-label e)))) j i

  collapse-equivalence : P.Pushout Flat.left Flat.right ≃ S.Susp Bool
  collapse-equivalence = collapse , subst isEquiv (funExt collapse-computes) (collapsed .snd)

  read : S.Susp Bool → C.S¹
  read = S.SuspBool→S¹ ∘ S.suspFun not

  read-equiv : S.Susp Bool ≃ C.S¹
  read-equiv = compEquiv (isoToEquiv (S.congSuspIso (iso not not notnot notnot)))
    (invEquiv S.S¹≃SuspBool)

line-circle : Line ≃ C.S¹
line-circle = compEquiv Flat.sigma-join-pushout (compEquiv collapse-equivalence read-equiv)

square-circle : C.S¹ ≃ Square two-point-origin
square-circle = compEquiv S.S¹≃SuspBool S.Susp≃joinBool

private
  project : Square two-point-origin → C.S¹
  project = line-circle .fst ∘ cover

  edge : (a b : Bool) → cong project (J.push a b)
    ≡ cong read (S.merid (bit (a ≟ b)))
  edge a b = cong (λ c → cong read (S.merid c)) (origin-label a b)

  first : cong project (sym (J.push false true) ∙ J.push false false) ≡ C.loop
  first = cong-∙ project (sym (J.push false true)) (J.push false false)
    ∙ cong₂ _∙_ (cong sym (edge false true)) (edge false false)
    ∙ sym (lUnit C.loop)

  second : cong project (sym (J.push true true) ∙ J.push true false) ≡ sym C.loop
  second = cong-∙ project (sym (J.push true true)) (J.push true false)
    ∙ cong₂ _∙_ (cong sym (edge true true)) (edge true false)
    ∙ sym (rUnit (sym C.loop))

  square-generator : cong (project ∘ square-circle .fst) C.loop ≡ C.loop ∙ C.loop
  square-generator = cong (cong project)
      (cong-∙ (S.Susp≃joinBool .fst) (S.merid false) (sym (S.merid true)))
    ∙ cong-∙ project (sym (J.push false true) ∙ J.push false false)
      (sym (sym (J.push true true) ∙ J.push true false))
    ∙ cong₂ _∙_ first (cong sym second)

winds-twice : (z : C.S¹) → line-circle .fst (cover (square-circle .fst z)) ≡ Double.double z
winds-twice C.base = refl
winds-twice (C.loop i) j = square-generator j i

DoubleCone : Type₀
DoubleCone = P.Pushout Double.double (λ _ → tt)

cone-comparison : DoubleCone ≃ PlaneCone
cone-comparison = P.pushoutEquiv Double.double (λ _ → tt) cover (λ _ → tt)
  square-circle (invEquiv line-circle) (idEquiv Unit)
  (funExt (λ z → cong (invEq line-circle) (sym (winds-twice z))
    ∙ retEq line-circle (cover (square-circle .fst z)))) refl

plane-double-cofiber : Plane ≃ DoubleCone
plane-double-cofiber = compEquiv plane-as-cone (invEquiv cone-comparison)
