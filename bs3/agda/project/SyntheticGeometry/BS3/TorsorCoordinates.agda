{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.TorsorCoordinates where

-- Native counterpart of the original labelled-operation torsor universe.
-- Associated coordinate families are types in that universe, so their
-- transport supplies all path coherences without a separate action axiom.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.SIP
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
open import Cubical.Functions.FunExtEquiv using (funExt₂Equiv)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Trunc
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Properties using (·GroupAutomorphismR)

private
  variable
    ℓ ℓ' ℓ'' : Level

module Torsors (G : Group ℓ) where
  open GroupStr (snd G)

  Carrier : Type ℓ
  Carrier = fst G

  LabelledCarrier : Type (ℓ-suc ℓ)
  LabelledCarrier = Σ[ X ∈ Type ℓ ] (Carrier → X → X)

  regular : LabelledCarrier
  regular = Carrier , _·_

  Torsor : Type (ℓ-suc ℓ)
  Torsor = Σ[ X ∈ LabelledCarrier ] PT.∥ regular ≡ X ∥₁

  origin : Torsor
  origin = regular , PT.∣ refl ∣₁

  Torsor∙ : Pointed (ℓ-suc ℓ)
  Torsor∙ = Torsor , origin

  carrier : Torsor → Type ℓ
  carrier T = fst (fst T)

  operation : (T : Torsor) → Carrier → carrier T → carrier T
  operation T = snd (fst T)

  carrier-set : (T : Torsor) → isSet (carrier T)
  carrier-set T = PT.rec isPropIsSet
    (λ p → subst isSet (cong fst p) is-set) (snd T)

  Coordinates : {A : Type ℓ'} → (Carrier → A → A) → Torsor → Type (ℓ-max ℓ ℓ')
  Coordinates act T = Σ[ f ∈ (carrier T → _) ]
    ((g : Carrier) (x : carrier T) → f (operation T g x) ≡ act g (f x))

  evaluate : {A : Type ℓ'} {act : Carrier → A → A} → Coordinates act origin → A
  evaluate f = fst f 1g

  module CoordinatesEquivalence {A : Type ℓ'} (setA : isSet A)
    (act : Carrier → A → A) (unit : (x : A) → act 1g x ≡ x)
    (mul : (g h : Carrier) (x : A) → act (g · h) x ≡ act g (act h x)) where

    coordinate-equiv : Coordinates act origin ≃ A
    coordinate-equiv = isoToEquiv (iso (evaluate {act = act})
      (λ x → (λ g → act g x) , (λ g h → mul g h x)) unit
      (λ f → Σ≡Prop (λ k → isPropΠ2 (λ g h → setA _ _))
        (funExt (λ g → sym (snd f g 1g) ∙ cong (fst f) (·IdR g)))))

  map-coordinates : {A : Type ℓ'} {B : Type ℓ''}
    {actA : Carrier → A → A} {actB : Carrier → B → B}
    (q : A → B) (equivariant : (g : Carrier) (x : A) → q (actA g x) ≡ actB g (q x))
    (T : Torsor) → Coordinates actA T → Coordinates actB T
  map-coordinates q equivariant T f = q ∘ fst f ,
    (λ g x → cong q (snd f g x) ∙ equivariant g (fst f x))

  module CoordinateFibers {A : Type ℓ'} {B : Type ℓ''}
    (setA : isSet A) (setB : isSet B)
    (actA : Carrier → A → A) (actB : Carrier → B → B)
    (unitA : (x : A) → actA 1g x ≡ x) (unitB : (x : B) → actB 1g x ≡ x)
    (mulA : (g h : Carrier) (x : A) → actA (g · h) x ≡ actA g (actA h x))
    (mulB : (g h : Carrier) (x : B) → actB (g · h) x ≡ actB g (actB h x))
    (q : A → B) (equivariant : (g : Carrier) (x : A) → q (actA g x) ≡ actB g (q x)) where

    private
      module EA = CoordinatesEquivalence setA actA unitA mulA
      module EB = CoordinatesEquivalence setB actB unitB mulB

    coordinate-fiber-equiv : (i : Coordinates actB origin)
      → fiber (map-coordinates {actA = actA} {actB = actB} q equivariant origin) i
        ≃ fiber q (evaluate {act = actB} i)
    coordinate-fiber-equiv i = compEquiv
      (Σ-cong-equiv-snd (λ _ → congEquiv EB.coordinate-equiv))
      (Σ-cong-equiv-fst EA.coordinate-equiv)

  OperationEquiv : StrEquiv (λ (X : Type ℓ) → Carrier → X → X) ℓ
  OperationEquiv X Y e = (g : Carrier) (x : fst X)
    → fst e (snd X g x) ≡ snd Y g (fst e x)

  operation-SNS : SNS (λ (X : Type ℓ) → Carrier → X → X) OperationEquiv
  operation-SNS a b = funExt₂Equiv

  operation-univalent : UnivalentStr (λ (X : Type ℓ) → Carrier → X → X) OperationEquiv
  operation-univalent = SNS→UnivalentStr OperationEquiv operation-SNS

  LabelledIso : LabelledCarrier → LabelledCarrier → Type ℓ
  LabelledIso X Y = X ≃[ OperationEquiv ] Y

  labelled-path-equiv : (X Y : LabelledCarrier) → (X ≡ Y) ≃ LabelledIso X Y
  labelled-path-equiv X Y = invEquiv (SIP operation-univalent X Y)

  torsor-path-equiv : (T U : Torsor) → (T ≡ U) ≃ LabelledIso (fst T) (fst U)
  torsor-path-equiv T U = compEquiv (invEquiv (Σ≡PropEquiv (λ _ → PT.squash₁)))
    (labelled-path-equiv (fst T) (fst U))

  regular-automorphisms : LabelledIso regular regular ≃ Carrier
  regular-automorphisms = isoToEquiv (iso
    (λ e → fst (fst e) 1g)
    (λ g → isoToEquiv (·GroupAutomorphismR G g) , (λ a b → sym (·Assoc a b g)))
    ·IdL
    (λ e → Σ≡Prop (λ e → isPropΠ2 (λ g x → is-set _ _))
      (equivEq (funExt (λ g → sym (snd e g 1g) ∙ cong (fst (fst e)) (·IdR g))))))

  torsor-loops : (origin ≡ origin) ≃ Carrier
  torsor-loops = compEquiv (torsor-path-equiv origin origin) regular-automorphisms

  torsors-groupoid : isGroupoid Torsor
  torsors-groupoid T U = isOfHLevelRespectEquiv 2 (invEquiv (torsor-path-equiv T U))
    (isSetΣ (isOfHLevel≃ 2 (carrier-set T) (carrier-set U))
      (λ e → isProp→isSet (isPropΠ2 (λ g x → carrier-set U _ _))))

  path-from-origin : (T : Torsor) → PT.∥ origin ≡ T ∥₁
  path-from-origin T = PT.map (Σ≡Prop (λ _ → PT.squash₁)) (snd T)

  torsors-connected : isConnected 2 Torsor
  torsors-connected .fst = Trunc.∣ origin ∣ₕ
  torsors-connected .snd = Trunc.elim
    (λ z → isOfHLevelPath 2 (Trunc.isOfHLevelTrunc 2) _ _)
    (λ T → PT.rec (Trunc.isOfHLevelTrunc 2 _ _)
      (cong Trunc.∣_∣ₕ) (path-from-origin T))

  torsor-path-carrier : {T U : Torsor} (p : T ≡ U) (x : carrier T)
    → fst (fst (torsor-path-equiv T U .fst p)) x ≡ subst carrier p x
  torsor-path-carrier p x = refl

  coordinate-transport : {A : Type ℓ'} {act : Carrier → A → A}
    {T U : Torsor} (p : T ≡ U) (f : Coordinates act T) (x : carrier T)
    → fst (subst (Coordinates act) p f)
        (fst (fst (torsor-path-equiv T U .fst p)) x) ≡ fst f x
  coordinate-transport {act = act} {T = T} p f x =
    cong (fst (subst (Coordinates act) p f)) (torsor-path-carrier p x)
    ∙ J (λ U p → fst (subst (Coordinates act) p f) (subst carrier p x) ≡ fst f x)
      (cong (λ (q : Coordinates act T) → fst q (subst carrier (refl {x = T}) x))
        (substRefl {B = Coordinates act} {x = T} f)
        ∙ cong (fst f) (substRefl {B = carrier} {x = T} x)) p

  turn : Carrier → origin ≡ origin
  turn g = invEq (torsor-path-equiv origin origin) (invEq regular-automorphisms (inv g))

  turn-on-regular : (g x : Carrier)
    → fst (fst (torsor-path-equiv origin origin .fst (turn g))) x ≡ x · inv g
  turn-on-regular g x = cong (λ e → fst (fst e) x)
    (secEq (torsor-path-equiv origin origin) (invEq regular-automorphisms (inv g)))

  turn-on-coordinates : {A : Type ℓ'} (act : Carrier → A → A) (g : Carrier)
    (f : Coordinates act origin)
    → evaluate {act = act} (subst (Coordinates act) (turn g) f)
      ≡ act g (evaluate {act = act} f)
  turn-on-coordinates act g f =
    cong (fst (subst (Coordinates act) (turn g) f))
      (sym (turn-on-regular g g ∙ ·InvR g))
    ∙ coordinate-transport {act = act} (turn g) f g
    ∙ cong (fst f) (sym (·IdR g))
    ∙ snd f g 1g
