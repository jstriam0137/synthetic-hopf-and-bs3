{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.CoherentCofiberCounit where

-- A separate coherent counit construction.  No identification with the
-- earlier PointedArrow.omega is made.  The looped cone is built directly
-- from the supplied cone paths, including their overlap square.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.CofiberCounit
  using (cofiber-extension∙; cofiber-map∙; counit; adjoint-postcompose;
         adjoint-as-counit; nullhomotopy-at-basepoint)
import HopfInvariantOne.Geometry.CofiberCounit as Previous

private
  variable
    ℓ : Level
    A B P Q : Type ℓ

module RawCone (a₀ : A) (f : A → B) (z : P) (q : B → P)
  (H : (a : A) → z ≡ q (f a)) where

  loop-arrow : (a₀ ≡ a₀) → (f a₀ ≡ f a₀)
  loop-arrow = cong f

  -- The padded reflexive loop is deliberate.  Its point path is explicit;
  -- keeping this value makes the entire cone construction natural under
  -- cong-∙∙, including the second-dimensional push constructor.
  loop-apex : z ≡ z
  loop-apex = refl ∙∙ refl ∙∙ refl

  loop-value : (f a₀ ≡ f a₀) → z ≡ z
  loop-value β = H a₀ ∙∙ cong q β ∙∙ sym (H a₀)

  initial-path : (t : I) → z ≡ H a₀ t
  initial-path t j = H a₀ (t ∧ j)

  loop-glue : (α : a₀ ≡ a₀) → loop-apex ≡ loop-value (loop-arrow α)
  loop-glue α t = initial-path t
    ∙∙ (λ j → H (α j) t) ∙∙ sym (initial-path t)

  loop-cone : cofib loop-arrow → z ≡ z
  loop-cone (inl tt) = loop-apex
  loop-cone (inr β) = loop-value β
  loop-cone (push α t) = loop-glue α t

  loop-cone∙ : cofib∙ loop-arrow →∙ Ω (P , z)
  loop-cone∙ = loop-cone , ∙∙lCancel refl

congruence-loop : (v : P → Q) (z : P)
  → Ω→ (v , refl {x = v z}) ≡ (cong v , refl)
congruence-loop v z = →∙Homogeneous≡ (isHomogeneousPath _ _)
  (funExt λ p → sym (rUnit (cong v p)))

module RawNaturality (a₀ : A) (f : A → B) (z : P) (q : B → P)
  (H : (a : A) → z ≡ q (f a)) (v : P → Q) where

  module Source = RawCone a₀ f z q H
  module Target = RawCone a₀ f (v z) (v ∘ q) (λ a → cong v (H a))

  -- This is a homotopy of the entire cofiber maps.  The push case is the
  -- same cong-∙∙ filler varying over the actual supplied H(α j)(t).
  raw-natural : cong v ∘ Source.loop-cone ≡ Target.loop-cone
  raw-natural = funExt λ
    { (inl tt) → cong-∙∙ v refl refl refl
    ; (inr β) → cong-∙∙ v (H a₀) (cong q β) (sym (H a₀))
    ; (push α t) → cong-∙∙ v (Source.initial-path t)
        (λ j → H (α j) t) (sym (Source.initial-path t)) }

  raw-natural∙ : (cong v , refl) ∘∙ Source.loop-cone∙ ≡ Target.loop-cone∙
  raw-natural∙ = →∙Homogeneous≡ (isHomogeneousPath _ _) raw-natural

  loop-natural∙ : Ω→ (v , refl {x = v z}) ∘∙ Source.loop-cone∙
    ≡ Target.loop-cone∙
  loop-natural∙ = cong (_∘∙ Source.loop-cone∙) (congruence-loop v z)
    ∙ raw-natural∙

module StrictArrow (A : Pointed ℓ) (B : Type ℓ) (f : typ A → B) where

  B∙ : Pointed ℓ
  B∙ = B , f (pt A)

  arrow : A →∙ B∙
  arrow = f , refl

  Cofiber = cofib∙ f

  -- Compare the library loop map (with its reflexive unit padding) with
  -- plain congruence.  The square is specified, not a homotopy chosen later.
  loop-comparison : cofib∙ (Ω→ arrow .fst) →∙ cofib∙ (cong f)
  loop-comparison = cofiber-map∙ (Ω→ arrow .fst) (cong f)
    (idfun _) (idfun _) (λ α → sym (rUnit (cong f α)))

  loop-extension : {P : Pointed ℓ} (q : B → typ P)
    (H : (a : typ A) → pt P ≡ q (f a))
    → cofib∙ (Ω→ arrow .fst) →∙ Ω P
  loop-extension {P = P} q H = RawCone.loop-cone∙ (pt A) f (pt P) q H
    ∘∙ loop-comparison

  universal-loop-cone : cofib∙ (Ω→ arrow .fst) →∙ Ω Cofiber
  universal-loop-cone = loop-extension inr push

  omega : Susp∙ (cofib (Ω→ arrow .fst)) →∙ Cofiber
  omega = Iso.fun ΩSuspAdjointIso universal-loop-cone

  loop-extension-evaluation : {P : Pointed ℓ} (q : B → typ P)
    (H : (a : typ A) → pt P ≡ q (f a))
    → Ω→ (cofiber-extension∙ f (pt P) q H) ∘∙ universal-loop-cone
      ≡ loop-extension q H
  loop-extension-evaluation {P = P} q H =
    sym (∘∙-assoc (Ω→ p) raw-universal loop-comparison)
    ∙ cong (_∘∙ loop-comparison)
        (RawNaturality.loop-natural∙ (pt A) f (inl tt) inr push (p .fst))
    where
    p = cofiber-extension∙ f (pt P) q H
    raw-universal = RawCone.loop-cone∙ (pt A) f (inl tt) inr push

  evaluation : {P : Pointed ℓ} (q : B → typ P)
    (H : (a : typ A) → pt P ≡ q (f a))
    → cofiber-extension∙ f (pt P) q H ∘∙ omega
      ≡ counit P ∘∙ suspFun∙ (loop-extension q H .fst)
  evaluation {P = P} q H =
    adjoint-postcompose universal-loop-cone (cofiber-extension∙ f (pt P) q H)
    ∙ cong (Iso.fun ΩSuspAdjointIso) (loop-extension-evaluation q H)
    ∙ adjoint-as-counit (loop-extension q H)

  specified-loop-extension : {P : Pointed ℓ} (q : B∙ →∙ P)
    (h : q ∘∙ arrow ≡ const∙ A P)
    → cofib∙ (Ω→ arrow .fst) →∙ Ω P
  specified-loop-extension q h = loop-extension (q .fst) (λ a i → h (~ i) .fst a)

  specified-loop-codomain : {P : Pointed ℓ} (q : B∙ →∙ P)
    (h : q ∘∙ arrow ≡ const∙ A P)
    → specified-loop-extension q h .fst ∘ inr ≡ Ω→ q .fst
  specified-loop-codomain q h = funExt λ β →
    cong (λ p → p ∙∙ cong (q .fst) β ∙∙ sym p) base-path
    where
    base-path : (λ i → h (~ i) .fst (pt A)) ≡ sym (q .snd)
    base-path = cong sym (nullhomotopy-at-basepoint (q ∘∙ arrow) h)
      ∙ cong sym (sym (lUnit (q .snd)))

  -- The second-dimensional computation uses the original h on α, plus
  -- exactly the reflexive-unit correction of the loop-arrow comparison.
  specified-loop-glue : {P : Pointed ℓ} (q : B∙ →∙ P)
    (h : q ∘∙ arrow ≡ const∙ A P) (α : typ (Ω A))
    → cong (specified-loop-extension q h .fst) (push α)
      ≡ RawCone.loop-glue (pt A) f (pt P) (q .fst)
          (λ a i → h (~ i) .fst a) α
        ∙ cong (RawCone.loop-value (pt A) f (pt P) (q .fst)
          (λ a i → h (~ i) .fst a)) (rUnit (cong f α))
  specified-loop-glue {P = P} q h α =
    cong-∙ (RawCone.loop-cone (pt A) f (pt P) (q .fst)
      (λ a i → h (~ i) .fst a)) (push α)
      (cong inclusion (rUnit (cong f α)))
    where
    inclusion : (f (pt A) ≡ f (pt A)) → cofib (cong {x = pt A} {y = pt A} f)
    inclusion = inr

  specified-evaluation : {P : Pointed ℓ} (q : B∙ →∙ P)
    (h : q ∘∙ arrow ≡ const∙ A P)
    → Previous.PointedArrow.specified-extension arrow q h ∘∙ omega
      ≡ counit P ∘∙ suspFun∙ (specified-loop-extension q h .fst)
  specified-evaluation q h = evaluation (q .fst) (λ a i → h (~ i) .fst a)

-- Transport the construction and all its laws together along the point
-- path of f.  The record is an output package constructed below, not an
-- assumption about omega or about a looped nullhomotopy.
record CounitData {A B : Pointed ℓ} (f : A →∙ B) : Type (ℓ-suc ℓ) where
  field
    loop-extension : {P : Pointed ℓ} (q : B →∙ P)
      (h : q ∘∙ f ≡ const∙ A P)
      → cofib∙ (Ω→ f .fst) →∙ Ω P

    loop-codomain : {P : Pointed ℓ} (q : B →∙ P)
      (h : q ∘∙ f ≡ const∙ A P)
      → loop-extension q h .fst ∘ inr ≡ Ω→ q .fst

    omega : Susp∙ (cofib (Ω→ f .fst)) →∙ cofib∙ (f .fst)

    evaluation : {P : Pointed ℓ} (q : B →∙ P)
      (h : q ∘∙ f ≡ const∙ A P)
      → Previous.PointedArrow.specified-extension f q h ∘∙ omega
        ≡ counit P ∘∙ suspFun∙ (loop-extension q h .fst)

strictCounitData : (A : Pointed ℓ) (B : Type ℓ) (f : typ A → B)
  → CounitData {A = A} {B = B , f (pt A)} (f , refl)
CounitData.loop-extension (strictCounitData A B f) = StrictArrow.specified-loop-extension A B f
CounitData.loop-codomain (strictCounitData A B f) = StrictArrow.specified-loop-codomain A B f
CounitData.omega (strictCounitData A B f) = StrictArrow.omega A B f
CounitData.evaluation (strictCounitData A B f) = StrictArrow.specified-evaluation A B f

coherentCounit : {A B : Pointed ℓ} (f : A →∙ B) → CounitData f
coherentCounit {A = A} {B = B} = →∙J
  (λ b f → CounitData {A = A} {B = typ B , b} f)
  (strictCounitData A (typ B))

module PointedArrow {A B : Pointed ℓ} (f : A →∙ B) where
  open CounitData (coherentCounit f) public
