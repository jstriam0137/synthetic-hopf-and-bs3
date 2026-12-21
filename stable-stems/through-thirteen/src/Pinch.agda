{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module Pinch where

-- The two projections of a pinch should both represent g. A chosen
-- ordering gives a particular pinch. The space of all such pinches
-- is 3-connected in the library convention, uniformly in the labels.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Wedge.Base using (⋁gen∙; _⋁_; ⋁↪)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^→; Ω^→pres∙; Ω^→∘∙; Ω^→const)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
open import HopfInvariantOne.SteenrodSource.Cubical.Data.Bool using (ΠBool×Iso)
open import HopfInvariantOne.SteenrodSource.Cubical.HITs.RPn.Base using (RP∞'pt→Prop; module RP∞'-fields)
open import RelativePair using (Two; standard)

private
  A = S₊∙ 3
  Triple : Pointed₀ → Pointed₀
  Triple X = Ω (Ω (Ω X))

W : Two → Pointed₀
W U = ⋁gen∙ (fst U) (λ _ → A)

incl : {U : Two} → fst U → A →∙ W U
fst (incl i) x = inr (i , x)
snd (incl i) = sym (push i)

private
  Product : Two → Pointed₀
  Product U = (fst U → S₊ 3) , λ _ → pt A

  entry : (U : Two) → fst U → fst U → A →∙ A
  entry U i = RP∞'-fields.elimRP∞' U {B = λ _ → A →∙ A} i (idfun∙ A) (const∙ A A)

  include : (U : Two) → W U →∙ Product U
  fst (include U) (inl tt) b = pt A
  fst (include U) (inr (a , x)) b = fst (entry U a b) x
  fst (include U) (push a i) b = snd (entry U a b) (~ i)
  snd (include U) = refl

  -- Collapse the whisker at the true summand. The other whisker
  -- becomes the path between the two base points of the binary wedge.
  binary : Iso (typ (W standard)) (A ⋁ A)
  Iso.fun binary (inl tt) = inl (pt A)
  Iso.fun binary (inr (true , x)) = inl x
  Iso.fun binary (inr (false , x)) = inr x
  Iso.fun binary (push true i) = inl (pt A)
  Iso.fun binary (push false i) = push tt i
  Iso.inv binary (inl x) = inr (true , x)
  Iso.inv binary (inr x) = inr (false , x)
  Iso.inv binary (push tt i) = (sym (push true) ∙ push false) i
  Iso.sec binary (inl x) = refl
  Iso.sec binary (inr x) = refl
  Iso.sec binary (push tt i) j = (cong-∙ (Iso.fun binary) (sym (push true)) (push false)
    ∙ sym (lUnit (push tt))) j i
    where open import Cubical.Foundations.GroupoidLaws using (cong-∙)
  Iso.ret binary (inl tt) j = push true (~ j)
  Iso.ret binary (inr (true , x)) j = inr (true , x)
  Iso.ret binary (inr (false , x)) j = inr (false , x)
  Iso.ret binary (push true i) j = push true (i ∨ ~ j)
  Iso.ret binary (push false i) j = compPath-filler' (sym (push true)) (push false) (~ j) i

  coordinates : Iso (typ (Product standard)) (S₊ 3 × S₊ 3)
  coordinates = ΠBool×Iso {A = λ _ → S₊ 3}

  opaque
    triangle : (z : typ (W standard)) →
      ⋁↪ {A = A} {B = A} (Iso.fun binary z) ≡ Iso.fun coordinates (fst (include standard) z)
    triangle (inl tt) = refl
    triangle (inr (true , x)) = refl
    triangle (inr (false , x)) = refl
    triangle (push true i) = refl
    triangle (push false i) = refl

    -- After evaluating at true and false, this is the usual wedge
    -- inclusion. Blakers–Massey gives six, leaving three after looping.
    connectivity : (U : Two) → isConnectedFun 6 (fst (include U))
    connectivity = RP∞'pt→Prop (λ _ → isPropΠ λ _ → isPropIsContr)
      (isConnectedFunCancel' (fst (include standard)) (Iso.fun coordinates) 6
        (isEquiv→isConnected _ (isoToIsEquiv coordinates) 7)
        (subst (isConnectedFun 6) (funExt triangle)
          (isConnectedComp (⋁↪ {A = A} {B = A}) (Iso.fun binary) 6
            (isConnected⋁↪ (sphereConnected 3) (sphereConnected 3))
            (isEquiv→isConnected _ (isoToIsEquiv binary) 6))))

  -- With a strict base point, iterated looping is ordinary congruence
  -- on cubes. This makes the comparison with pointwise projections
  -- independent of the particular loop-space implementation.
  module _ {X Y : Type₀} (f : X → Y) (x : X) where
    strict : (X , x) →∙ (Y , f x)
    strict = f , refl

    opaque
      once : Ω→ strict ≡ (cong f , refl)
      once = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ p → sym (rUnit (cong f p)))

  cube : {X Y : Type₀} (f : X → Y) (x : X) →
    Triple (X , x) →∙ Triple (Y , f x)
  fst (cube f x) z i j k = f (z i j k)
  snd (cube f x) = refl

  opaque
    looped : {X Y : Type₀} (f : X → Y) (x : X) → Ω^→ 3 (strict f x) ≡ cube f x
    looped f x = cong (λ z → Ω→ (Ω→ z)) (once f x)
      ∙ cong Ω→ (once (cong {x = x} {y = x} f) refl)
      ∙ once (cong {x = refl} {y = refl} (cong {x = x} {y = x} f)) refl

  B = Product standard
  L = W standard
  J₀ = include standard
  eval : Bool → B →∙ A
  eval b = (λ y → y b) , refl
  project : Bool → L →∙ A
  project b = (λ y → fst J₀ y b) , refl
  axis : Bool → A →∙ L
  axis = incl {standard}

  opaque
    pair : (a b : Bool) → project b ∘∙ axis a ≡ entry standard a b
    pair true true = ΣPathP (refl , sym (rUnit refl))
    pair true false = ΣPathP (refl , sym (rUnit refl))
    pair false true = ΣPathP (refl , sym (rUnit refl))
    pair false false = ΣPathP (refl , sym (rUnit refl))

    coordinates-loop : (b : Bool) (z : typ (Triple L)) →
      (λ i j k → fst (Ω^→ 3 J₀) z i j k b) ≡ fst (Ω^→ 3 (project b)) z
    coordinates-loop b z = cong (λ f → fst f (fst (Ω^→ 3 J₀) z)) (sym (looped (fst (eval b)) (pt B)))
      ∙ cong (λ f → fst f z) (sym (Ω^→∘∙ 3 (eval b) J₀)
        ∙ cong (Ω^→ 3) (ΣPathP (refl , sym (rUnit refl))))

module At (g : typ (Triple A)) where
  private
    diagonal : (U : Two) → typ (Triple (Product U))
    diagonal U i j k _ = g i j k

  Pinch : Two → Type₀
  Pinch U = fiber (fst (Ω^→ 3 (include U))) (diagonal U)

  read : {U : Two} → Pinch U → typ (Triple (W U))
  read = fst

  opaque
    connected : (U : Two) → isConnected 3 (Pinch U)
    connected U = isConnectedΩ^→ 5 3 (include U) (connectivity U) (diagonal U)

  private
    part : Bool → typ (Triple L)
    part a = fst (Ω^→ 3 (axis a)) g

    total : typ (Triple L)
    total = part true ∙ part false

    opaque
      block : (a b : Bool) → fst (Ω^→ 3 (project b)) (part a) ≡ fst (Ω^→ 3 (entry standard a b)) g
      block a b = cong (λ f → fst f g)
        (sym (Ω^→∘∙ 3 (project b) (axis a)) ∙ cong (Ω^→ 3) (pair a b))

      unit : fst (Ω^→ 3 (idfun∙ A)) g ≡ g
      unit = cong (λ f → fst f g) (looped (λ x → x) (pt A))

      zero : fst (Ω^→ 3 (const∙ A A)) g ≡ refl
      zero = cong (λ f → fst f g) (Ω^→const {A = A} {B = A} 3)

      one : (b : Bool) → fst (Ω^→ 3 (project b)) total ≡ g
      one true = Ω^→pres∙ (project true) 2 (part true) (part false)
        ∙ cong₂ _∙_ (block true true ∙ unit) (block false true ∙ zero) ∙ sym (rUnit g)
      one false = Ω^→pres∙ (project false) 2 (part true) (part false)
        ∙ cong₂ _∙_ (block true false ∙ zero) (block false false ∙ unit) ∙ sym (lUnit g)

      projects : fst (Ω^→ 3 J₀) total ≡ diagonal standard
      projects t i j k b = (coordinates-loop b total ∙ one b) t i j k

  ordered : Pinch standard
  ordered = total , projects

  formula : read {standard} ordered ≡ fst (Ω^→ 3 (incl {standard} true)) g
    ∙ fst (Ω^→ 3 (incl {standard} false)) g
  formula = refl
