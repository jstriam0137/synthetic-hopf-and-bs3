{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspendedCofiber where

-- Natural adjunction on pointed maps, its group law on spheres,
-- and extension and comparison of maps out of suspended cofibers.

module Adjunction where
  -- Iterated suspension is left adjoint to iterated looping. Keep the
  -- naturality paths on pointed representatives for maps out of cones.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso; idIso; compIso)
  open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
  open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import SuspendedClasses public using (up∙) renaming (S to up)
  import LowMooreAdjoint as Single

  loops : ℕ → Pointed₀ → Pointed₀
  loops zero Y = Y
  loops (suc k) Y = loops k (Ω Y)

  adj : (k : ℕ) {X Y : Pointed₀} → Iso (X →∙ loops k Y) (up k X →∙ Y)
  adj zero = idIso
  adj (suc k) {X} {Y} = compIso (adj k {X} {Ω Y}) ΩSuspAdjointIso

  abstract
    up∙-composition : (k : ℕ) {X Y Z : Pointed₀} (f : Y →∙ Z) (g : X →∙ Y) →
      up∙ k (f ∘∙ g) ≡ up∙ k f ∘∙ up∙ k g
    up∙-composition zero f g = refl
    up∙-composition (suc k) f g = cong Single.s (up∙-composition k f g)
      ∙ Single.composition (up∙ k f) (up∙ k g)

    natural : (k : ℕ) {X Y Z : Pointed₀} (f : Y →∙ loops k Z) (g : X →∙ Y) →
      Iso.fun (adj k {X} {Z}) (f ∘∙ g) ≡ Iso.fun (adj k {Y} {Z}) f ∘∙ up∙ k g
    natural zero f g = refl
    natural (suc k) {X} {Y} {Z} f g =
      cong Single.up (natural k {X} {Y} {Ω Z} f g)
      ∙ Single.natural (Iso.fun (adj k {Y} {Ω Z}) f) (up∙ k g)

    up-zero : (k : ℕ) {X Y : Pointed₀} →
      Iso.fun (adj k {X} {Y}) (const∙ _ _) ≡ const∙ _ _
    up-zero zero = refl
    up-zero (suc k) {X} {Y} = cong Single.up (up-zero k {X} {Ω Y}) ∙ Single.up-zero

    lower-natural : (k : ℕ) {X Y Z : Pointed₀} (f : up k Y →∙ Z) (g : X →∙ Y) →
      Iso.inv (adj k {X} {Z}) (f ∘∙ up∙ k g) ≡ Iso.inv (adj k {Y} {Z}) f ∘∙ g
    lower-natural k {X} {Y} {Z} f g =
      cong (Iso.inv (adj k {X} {Z})) (cong (_∘∙ up∙ k g) (sym (Iso.sec (adj k {Y} {Z}) f))
        ∙ sym (natural k {X} {Y} {Z} (Iso.inv (adj k {Y} {Z}) f) g))
      ∙ Iso.ret (adj k {X} {Z}) _

module Additivity where
  -- The adjunction carries pointwise loop multiplication to the usual
  -- sphere group law. The target need not itself be a suspension.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
  open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
  open import Cubical.Data.Sigma using (_×_; ΣPathP)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (ΩSuspAdjointIso; north; south; merid)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (∙Π; ∙Π∘∙; ∙Π-lUnit; ∙Π-rUnit; π'Gr)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
  open Adjunction using (loops)
  import LowMooreAdjoint as Single
  import Puppe

  private
    sphere : ℕ → Pointed₀
    sphere n = S₊∙ (suc n)

    pointwise : {X Y : Pointed₀} (f g : X →∙ Ω Y) → X →∙ Ω Y
    fst (pointwise f g) a = fst f a ∙ fst g a
    snd (pointwise f g) = cong₂ _∙_ (snd f) (snd g) ∙ sym (rUnit refl)

  -- Apply the sphere operation to (f,1) and (1,g) in the product.
  -- Projection onto either factor recovers the corresponding input.
  module _ (n : ℕ) {Y : Pointed₀} (f g : sphere n →∙ Ω Y) where
    private
      X = Ω Y
      P : Pointed₀
      P = (typ X × typ X) , (refl , refl)
      a b : sphere n →∙ P
      a = (λ x → fst f x , refl) , λ i → snd f i , refl
      b = (λ x → refl , fst g x) , λ i → refl , snd g i
      l r m : P →∙ X
      l = fst , refl
      r = snd , refl
      m = (λ z → fst z ∙ snd z) , sym (rUnit refl)

      same : {u v : sphere n →∙ X} → ((x : typ (sphere n)) → fst u x ≡ fst v x) → u ≡ v
      same p = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt p)

    abstract
      interchange : pointwise f g ≡ ∙Π f g
      interchange = same (λ x → cong₂ _∙_ (sym (at left x)) (sym (at right x)))
        ∙ ∙Π∘∙ n a b m ∙ cong₂ ∙Π (same (λ x → sym (rUnit (fst f x)))) (same (λ x → sym (lUnit (fst g x))))
        where
        at : {u v : sphere n →∙ X} → u ≡ v → (x : typ (sphere n)) → fst u x ≡ fst v x
        at p x = cong (λ z → fst z x) p
        left : l ∘∙ ∙Π a b ≡ f
        left = ∙Π∘∙ n a b l ∙ cong₂ ∙Π (same (λ _ → refl)) (same (λ _ → refl)) ∙ ∙Π-rUnit f
        right : r ∘∙ ∙Π a b ≡ g
        right = ∙Π∘∙ n a b r ∙ cong₂ ∙Π (same (λ _ → refl)) (same (λ _ → refl)) ∙ ∙Π-lUnit g

      pointwise-up : Single.up (pointwise f g) ≡ ∙Π (Single.up f) (Single.up g)
      pointwise-up = cong₂ (λ u v → Single.up (pointwise u v))
        (sym (Iso.ret ΩSuspAdjointIso f)) (sym (Iso.ret ΩSuspAdjointIso g))
        ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

  step : (n : ℕ) (Y : Pointed₀) → GroupHom (π'Gr n (Ω Y)) (π'Gr (suc n) Y)
  step n Y = ST.map Single.up , makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ f g →
    cong ∣_∣₂ (cong Single.up (sym (interchange n f g)) ∙ pointwise-up n f g))

  start : (n : ℕ) (Y : Pointed₀) → GroupHom (Puppe.Loops.H Y (sphere n)) (π'Gr n (Ω Y))
  start n Y = (λ x → x) , makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ f g →
    cong ∣_∣₂ (interchange n f g))

  raise : (k n : ℕ) (Y : Pointed₀) → GroupHom (π'Gr n (loops k Y)) (π'Gr (k + n) Y)
  raise zero n Y = (λ x → x) , makeIsGroupHom (λ _ _ → refl)
  raise (suc k) n Y = compGroupHom (raise k n (Ω Y)) (step (k + n) Y)

module Exactness where
  -- Exactness and independence of extensions with loop-space coefficients.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
  open import Cubical.Algebra.Group.Exact using (ker∈im)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
  open Adjunction
  open import StemSeven.JamesCyclicImage using (module Argument)
  import Puppe

  -- A map out of a cofiber factors over the top if its restriction is
  -- trivial. The statement works on representatives under truncation.
  module Factor {A B Y : Pointed₀} (t : A →∙ B) where
    module L = Puppe.Loops Y
    module P = L.Sequence t
    module Q = PointedArrow t
    abstract
      through-top : (f : Q.Cofiber →∙ Ω Y) →
        ∣ f ∘∙ Q.quotient ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
        T.∥ Σ[ u ∈ (up 1 A →∙ Ω Y) ] ∣ u ∘∙ connecting∙ (fst t) ∣₂ ≡ ∣ f ∣₂ ∥₁
      through-top f e = T.rec T.squash₁ (λ { (v , p) → represent v p }) (ker∈im (P.at-cone ∣ f ∣₂) e)
        where
        represent : (v : fst (L.H (up 1 A))) → fst P.collapse v ≡ ∣ f ∣₂ →
          T.∥ Σ[ u ∈ (up 1 A →∙ Ω Y) ] ∣ u ∘∙ connecting∙ (fst t) ∣₂ ≡ ∣ f ∣₂ ∥₁
        represent = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _))
          (λ u p → T.∣ u , p ∣₁)

  -- Two extensions with equal restrictions agree under every homomorphism
  -- that annihilates maps factored through the collapse.
  module Compare {A B Y : Pointed₀} (t : A →∙ B) where
    module L = Puppe.Loops Y
    module P = L.Sequence t
    module Q = PointedArrow t

    module _ {W : Group₀} (h : GroupHom (L.H Q.Cofiber) W) where
      private module R = GroupStr (snd W)
      abstract
        same : ((x : fst (L.H (up 1 A))) → isInKer h (fst P.collapse x)) →
          (u v : fst (L.H Q.Cofiber)) → fst P.restrict u ≡ fst P.restrict v → fst h u ≡ fst h v
        same zero = Argument.transfer P.restrict h (λ d r →
          T.rec (R.is-set _ _) (λ { (x , q) → cong (fst h) (sym q) ∙ zero x })
            (ker∈im (P.at-cone d) r))

module Extension where
  -- For a suspended cofiber, a map on the bottom extends if it kills
  -- the attaching map. The extension is unique on classes whenever maps
  -- out of the suspended top cell vanish.
  open import Cubical.Foundations.Prelude hiding (lift; lower)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
  open import Cubical.HITs.Susp using (Susp∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Algebra.Group.Exact using (ker∈im)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  open import Puppe using (Maps; module Loops)
  open Adjunction

  module On {A B : Pointed₀} (f : A →∙ B) where
    private
      module C = PointedArrow f
      SA = Susp∙ (typ A)

      module Base (Y : Pointed₀) (vanish : isProp (Maps SA (Ω Y))) where
        module D = Loops.Sequence Y f

        abstract
          injective : isInjective D.restrict
          injective x p = T.rec (ST.squash₂ _ _) (λ { (v , q) → sym q
            ∙ cong (fst D.collapse) (vanish v ∣ const∙ SA (Ω Y) ∣₂)
            ∙ IsGroupHom.pres1 (snd D.collapse) }) (ker∈im (D.at-cone x) p)

      Uniqueness : Pointed₀ → Type₀
      Uniqueness Z = isProp (Maps SA Z) → (h g : C.Cofiber →∙ Z)
        → ∣ h ∘∙ C.quotient ∣₂ ≡ ∣ g ∘∙ C.quotient ∣₂ → ∣ h ∣₂ ≡ ∣ g ∣₂

      abstract
        lower : (k : ℕ) (Y : Pointed₀) → Uniqueness (loops (suc k) Y)
        lower zero Y v h g = isInjective→isMono (Loops.Sequence.restrict Y f)
          (Base.injective Y v) {x = ∣ h ∣₂} {y = ∣ g ∣₂}
        lower (suc k) Y = lower k (Ω Y)

    module At (k : ℕ) (Y : Pointed₀) where
      private
        a = adj k {A} {Y}
        b = adj k {B} {Y}
        c = adj k {C.Cofiber} {Y}

      Extension : (up k B →∙ Y) → Type₀
      Extension u = T.∥ Σ[ h ∈ (up k C.Cofiber →∙ Y) ]
        ∣ h ∘∙ up∙ k C.quotient ∣₂ ≡ ∣ u ∣₂ ∥₁

      abstract
        extend : (u : up k B →∙ Y) →
          ∣ u ∘∙ up∙ k f ∣₂ ≡ ∣ const∙ _ _ ∣₂ → Extension u
        extend u null = T.map lift (Iso.fun ST.PathIdTrunc₀Iso null)
          where
          lift : u ∘∙ up∙ k f ≡ const∙ _ _ →
            Σ[ h ∈ (up k C.Cofiber →∙ Y) ] ∣ h ∘∙ up∙ k C.quotient ∣₂ ≡ ∣ u ∣₂
          lift q = Iso.fun c w , cong ∣_∣₂ (sym (natural k {B} {C.Cofiber} {Y} w C.quotient)
            ∙ cong (Iso.fun b) (C.specified-extension-codomain (Iso.inv b u) p) ∙ Iso.sec b u)
            where
            p : Iso.inv b u ∘∙ f ≡ const∙ _ _
            p = isoFunInjective a _ _ (natural k {A} {B} {Y} (Iso.inv b u) f
              ∙ cong (_∘∙ up∙ k f) (Iso.sec b u) ∙ q ∙ sym (up-zero k {A} {Y}))
            w : C.Cofiber →∙ loops k Y
            w = C.specified-extension (Iso.inv b u) p

    abstract
      unique : (k : ℕ) (Y : Pointed₀) → isContr (Maps (up (suc k) SA) Y)
        → (h g : up (suc k) C.Cofiber →∙ Y)
        → ∣ h ∘∙ up∙ (suc k) C.quotient ∣₂ ≡ ∣ g ∘∙ up∙ (suc k) C.quotient ∣₂
        → ∣ h ∣₂ ≡ ∣ g ∣₂
      unique k Y v h g e = sym (cong ∣_∣₂ (Iso.sec c h)) ∙ cong (ST.map (Iso.fun c))
        (lower k Y vanish (Iso.inv c h) (Iso.inv c g)
          (sym (cong ∣_∣₂ (square h)) ∙ cong (ST.map (Iso.inv b)) e ∙ cong ∣_∣₂ (square g)))
        ∙ cong ∣_∣₂ (Iso.sec c g)
        where
        a : Iso (Maps SA (loops (suc k) Y)) (Maps (up (suc k) SA) Y)
        a = ST.setTruncIso (adj (suc k) {SA} {Y})
        b : Iso (B →∙ loops (suc k) Y) (up (suc k) B →∙ Y)
        b = adj (suc k) {B} {Y}
        c : Iso (C.Cofiber →∙ loops (suc k) Y) (up (suc k) C.Cofiber →∙ Y)
        c = adj (suc k) {C.Cofiber} {Y}
        square : (h : up (suc k) C.Cofiber →∙ Y) →
          Iso.inv b (h ∘∙ up∙ (suc k) C.quotient) ≡ Iso.inv c h ∘∙ C.quotient
        square h = lower-natural (suc k) {B} {C.Cofiber} {Y} h C.quotient
        vanish : isProp (Maps SA (loops (suc k) Y))
        vanish x y = isoFunInjective a x y (isContr→isProp v _ _)

open Adjunction public
open Exactness public using (module Compare; module Factor)
open Extension public using (module On)
