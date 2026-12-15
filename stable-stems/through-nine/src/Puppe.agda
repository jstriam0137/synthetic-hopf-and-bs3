{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module Puppe where

-- The contravariant sequence with coefficients in a loop space.
-- For arbitrary targets we also record the uniqueness of extension
-- when maps out of the attaching sphere and its suspension vanish.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; rCancel; lUnit; lCancel; cong-∙)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid; suspFun; suspFun∙; ΩSuspAdjointIso)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso; hom-botᵣ⁻)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr; makeGroup-right)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupIso→GroupEquiv; compGroupEquiv)
open import Cubical.Algebra.Group.GroupPath using (InducedGroupFromPres·; InducedGroupEquivFromPres·)
open import Cubical.Algebra.Group.Exact using (IsExact; im∈ker; ker∈im)
open import HopfInvariantOne.Geometry.CofiberCounit using
  (module PointedArrow; connecting; connecting∙; cofiberMappingIso)
open import HopfInvariantOne.Geometry.CofiberRotation using (module Rotation)

Maps : Pointed₀ → Pointed₀ → Type₀
Maps A B = ST.∥ A →∙ B ∥₂

-- Exactness at [ΣA,Y] works for arbitrary pointed targets. Given a
-- nullhomotopy on the cone, each attaching path gives a square whose
-- two vertical sides tell us how to define the meridians of ΣB.
module Boundary {A B : Pointed₀} (f : A →∙ B) (Y : Pointed₀) where
  module C = PointedArrow f
  private
    U = Susp∙ (typ A)
    V = Susp∙ (typ B)
    σ = suspFun∙ (fst f)
    c = connecting∙ (fst f)

  suspend : Maps V Y → Maps U Y
  suspend = ST.map (_∘∙ σ)

  collapse : Maps U Y → Maps C.Cofiber Y
  collapse = ST.map (_∘∙ c)

  Factors : Maps U Y → Type₀
  Factors x = PT.∥ Σ[ y ∈ Maps V Y ] suspend y ≡ x ∥₁

  Null : Maps U Y → Type₀
  Null x = collapse x ≡ ST.∣ const∙ C.Cofiber Y ∣₂

  private
    null : (x : typ C.Cofiber) → fst σ (fst c x) ≡ north
    null (inl tt) = refl
    null (inr b) = sym (merid b)
    null (push a i) j = merid (fst f a) (i ∧ ~ j)

    composite : (y : Maps V Y) → Null (suspend y)
    composite = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ST.∣_∣₂ (constantPointed≡ ((g ∘∙ σ) ∘∙ c)
        (funExt λ x → cong (fst g) (null x) ∙ snd g))

    factor : (h : U →∙ Y) → h ∘∙ c ≡ const∙ _ _ → Factors ST.∣ h ∣₂
    factor h p = PT.∣ ST.∣ g ∣₂ , cong ST.∣_∣₂ (ΣPathP (funExt agree , sym (lUnit (snd h)))) ∣₁
      where
      H : (x : typ C.Cofiber) → fst h (fst c x) ≡ pt Y
      H x i = fst (p i) x
      g : V →∙ Y
      fst g north = fst h north
      fst g south = fst h south
      fst g (merid b i) = (H (inl tt) ∙ sym (H (inr b))) i
      snd g = snd h

      agree : (z : typ U) → fst g (fst σ z) ≡ fst h z
      agree north = refl
      agree south = refl
      agree (merid a i) j =
        (cong (_∙ sym r) (rUnit (H (inl tt)) ∙ Square→compPath square)
          ∙ sym (assoc k r (sym r)) ∙ cong (k ∙_) (rCancel r) ∙ sym (rUnit k)) j i
        where
        k = cong (fst h) (merid a)
        r = H (inr (fst f a))
        square : Square k refl (H (inl tt)) r
        square i j = H (push a j) i

  to-null : (x : Maps U Y) → Factors x → Null x
  to-null x = PT.rec (ST.squash₂ _ _) λ { (y , p) → sym (cong collapse p) ∙ composite y }

  to-image : (x : Maps U Y) → Null x → Factors x
  to-image = ST.elim (λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁)
    λ h p → PT.rec PT.squash₁ (factor h) (Iso.fun ST.PathIdTrunc₀Iso p)

module Loops (Y : Pointed₀) where
  private
    Z = Ω Y

    same : {X : Pointed₀} {f g : X →∙ Z} → ((x : typ X) → fst f x ≡ fst g x) → f ≡ g
    same p = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt p)

    compose : {X : Pointed₀} (f g : X →∙ Z) → X →∙ Z
    fst (compose f g) a = fst f a ∙ fst g a
    snd (compose f g) = cong₂ _∙_ (snd f) (snd g) ∙ sym (rUnit refl)

    reverse : {X : Pointed₀} (f : X →∙ Z) → X →∙ Z
    reverse f = (λ x → sym (fst f x)) , cong sym (snd f)

  H : Pointed₀ → Group₀
  H X = makeGroup-right {A = Maps X Z} ST.∣ const∙ X Z ∣₂
    (ST.rec2 ST.squash₂ (λ f g → ST.∣ compose f g ∣₂)) (ST.map reverse) ST.squash₂
    (ST.elim3 (λ _ _ _ → ST.isSetPathImplicit) λ f g h →
      cong ST.∣_∣₂ (same (λ x → assoc (fst f x) (fst g x) (fst h x))))
    (ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (same (λ x → sym (rUnit (fst f x)))))
    (ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (same (λ x → rCancel (fst f x))))

  pull : {A B : Pointed₀} → A →∙ B → GroupHom (H B) (H A)
  pull f .fst = ST.map (_∘∙ f)
  pull f .snd = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    (λ g h → cong ST.∣_∣₂ (same (λ _ → refl))))

  private
    pre : {A B : Pointed₀} → A →∙ B → Maps B Z → Maps A Z
    pre f = fst (pull f)

    chain : {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (x : Maps C Z)
      → pre f (pre g x) ≡ pre (g ∘∙ f) x
    chain f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ h → cong ST.∣_∣₂ (∘∙-assoc h g f))

    homotopy : {A B : Pointed₀} (f g : A →∙ B) → ((a : typ A) → fst f a ≡ fst g a)
      → (x : Maps B Z) → pre f x ≡ pre g x
    homotopy f g p = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ h → cong ST.∣_∣₂ (same (λ a → cong (fst h) (p a))))

    identity : {A : Pointed₀} (x : Maps A Z) → pre (idfun∙ A) x ≡ x
    identity = ST.elim (λ _ → ST.isSetPathImplicit) (λ h → cong ST.∣_∣₂ (∘∙-idˡ h))

    zero : {A B : Pointed₀} (x : Maps B Z) → pre (const∙ A B) x ≡ ST.∣ const∙ A Z ∣₂
    zero = ST.elim (λ _ → ST.isSetPathImplicit) (λ h → cong ST.∣_∣₂ (same (λ _ → snd h)))

  module Basic {A B : Pointed₀} (f : A →∙ B) where
    module C = PointedArrow f
    restriction = pull C.quotient
    private
      composite : (x : Maps C.Cofiber Z) → isInKer (pull f) (pre C.quotient x)
      composite x = chain f C.quotient x ∙ cong (λ u → pre u x) C.quotient-null ∙ zero x

    exact : IsExact restriction (pull f)
    im∈ker (exact x) = PT.rec (ST.squash₂ _ _)
      λ { (y , p) → sym (cong (pre f) p) ∙ composite y }
    ker∈im (exact x) = to-image x
      where
      to-image : (x : Maps B Z) → isInKer (pull f) x → isInIm restriction x
      to-image = ST.elim (λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁)
        λ h p → PT.map (λ q → ST.∣ C.specified-extension h q ∣₂ ,
          cong ST.∣_∣₂ (C.specified-extension-codomain h q)) (Iso.fun ST.PathIdTrunc₀Iso p)

  module Cone {A B : Pointed₀} (f : A →∙ B) where
    module C = PointedArrow f
    module R = Rotation f
    module Q = PointedArrow C.quotient
    module E = Basic C.quotient
    boundary = pull (connecting∙ (fst f))

    rotate : (x : Maps (Susp∙ (typ A)) Z) → fst boundary x ≡ fst E.restriction (pre R.rotation-map x)
    rotate x = cong (λ h → pre h x) (sym R.connecting-square) ∙ sym (chain Q.quotient R.rotation-map x)

    exact : IsExact boundary (pull C.quotient)
    im∈ker (exact x) = PT.rec (ST.squash₂ _ _) λ { (y , e) →
      im∈ker (E.exact x) PT.∣ pre R.rotation-map y , sym (rotate y) ∙ e ∣₁ }
    ker∈im (exact x) q = PT.map (λ { (y , e) → pre R.inverse-map y ,
        rotate (pre R.inverse-map y) ∙ cong (fst E.restriction)
          (chain R.rotation-map R.inverse-map y
          ∙ homotopy (R.inverse-map ∘∙ R.rotation-map) (idfun∙ _) R.from-to y
          ∙ identity y) ∙ e }) (ker∈im (E.exact x) q)

  module Sequence {A B : Pointed₀} (f : A →∙ B) where
    module C = PointedArrow f
    module T = Cone f
    module Bdry = Boundary f Z
    restrict = pull C.quotient
    attach = pull f
    collapse = T.boundary
    suspended = pull (suspFun∙ (fst f))

    at-bottom = Basic.exact f
    at-cone = T.exact

    at-top : IsExact suspended collapse
    im∈ker (at-top x) = Bdry.to-null x
    ker∈im (at-top x) = Bdry.to-image x

-- On a sphere, the adjunction compares the pointwise loop law
-- with the standard product on the homotopy group.
module Spheres (T : Pointed₀) where
  Y = Susp∙ (typ T)
  open Loops Y using (H; pull)

  sphere : (n : ℕ) → GroupEquiv (π'Gr (suc n) Y) (H (S₊∙ (suc n)))
  sphere n = GroupIso→GroupEquiv
    (ST.setTruncIso (invIso (botᵣIso {A = T} (suc n))) ,
      makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
        (λ f g → cong ST.∣_∣₂ (hom-botᵣ⁻ {A = T} (suc n) f g))))

  abstract
    natural : (m n : ℕ) (g : S₊∙ (suc m) →∙ S₊∙ (suc n))
      (f : S₊∙ (suc (suc n)) →∙ Y) →
      fst (pull g) (fst (fst (sphere n)) ST.∣ f ∣₂)
        ≡ fst (fst (sphere m)) ST.∣ f ∘∙ suspFun∙ (fst g) ∣₂
    natural m n g f = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ a → cong (λ z → sym (snd f) ∙∙ cong (fst f) (merid (fst g a) ∙ sym (merid z)) ∙∙ snd f)
        (sym (snd g)) ∙ cong (λ z → sym (snd f) ∙∙ cong (fst f) z ∙∙ snd f)
          (sym (cong-∙ (suspFun (fst g)) (merid a) (sym (merid (pt (S₊∙ (suc m)))))))
        ∙ cong (λ z → sym z ∙∙ cong (fst (f ∘∙ suspFun∙ (fst g))) (merid a ∙ sym (merid (pt (S₊∙ (suc m))))) ∙∙ z)
          (lUnit (snd f))))

-- For a general target, two extensions of the same map differ by
-- a family of loops indexed by the attaching space. When both adjacent
-- terms vanish, restriction is an equivalence even without a group law.
module Extension {A B : Pointed₀} (f : A →∙ B) (Y : Pointed₀)
  (connected : (p : typ (Ω Y)) → PT.∥ p ≡ refl ∥₁)
  (obstruction : isContr (Maps A Y)) (ambiguity : isContr (Maps A (Ω Y))) where
  module C = PointedArrow f
  restrict : Maps C.Cofiber Y → Maps B Y
  restrict = ST.map (_∘∙ C.quotient)

  private
    null : (h : typ A → typ (Ω Y)) → PT.∥ h ≡ (λ _ → refl) ∥₁
    null h = PT.rec PT.squash₁ (λ p → PT.map (cong fst) (Iso.fun ST.PathIdTrunc₀Iso
      (isContr→isProp ambiguity ST.∣ h , p ∣₂ ST.∣ const∙ A (Ω Y) ∣₂))) (connected (h (pt A)))

    family : (u : typ B → typ Y) → Type₀
    family u = (a : typ A) → pt Y ≡ u (fst f a)

    unique : (u : typ B → typ Y) (p q : family u) → PT.∥ p ≡ q ∥₁
    unique u p q = PT.map (λ h → funExt λ a →
      rUnit (p a) ∙ cong (p a ∙_) (sym (lCancel (q a)))
      ∙ assoc (p a) (sym (q a)) (q a)
      ∙ cong (_∙ q a) (funExt⁻ h a) ∙ sym (lUnit (q a)))
      (null (λ a → p a ∙ sym (q a)))

    module D = Iso (cofiberMappingIso (fst f) Y)

    compare : (u v : typ B → typ Y) (e : u ≡ v) (p : family u) (q : family v)
      → ST.∣ D.fun (u , p) ∣₂ ≡ ST.∣ D.fun (v , q) ∣₂
    compare u v e p = J (λ w _ → (q : family w) → ST.∣ D.fun (u , p) ∣₂ ≡ ST.∣ D.fun (w , q) ∣₂)
      (λ q → PT.rec (ST.squash₂ _ _) (λ r → cong (λ a → ST.∣ D.fun (u , a) ∣₂) r)
        (unique u p q)) e

    inj : (x y : Maps C.Cofiber Y) → restrict x ≡ restrict y → x ≡ y
    inj = ST.elim2 (λ _ _ → isSetΠ λ _ → ST.isSetPathImplicit) λ g h e →
      PT.rec (ST.squash₂ _ _) (λ p → cong ST.∣_∣₂ (sym (D.sec g))
        ∙ compare (fst (D.inv g)) (fst (D.inv h)) (cong fst p)
          (snd (D.inv g)) (snd (D.inv h)) ∙ cong ST.∣_∣₂ (D.sec h))
        (Iso.fun ST.PathIdTrunc₀Iso e)

    onto : (x : Maps B Y) → PT.∥ Σ[ y ∈ Maps C.Cofiber Y ] restrict y ≡ x ∥₁
    onto = ST.elim (λ _ → isProp→isSet PT.squash₁) λ h →
      PT.map (λ p → ST.∣ C.specified-extension h p ∣₂ ,
        cong ST.∣_∣₂ (C.specified-extension-codomain h p)) (Iso.fun ST.PathIdTrunc₀Iso
          (isContr→isProp obstruction ST.∣ h ∘∙ f ∣₂ ST.∣ const∙ A Y ∣₂))

  equivalence : Maps C.Cofiber Y ≃ Maps B Y
  equivalence = restrict , isEmbedding×isSurjection→isEquiv (injEmbedding ST.squash₂ (inj _ _) , onto)

-- The canonical group of pointed homotopy classes [ΣX,Y] is obtained
-- by concatenating adjoint loops, before taking the set truncation.
module Suspended (X Y : Pointed₀) where
  private
    module L = Loops Y
    G = L.H X
    A = Maps (Susp∙ (typ X)) Y
    adj : fst G ≃ A
    adj = isoToEquiv (ST.setTruncIso ΩSuspAdjointIso)
    product : A → A → A
    product x y = fst adj (GroupStr._·_ (snd G) (invEq adj x) (invEq adj y))
    law : (x y : fst G) → fst adj (GroupStr._·_ (snd G) x y) ≡ product (fst adj x) (fst adj y)
    law x y = cong (fst adj) (cong₂ (GroupStr._·_ (snd G)) (sym (retEq adj x)) (sym (retEq adj y)))

  group : Group₀
  group = InducedGroupFromPres· G product adj law

  adjunction : GroupEquiv G group
  adjunction = InducedGroupEquivFromPres· G product adj law

  change : {B : Pointed₀} (e : B ≃∙ X) → GroupEquiv (L.H B) group
  change e = compGroupEquiv
    (GroupIso→GroupEquiv (ST.setTruncIso (post∘∙equiv e) , snd (L.pull (≃∙map (invEquiv∙ e)))))
    adjunction

  abstract
    natural : {B : Pointed₀} (g : X →∙ B) (h : Susp∙ (typ B) →∙ Y) →
      fst (fst adjunction) ST.∣ Iso.inv ΩSuspAdjointIso h ∘∙ g ∣₂
        ≡ ST.∣ h ∘∙ suspFun∙ (fst g) ∣₂
    natural {B} g h = cong ST.∣_∣₂
      (sym (cong (Iso.fun (ΩSuspAdjointIso {A = X} {B = Y})) agree)
        ∙ Iso.sec ΩSuspAdjointIso (h ∘∙ suspFun∙ (fst g)))
      where
      agree : Iso.inv ΩSuspAdjointIso (h ∘∙ suspFun∙ (fst g))
        ≡ Iso.inv ΩSuspAdjointIso h ∘∙ g
      agree = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ a →
        cong (λ z → sym z ∙∙ cong (fst (h ∘∙ suspFun∙ (fst g))) (merid a ∙ sym (merid (pt X))) ∙∙ z)
          (sym (lUnit (snd h)))
        ∙ cong (λ z → sym (snd h) ∙∙ cong (fst h) z ∙∙ snd h)
          (cong-∙ (suspFun (fst g)) (merid a) (sym (merid (pt X))))
        ∙ cong (λ z → sym (snd h) ∙∙ cong (fst h) (merid (fst g a) ∙ sym (merid z)) ∙∙ snd h)
          (snd g))
