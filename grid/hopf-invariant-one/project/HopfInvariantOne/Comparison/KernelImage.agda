{-# OPTIONS --safe --cubical #-}

module HopfInvariantOne.Comparison.KernelImage where

-- Constructive diagram chases used by the descending comparison in
-- proofs/05_ABC_final_audit.md, C.3.  All existence witnesses are merely
-- inhabited fibers; no basis, splitting or choice operation is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup
open import Cubical.HITs.PropositionalTruncation as PT

open IsGroupHom

module Square {ℓ : Level}
  (A B A′ B′ : AbGroup ℓ)
  (d : AbGroupHom A B) (d′ : AbGroupHom A′ B′)
  (f : AbGroupHom A A′) (g : AbGroupHom B B′)
  (comm : (x : A .fst) → g .fst (d .fst x) ≡ d′ .fst (f .fst x))
  where

  private
    module B = AbGroupStr (B .snd)
    module B′ = AbGroupStr (B′ .snd)

  -- The kernel restriction uses the actual commutative square, including
  -- the specified equation, rather than a separately assumed map.
  kernel-map : Ker d → Ker d′
  kernel-map (x , dx=0) =
    f .fst x , sym (comm x) ∙ cong (g .fst) dx=0 ∙ g .snd .pres1

  kernel-hom : GroupHom (kerGroup d) (kerGroup d′)
  kernel-hom .fst = kernel-map
  kernel-hom .snd = makeIsGroupHom λ x y →
    kerGroup≡ d′ (f .snd .pres· (x .fst) (y .fst))

  image-map : Im d → Im d′
  image-map (y , in-image) = g .fst y ,
    PT.map (λ (x , dx=y) →
      f .fst x , sym (comm x) ∙ cong (g .fst) dx=y) in-image

  image-hom : GroupHom (imGroup d) (imGroup d′)
  image-hom .fst = image-map
  image-hom .snd = makeIsGroupHom λ x y →
    Σ≡Prop (λ _ → squash₁) (g .snd .pres· (x .fst) (y .fst))

  kernel-injective : isInjective f → isInjective kernel-hom
  kernel-injective f-inj (x , dx=0) path =
    kerGroup≡ d (f-inj x (cong fst path))

  -- A surjection on the middle term and an injection on the outgoing
  -- target give a surjection on cycles (the kernel portion of A_r).
  kernel-surjective : isSurjective f → isInjective g
    → isSurjective kernel-hom
  kernel-surjective f-surj g-inj (x′ , dx′=0) =
    PT.rec squash₁ lift-representative (f-surj x′)
    where
    lift-representative : Σ[ x ∈ A .fst ] f .fst x ≡ x′
      → isInIm kernel-hom (x′ , dx′=0)
    lift-representative (x , fx=x′) = ∣ (x , dx=0) , kerGroup≡ d′ fx=x′ ∣₁
      where
      dx=0 : d .fst x ≡ B.0g
      dx=0 = g-inj (d .fst x)
        (comm x ∙ cong (d′ .fst) fx=x′ ∙ dx′=0)

  image-surjective : isSurjective f → isSurjective image-hom
  image-surjective f-surj (y′ , in-image′) =
    PT.rec squash₁ lift-image in-image′
    where
    lift-image : Σ[ x′ ∈ A′ .fst ] d′ .fst x′ ≡ y′
      → isInIm image-hom (y′ , in-image′)
    lift-image (x′ , dx′=y′) = PT.rec squash₁ lift-representative (f-surj x′)
      where
      lift-representative : Σ[ x ∈ A .fst ] f .fst x ≡ x′
        → isInIm image-hom (y′ , in-image′)
      lift-representative (x , fx=x′) =
        ∣ (d .fst x , ∣ x , refl ∣₁)
        , Σ≡Prop (λ _ → squash₁)
            (comm x ∙ cong (d′ .fst) fx=x′ ∙ dx′=y′) ∣₁

  -- This is the non-circular image argument in C.3: g itself is NOT
  -- assumed injective. Surjectivity on actual kernels replaces that
  -- missing hypothesis, while f is injective on the incoming term.
  image-injective-from-kernels : isInjective f
    → isSurjective kernel-hom
    → isInjective image-hom
  image-injective-from-kernels f-inj kernel-surj (y , in-image) image-zero =
    Σ≡Prop (λ _ → squash₁)
      (PT.rec (B.is-set _ _) lift-image in-image)
    where
    gy=0 : g .fst y ≡ B′.0g
    gy=0 = cong fst image-zero

    lift-image : Σ[ x ∈ A .fst ] d .fst x ≡ y → y ≡ B.0g
    lift-image (x , dx=y) =
      PT.rec (B.is-set _ _) lift-kernel (kernel-surj (f .fst x , dfx=0))
      where
      dfx=0 : d′ .fst (f .fst x) ≡ B′.0g
      dfx=0 = sym (comm x) ∙ cong (g .fst) dx=y ∙ gy=0

      lift-kernel : Σ[ z ∈ Ker d ] kernel-map z ≡ (f .fst x , dfx=0)
        → y ≡ B.0g
      lift-kernel ((z , dz=0) , fz=fx) =
        sym dx=y
        ∙ cong (d .fst) (sym (isInjective→isMono f f-inj (cong fst fz=fx)))
        ∙ dz=0

  -- The equivalence is the induced map on the image subgroups, not an
  -- arbitrary equivalence of their carrier types.
  image-equivalence : isInjective f → isSurjective f
    → isSurjective kernel-hom
    → GroupEquiv (imGroup d) (imGroup d′)
  image-equivalence f-inj f-surj kernel-surj =
    BijectionIsoToGroupEquiv
      (bijIso image-hom
        (image-injective-from-kernels f-inj kernel-surj)
        (image-surjective f-surj))

  kernel-equivalence : isInjective f → isSurjective f → isInjective g
    → GroupEquiv (kerGroup d) (kerGroup d′)
  kernel-equivalence f-inj f-surj g-inj =
    BijectionIsoToGroupEquiv
      (bijIso kernel-hom (kernel-injective f-inj)
        (kernel-surjective f-surj g-inj))
