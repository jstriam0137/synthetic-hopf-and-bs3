{-# OPTIONS --safe --cubical --guardedness #-}
module CofibreAcyclic where

-- For a homogeneous target, testing extensions of the constant
-- map suffices to test uniqueness over every map in the image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv; isoToPath; iso; compIso)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
open import Cubical.Functions.Embedding using (isEmbedding; hasPropFibersOfImage→isEmbedding)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ-contractSnd; fiberProjIso)
open import Cubical.HITs.Pushout using (cofib; inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import FibreCohomology using (Null; constant; pull; Acyclic)
open Iso

module Along {X Y : Type₀} (f : X → Y) where
  module Maps (Z : Type₀) where
    R = pull f Z
    F : Z → Type₀
    F z = fiber R (constant X Z z)
    G : (Y → Z) → Type₀
    G v = fiber (constant X Z) (R v)

    cone : Iso (cofib f → Z) (Σ Z F)
    fun cone g = g (inl tt) , (λ y → g (inr y)) , (λ i x → g (push x (~ i)))
    inv cone (z , v , p) (inl tt) = z
    inv cone (z , v , p) (inr y) = v y
    inv cone (z , v , p) (push x i) = p (~ i) x
    sec cone _ = refl
    ret cone g i (inl tt) = g (inl tt)
    ret cone g i (inr y) = g (inr y)
    ret cone g i (push x j) = g (push x j)

    change : Iso (Σ Z F) (Σ (Y → Z) G)
    fun change (z , v , p) = v , z , sym p
    inv change (v , z , p) = z , v , sym p
    sec change _ = refl
    ret change _ = refl

    eval : (cofib f → Z) → Z
    eval g = g (inl tt)

    abstract
      contract : isEquiv R → Null (cofib f) Z
      contract r = lCancelIsEquiv eval (constant (cofib f) Z) (snd (idEquiv Z))
        (snd (compEquiv (fun cone , isoToIsEquiv cone) (Σ-contractSnd λ z → equiv-proof r (constant X Z z))))

      collapse : Null X Z → isEquiv (pull {B = cofib f} inr Z)
      collapse h = snd (compEquiv (fun (compIso cone change) , isoToIsEquiv (compIso cone change))
        (Σ-contractSnd λ v → equiv-proof h (R v)))

      fibre : Null (cofib f) Z → (z : Z) → isContr (F z)
      fibre h z = isOfHLevelRetractFromIso 0 (fiberProjIso Z F z)
        (equiv-proof (rCancelIsEquiv fst (fun cone)
          (rCancelIsEquiv eval (constant (cofib f) Z) (snd (idEquiv Z)) h) (isoToIsEquiv cone)) z)

  abstract
    embedding : (Z : Pointed₀) → isHomogeneous Z → Null (cofib f) (typ Z) →
      isEmbedding (pull f (typ Z))
    embedding Z homog h = hasPropFibersOfImage→isEmbedding λ g →
      isContr→isProp (subst (λ P → isContr (over P)) (funExt λ y → homog (g y))
        (Maps.fibre (typ Z) h (pt Z)))
      where
      over : (Y → Pointed₀) → Type₀
      over P = Σ[ v ∈ ((y : Y) → typ (P y)) ] Path ((x : X) → typ (P (f x))) (λ x → v (f x)) (λ x → pt (P (f x)))

    restrict : (A : AbGroup ℓ-zero) (n : ℕ) → Acyclic (cofib f) A (suc n) →
      isEquiv (pull f (EM A n))
    restrict A n h = subst (λ Z → isEquiv (pull f Z)) (sym (isoToPath (Iso-EM-ΩEM+1 {G = A} n)))
      (isoToIsEquiv (compIso source (compIso loops target)))
      where
      Z : Pointed₀
      Z = EM∙ A (suc n)
      u : Y → typ Z
      u = constant Y (typ Z) (pt Z)
      v : X → typ Z
      v = constant X (typ Z) (pt Z)
      source : Iso (Y → typ (Ω Z)) (u ≡ u)
      source = iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)
      target : Iso (v ≡ v) (X → typ (Ω Z))
      target = iso funExt⁻ funExt (λ _ → refl) (λ _ → refl)
      loops : Iso (u ≡ u) (v ≡ v)
      loops = equivToIso (cong (pull f (typ Z)) ,
        embedding Z (isHomogeneousEM {G = A} (suc n)) h u u)
