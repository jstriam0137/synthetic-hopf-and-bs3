{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.HistRunResult where

open import Cubical.Foundations.Prelude

private
  module HistRunChart where
    -- Reflections are equivalences, so simultaneous reflection also
    -- preserves the spherical fibre condition.
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Equiv.Properties using (congEquiv)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Data.Sigma using (Σ-cong-equiv-snd)
    open import Cubical.HITs.Sn using (S₊; invSphere'; invSphere; invSphere'≡; invSphere²)
    open import Cubical.HITs.Susp using (north; south; merid)
    import Cubical.HITs.PropositionalTruncation as T
    open import StemSeven.Projection using (Projection; SphereFibre)
    open import StemSeven.FamilyRunPushout using (along)
    open import StemSeven.SuspensionZero using (reflection)
    open import StemSeven.HistRunFlip using (flip)

    private
      abstract
        equiv : (n : ℕ) → isEquiv (invSphere' {n = n})
        equiv n = subst isEquiv (sym (funExt (invSphere'≡ {n = n})))
          (isoToIsEquiv (iso invSphere invSphere (invSphere² n) (invSphere² n)))

      ρ : (n : ℕ) → S₊ n ≃ S₊ n
      ρ n = invSphere' , equiv n

      agree : (f : Projection) → (x : S₊ 15) →
        fst (reflection ∘∙ f) (invSphere' x) ≡ fst (flip f) x
      agree f north = refl
      agree f south = refl
      agree f (merid x i) = refl

      abstract
        chart : (f : Projection) → fiber (fst (flip f)) north ≃ fiber (fst f) north
        chart f = subst (λ p → fiber p north ≃ fiber (fst f) north) (funExt (agree f))
          (compEquiv (along (ρ 15) (fst (reflection ∘∙ f)) north)
            (invEquiv (Σ-cong-equiv-snd λ x → congEquiv {x = fst f x} {y = north} (ρ 8))))

    abstract
      preserve : (f : Projection) → SphereFibre f → SphereFibre (flip f)
      preserve f = T.map (compEquiv (chart f))

private
  module HistRunDetect where
    -- Joint injectivity on the full unstable group follows by
    -- subtracting classes with the same two coordinates.
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import StemSeven.Projection using (A; module W)
    open import StemSeven.Reduction using (H; module AA; module Detect)

    private
      open IsGroupHom
      abstract
        diff : {B : Group₀} (k : GroupHom A B) (x y : fst A) →
          fst k x ≡ fst k y → isInKer k (x AA.· AA.inv y)
        diff {B} k x y p = pres· (snd k) _ _ ∙ cong₂ T._·_ p (presinv (snd k) y) ∙ T.·InvR _
          where module T = GroupStr (snd B)

    abstract
      joint : (x y : fst A) → fst H x ≡ fst H y → fst W.E x ≡ fst W.E y → x ≡ y
      joint x y h s = GroupTheory.·CancelR A (AA.inv y)
        (Detect.distinguishes (x AA.· AA.inv y) AA.1g (diff H x y h) (pres1 (snd H))
          (diff W.E x y s ∙ sym (pres1 (snd W.E))) ∙ sym (AA.·InvR y))

private
  module HistRunRecognition where
    -- A spherical representative of the same suspended class suffices
    -- to recognize every unit-Hopf-invariant representative in that class.
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int using (ℤ; pos; -_; abs; abs→⊎)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    open import Cubical.HITs.SetTruncation using (∣_∣₂; PathIdTrunc₀Iso)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariant)
    open import StemSeven.Projection using (Projection; SphereFibre; module W)
    open import StemSeven.Reduction using (H)
    open import StemSeven.HopfUnit using (invariant-unit)
    open import StemSeven.HistRunFlip using (flip; module On)
    open HistRunChart using (preserve)
    open HistRunDetect using (joint)

    UnitHopf : Projection → Type₀
    UnitHopf f = abs (HopfInvariant 6 f) ≡ 1

    private
      Signed : ℤ → Type₀
      Signed z = (z ≡ pos 1) ⊎ (z ≡ - pos 1)

      abstract
        compare : (x y : ℤ) → Signed x → Signed y → (x ≡ y) ⊎ (- x ≡ y)
        compare x y (inl p) (inl q) = inl (p ∙ sym q)
        compare x y (inl p) (inr q) = inr (cong -_ p ∙ sym q)
        compare x y (inr p) (inl q) = inr (cong -_ p ∙ sym q)
        compare x y (inr p) (inr q) = inl (p ∙ sym q)

        transfer : (f g : Projection) → SphereFibre f → ∣ f ∣₂ ≡ ∣ g ∣₂ → SphereFibre g
        transfer f g s p = T.rec T.squash₁ (λ q → subst SphereFibre q s)
          (Iso.fun (PathIdTrunc₀Iso {a = f} {b = g}) p)

    abstract
      recognize : (f g : Projection) → SphereFibre f → UnitHopf g →
        fst W.E ∣ f ∣₂ ≡ fst W.E ∣ g ∣₂ → SphereFibre g
      recognize f g s u a = choose (compare _ _ (abs→⊎ _ 1 (invariant-unit f s)) (abs→⊎ _ 1 u))
        where
        choose : (fst H ∣ f ∣₂ ≡ fst H ∣ g ∣₂) ⊎ (- fst H ∣ f ∣₂ ≡ fst H ∣ g ∣₂) → SphereFibre g
        choose (inl p) = transfer f g s (joint ∣ f ∣₂ ∣ g ∣₂ p a)
        choose (inr q) = transfer (flip f) g (preserve f s)
          (joint ∣ flip f ∣₂ ∣ g ∣₂ (On.sign f ∙ q) (On.stable f ∙ a))

-- Starting from one sphere-fibred projection, recognize any other
-- S¹⁵ → S⁸ with a spherical homotopy fibre by its integral invariant.
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; propBiimpl→Equiv)
open import Cubical.Data.Nat using (isSetℕ)
open import Cubical.Data.Int using (ℤ; pos; -_; abs→⊎)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.CyclicCoordinateBound using (modulo)
open import StemSeven.Projection using (Projection; SphereFibre; module W)
open import StemSeven.Stable using (stabilize; bridge; comparison-path)
open import StemSeven.Reduction using (H)
open import StemSeven.Parity using (χ; parity)
open import StemSeven.HopfUnit using (invariant-unit)
open import StemSeven.FamilyRunCore using (hopf)
open import StemSeven.FamilyRunUnit using (multiply)
open import StemSeven.FamilyRunFibre using (sphere)
open import StemSeven.JoinOrientation using (orient)
open import StemSeven.RealizeClass using (Realized; OddParity; hit; image)
open HistRunRecognition public using (recognize; UnitHopf)

private
  abstract
    mod-two : (x : ℤ) → (x ≡ pos 1) ⊎ (x ≡ - pos 1) → fst (modulo 1) x ≡ fone
    mod-two x (inl p) = cong (fst (modulo 1)) p
    mod-two x (inr p) = cong (fst (modulo 1)) p

    read : (f : Projection) → invEq (fst bridge) (stabilize f) ≡ image f
    read f = cong (invEq (fst bridge)) (sym (comparison-path f)) ∙ retEq (fst bridge) (image f)

    odd : (f : Projection) → UnitHopf f → OddParity (stabilize f)
    odd f h = cong (fst χ) (read f) ∙ parity ∣ f ∣₂ ∙ mod-two (fst H ∣ f ∣₂) (abs→⊎ _ 1 h)

    recover : (g : Projection) → UnitHopf g → Realized (stabilize g) → SphereFibre g
    recover g u = T.rec T.squash₁ λ { (m , v , p) →
      recognize (hopf orient m) g (sphere orient m v) u
        (sym (read (hopf orient m)) ∙ cong (invEq (fst bridge)) p ∙ read g) }

abstract
  sufficient : (f : Projection) → SphereFibre f → (g : Projection) → UnitHopf g → SphereFibre g
  sufficient f s g u = let m , v = multiply f s in
    recover g u (hit m v (sphere orient m v) (stabilize g) (odd g u))

  criterion : (f : Projection) → SphereFibre f → (g : Projection) → SphereFibre g ≃ UnitHopf g
  criterion f s g = propBiimpl→Equiv T.squash₁ (isSetℕ _ _) (invariant-unit g) (sufficient f s g)
